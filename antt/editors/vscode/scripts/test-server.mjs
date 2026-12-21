#!/usr/bin/env node
// End-to-end JSON-RPC integration test for `antt lsp` interactive extensions.

import { spawn } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import assert from "node:assert/strict";
import { probeFeedback } from "../extension/src/webview/probe.ts";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(__dirname, "..");
const anttRoot = path.resolve(root, "..", "..");
const releaseBin = path.join(anttRoot, "target", "release", "antt");
const debugBin = path.join(anttRoot, "target", "debug", "antt");
const bin = process.env.ANTT_BIN || (existsSync(releaseBin) ? releaseBin : debugBin);
const demoPath = path.join(root, "examples", "src", "CubicalDemo.antt");
const demoUri = "file://" + demoPath;
// Exercise edits on a stable set of holes, even when someone has filled the live demo.
const fixture = path.join(__dirname, "fixtures", "CubicalDemo.antt");
const demoText = readFileSync(process.env.ANTT_DEMO_FIXTURE || fixture, "utf8");

function findPos(needle, offset = 0, text = demoText) {
  const idx = text.indexOf(needle);
  assert.notEqual(idx, -1, `Could not find ${needle} in demo`);
  const before = text.slice(0, idx + offset);
  const lines = before.split("\n");
  return { line: lines.length - 1, character: lines[lines.length - 1].length };
}

function findHoleIn(prefix) {
  return findPos(prefix + "{!  !}", prefix.length + 3); // cursor inside `{! | !}`
}

class LspClient {
  constructor(proc) {
    this.proc = proc;
    this.nextId = 1;
    this.pending = new Map();
    this.notifications = [];
    this.buf = Buffer.alloc(0);

    proc.stdout.on("data", (chunk) => {
      this.buf = Buffer.concat([this.buf, chunk]);
      this.drain();
    });
    proc.stderr.on("data", (chunk) => {
      process.stderr.write(chunk);
    });
  }

  drain() {
    while (true) {
      const headerEnd = this.buf.indexOf("\r\n\r\n");
      if (headerEnd === -1) return;
      const header = this.buf.subarray(0, headerEnd).toString("ascii");
      const m = header.match(/Content-Length:\s*(\d+)/i);
      if (!m) throw new Error(`Bad LSP header: ${header}`);
      const len = Number(m[1]);
      const total = headerEnd + 4 + len;
      if (this.buf.length < total) return;
      const body = this.buf.subarray(headerEnd + 4, total).toString("utf8");
      this.buf = this.buf.subarray(total);
      const msg = JSON.parse(body);
      if (msg.id !== undefined && this.pending.has(msg.id)) {
        const { resolve, reject } = this.pending.get(msg.id);
        this.pending.delete(msg.id);
        if (msg.error) reject(new Error(`${msg.error.code}: ${msg.error.message}`));
        else resolve(msg.result);
      } else {
        this.notifications.push(msg);
      }
    }
  }

  sendRaw(obj) {
    const body = Buffer.from(JSON.stringify(obj), "utf8");
    const frame = Buffer.concat([
      Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "ascii"),
      body,
    ]);
    this.proc.stdin.write(frame);
  }

  request(method, params) {
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.sendRaw({ jsonrpc: "2.0", id, method, params });
    });
  }

  notify(method, params) {
    this.sendRaw({ jsonrpc: "2.0", method, params });
  }
}

async function main() {
  const proc = spawn(bin, ["lsp"], { stdio: ["pipe", "pipe", "pipe"] });
  const lsp = new LspClient(proc);

  // 1. Initialize
  const init = await lsp.request("initialize", {
    processId: process.pid,
    rootUri: "file://" + path.join(root, "examples"),
    capabilities: {},
  });
  assert.equal(init.serverInfo.name, "antt");
  assert.equal(init.capabilities.completionProvider.triggerCharacters[0], ".");
  assert.equal(init.capabilities.codeActionProvider, true);
  console.log("✓ initialize");

  lsp.notify("initialized", {});
  lsp.notify("textDocument/didOpen", {
    textDocument: { uri: demoUri, languageId: "antt", version: 1, text: demoText },
  });

  // 2. Semantic tokens
  const toks = await lsp.request("textDocument/semanticTokens/full", {
    textDocument: { uri: demoUri },
  });
  assert.ok(toks.data.length > 50, "expected rich semantic tokens");
  console.log(`✓ semanticTokens/full (${toks.data.length / 5} tokens)`);

  // 3. $/antt/state on 1D path, 2D square, 3D cube, 4D tesseract (cursor inside `{! | !}`)
  const squarePos = findHoleIn("conn_demo {x = x} p = λ i j. ");
  const state = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: squarePos,
  });
  assert.ok(state.goals.length >= 9, `expected >= 9 goals, got ${state.goals.length}`);
  assert.notEqual(state.activeGoalIndex, null, "expected active goal at conn_demo");
  const sqGoal = state.goals[state.activeGoalIndex];
  assert.ok(sqGoal.id.startsWith("conn_demo/"), `unexpected sqGoal id: ${sqGoal.id}`);
  assert.equal(sqGoal.isProbe, true);
  assert.equal(sqGoal.goal.boundary.length, 4, `expected 4 faces on conn_demo, got ${sqGoal.goal.boundary.length}`);
  const cubeGoal = state.goals.find((g) => g.id.startsWith("cube_demo/"));
  assert.ok(cubeGoal && cubeGoal.goal.boundary.length === 6, "expected 6 faces on cube_demo");
  const tesseractGoal = state.goals.find((g) => g.id.startsWith("tesseract_demo/"));
  assert.ok(tesseractGoal && tesseractGoal.goal.boundary.length === 8, "expected 8 faces on tesseract_demo");
  const pathGoal = state.goals.find((g) => g.id.startsWith("path_demo/"));
  assert.ok(pathGoal && pathGoal.goal.boundary.length === 2, "expected 2 faces on path_demo");
  // Verify splittableVars hides non-splittable vars at conn_demo, and exposes `n` at zero_add_demo & `x` at s1_double
  assert.deepEqual(sqGoal.splittableVars, [], "no var should be offered as splittable under a boundary");
  const splitPos = findHoleIn("zero_add_demo n = ");
  const splitState = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: splitPos,
  });
  const splitGoal = splitState.goals[splitState.activeGoalIndex];
  assert.deepEqual(splitGoal.splittableVars, ["n"], "n should be splittable at zero_add_demo");
  const s1Pos = findHoleIn("s1_double x = ");
  const s1State = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: s1Pos,
  });
  assert.deepEqual(s1State.goals[s1State.activeGoalIndex].splittableVars, ["x"], "x : S¹ should be splittable at s1_double");
  console.log(`✓ $/antt/state (${state.goals.length} goals; stdlib mounted; path=2, square=4, cube=6, tesseract=8 faces; splittableVars verified)`);

  // 4. Completion
  const comp = await lsp.request("textDocument/completion", {
    textDocument: { uri: demoUri },
    position: squarePos,
  });
  assert.ok(Array.isArray(comp) && comp.length > 0, "expected completions");
  console.log(`✓ textDocument/completion (${comp.length} items)`);

  // 5. Code Actions at hole (empty `{!  !}` with boundary has hcom, no bogus split/helper/open; `?refineLam` has open; helper_demo has helper)
  const actionsSq = await lsp.request("textDocument/codeAction", {
    textDocument: { uri: demoUri },
    range: { start: squarePos, end: squarePos },
    context: { diagnostics: [] },
  });
  assert.ok(
    actionsSq.length === 4 &&
      actionsSq.some((a) => a.title.includes("hcom")) &&
      !actionsSq.some((a) => a.title.includes("split") || a.title.includes("Helper") || a.title.includes("Open"))
  );
  const actionsSplit = await lsp.request("textDocument/codeAction", {
    textDocument: { uri: demoUri },
    range: { start: splitPos, end: splitPos },
    context: { diagnostics: [] },
  });
  assert.ok(actionsSplit.some((a) => a.title.includes("split")));
  const refinePos = findHoleIn("refine_demo = ");
  const helperPos = findPos("{! myHelper n m !}", 4);
  const actionsHelper = await lsp.request("textDocument/codeAction", {
    textDocument: { uri: demoUri },
    range: { start: helperPos, end: helperPos },
    context: { diagnostics: [] },
  });
  assert.ok(actionsHelper.some((a) => a.title.includes("helper")));
  console.log(`✓ textDocument/codeAction (square: ${actionsSq.length}, split: ${actionsSplit.length}, helper: ${actionsHelper.length})`);

  // 6. Case split on `n` at add_zero_right `{!  !}`
  const splitRes = await lsp.request("$/antt/split", {
    textDocument: { uri: demoUri },
    position: splitPos,
    variable: "n",
  });
  assert.equal(splitRes.ok, true, `split failed: ${splitRes.error}`);
  assert.ok(splitRes.edit.newText.includes("zero") && splitRes.edit.newText.includes("suc"));
  console.log(`✓ $/antt/split:\n    ${splitRes.edit.newText.replace(/\n/g, "\n    ")}`);

  // 7. Refine empty hole expecting ℕ → ℕ
  const refineRes = await lsp.request("$/antt/refine", {
    textDocument: { uri: demoUri },
    position: refinePos,
  });
  assert.equal(refineRes.ok, true, `refine failed: ${refineRes.error}`);
  assert.ok(refineRes.edit.newText.includes("λ"));
  console.log(`✓ $/antt/refine (empty λ): ${refineRes.edit.newText}`);

  // 8. Refine probe {! suc !}
  const probePos = findPos("{! suc !}", 4);
  const probeRes = await lsp.request("$/antt/refine", {
    textDocument: { uri: demoUri },
    position: probePos,
  });
  assert.equal(probeRes.ok, true, `probe refine failed: ${probeRes.error}`);
  assert.ok(probeRes.edit.newText.includes("suc ?"));
  console.log(`✓ $/antt/refine (probe): ${probeRes.edit.newText}`);

  // 9. Helper synthesis on {! myHelper n m !}
  const helperRes = await lsp.request("$/antt/helper", {
    textDocument: { uri: demoUri },
    position: helperPos,
  });
  assert.equal(helperRes.ok, true, `helper failed: ${helperRes.error}`);
  assert.ok(helperRes.signature.startsWith("myHelper"));
  console.log(`✓ $/antt/helper: ${helperRes.signature}  |  call: ${helperRes.call}`);

  // 10. Auto on path_demo `{!  !}`
  const pathPos = findHoleIn("path_demo n = λ i. ");
  const autoRes = await lsp.request("$/antt/auto", {
    textDocument: { uri: demoUri },
    position: pathPos,
  });
  assert.equal(autoRes.ok, true, `auto failed: ${autoRes.error}`);
  console.log(`✓ $/antt/auto (path_demo): ${autoRes.edit.newText}`);

  // 11. Normal form
  const nfRes = await lsp.request("$/antt/normalForm", {
    textDocument: { uri: demoUri },
    range: { start: splitPos, end: splitPos },
    expression: "suc zero + suc zero",
  });
  assert.equal(nfRes.ok, true, `normalForm failed: ${nfRes.error}`);
  console.log(`✓ $/antt/normalForm (suc zero + suc zero): ${nfRes.text}`);

  // 12. Toggle implicits (on, then back off)
  const imp = await lsp.request("$/antt/toggleImplicits", { show: true });
  assert.equal(imp.showImplicits, true);
  const impOff = await lsp.request("$/antt/toggleImplicits", { show: false });
  assert.equal(impOff.showImplicits, false);
  console.log("✓ $/antt/toggleImplicits");

  // 13. Constraints
  const cons = await lsp.request("$/antt/constraints", {
    textDocument: { uri: demoUri },
    position: splitPos,
  });
  assert.equal(cons.ok, true, `constraints failed: ${cons.error}`);
  console.log(`✓ $/antt/constraints (solved=${cons.solved.length}, waiting=${cons.waiting.length})`);

  // 14. Formatting
  const fmt = await lsp.request("textDocument/formatting", {
    textDocument: { uri: demoUri },
    options: { tabSize: 2, insertSpaces: true },
  });
  assert.ok(Array.isArray(fmt));
  console.log(`✓ textDocument/formatting (${fmt.length} edits)`);

  // 15. hcom tube boundary enrichment (verifies cap k=0, target k=1, earlier tube j=0, later tube j=1)
  const hcomText = demoText.replace(
    "conn_demo {x = x} p = λ i j. {!  !}",
    `conn_demo {x = x} p = λ i j. hcom 0 1 x\n  [ i = 0 ↦ k. x\n  | j = 0 ↦ k. x\n  | i = 1 ↦ k. {!  !}\n  | j = 1 ↦ k. conn p k i\n  ]`
  );
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 2 },
    contentChanges: [{ text: hcomText }],
  });
  const tubeIdx = hcomText.indexOf("| i = 1 ↦ k. {!  !}") + "| i = 1 ↦ k. {! ".length;
  const tubeBefore = hcomText.slice(0, tubeIdx).split("\n");
  const tubePos = { line: tubeBefore.length - 1, character: tubeBefore[tubeBefore.length - 1].length };
  const tubeState = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: tubePos,
  });
  const tubeGoal = tubeState.goals[tubeState.activeGoalIndex];
  const tubeFaces = Object.fromEntries(
    tubeGoal.goal.boundary.map((f) => [f.face, { term: f.term?.glued, unfilledHole: f.unfilledHole }])
  );
  assert.equal(tubeGoal.goal.cofibration, "i = 1");
  assert.equal(tubeFaces["k = 0"]?.term, "x", "expected cap k = 0 ↦ x");
  assert.equal(tubeFaces["k = 1"]?.term, "p j", "expected inferred target k = 1 ↦ p j");
  assert.equal(tubeFaces["j = 0"]?.term, "x", "expected earlier tube j = 0 ↦ x");
  assert.equal(tubeFaces["j = 1"]?.term, "conn p k 1", "expected later tube j = 1 ↦ conn p k 1");
  assert.ok(tubeGoal.hcomNet, "expected hcomNet on 2D hcom tube");
  assert.equal(tubeGoal.hcomNet.role, "tube");
  assert.deepEqual(tubeGoal.hcomNet.dims, ["i", "j"]);
  assert.equal(tubeGoal.hcomNet.tubeVar, "k");
  assert.equal(tubeGoal.hcomNet.cap.text, "x");
  assert.equal(tubeGoal.hcomNet.cap.isActive, false);
  assert.equal(tubeGoal.hcomNet.tubes.length, 4);
  assert.equal(tubeGoal.hcomNet.tubes.find((t) => t.face === "i = 1")?.isActive, true);
  assert.equal(tubeGoal.hcomNet.targets.length, 4);
  console.log(`✓ hcom tube boundary enrichment + 2D hcomNet (all 4 faces: ${Object.keys(tubeFaces).join(", ")})`);

  // 16. hcom unfilled sibling tube links + cap boundary enrichment + cap hcomNet
  const capText = demoText.replace(
    "conn_demo {x = x} p = λ i j. {!  !}",
    `conn_demo {x = x} p = λ i j. hcom 0 1 {!  !}\n  [ i = 0 ↦ k. x\n  | j = 0 ↦ k. {!  !}\n  | i = 1 ↦ k. conn p k j\n  | j = 1 ↦ k. {!  !}\n  ]`
  );
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 3 },
    contentChanges: [{ text: capText }],
  });
  const capIdx = capText.indexOf("hcom 0 1 {!  !}") + "hcom 0 1 {! ".length;
  const capBefore = capText.slice(0, capIdx).split("\n");
  const capPos = { line: capBefore.length - 1, character: capBefore[capBefore.length - 1].length };
  const capState = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: capPos,
  });
  const capGoal = capState.goals[capState.activeGoalIndex];
  const capFaces = Object.fromEntries(
    capGoal.goal.boundary.map((f) => [f.face, f.term?.glued])
  );
  assert.equal(capFaces["i = 0"], "x", "expected cap face i = 0 ↦ x from filled tube");
  assert.equal(capFaces["i = 1"], "x", "expected cap face i = 1 ↦ x from filled tube");
  assert.ok(capGoal.hcomNet, "expected hcomNet on 2D hcom cap");
  assert.equal(capGoal.hcomNet.role, "cap");
  assert.equal(capGoal.hcomNet.cap.isHole, true);
  assert.equal(capGoal.hcomNet.cap.isActive, true);
  const capTargets = Object.fromEntries(capGoal.hcomNet.targets.map((t) => [t.face, t.term]));
  assert.equal(capTargets["i = 0"], "x");
  assert.equal(capTargets["j = 0"], "x");
  assert.equal(capTargets["i = 1"], "p j");
  assert.equal(capTargets["j = 1"], "p i");

  // Also test unfilled sibling tubes: on `j = 0` when `i = 0` is unfilled, `i = 0` gets unfilledHole (not raw ?0 ...)
  const unfilledText = demoText.replace(
    "conn_demo {x = x} p = λ i j. {!  !}",
    `conn_demo {x = x} p = λ i j. hcom 0 1 x\n  [ i = 0 ↦ k. {!  !}\n  | j = 0 ↦ k. {!  !}\n  | i = 1 ↦ k. {!  !}\n  | j = 1 ↦ k. {!  !}\n  ]`
  );
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 4 },
    contentChanges: [{ text: unfilledText }],
  });
  const j0Idx = unfilledText.indexOf("| j = 0 ↦ k. {!  !}") + "| j = 0 ↦ k. {! ".length;
  const j0Before = unfilledText.slice(0, j0Idx).split("\n");
  const j0Pos = { line: j0Before.length - 1, character: j0Before[j0Before.length - 1].length };
  const j0State = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: j0Pos,
  });
  const j0Goal = j0State.goals[j0State.activeGoalIndex];
  const j0Faces = Object.fromEntries(
    j0Goal.goal.boundary.map((f) => [f.face, { term: f.term?.glued, unfilledHole: f.unfilledHole }])
  );
  assert.equal(j0Faces["k = 0"]?.term, "x");
  assert.equal(j0Faces["k = 1"]?.term, "x");
  assert.ok(j0Faces["i = 0"]?.unfilledHole?.range, "expected i = 0 unfilledHole link on j = 0 tube");
  assert.ok(j0Faces["i = 1"]?.unfilledHole?.range, "expected i = 1 unfilledHole link on j = 0 tube");
  console.log(`✓ hcom cap enrichment + cap hcomNet (${Object.keys(capFaces).join(", ")}) + unfilled sibling links`);

  // 17. 1D hcomNet on path_demo
  const hcom1dText = demoText.replace(
    "path_demo n = λ i. {!  !}",
    `path_demo n = λ i. hcom 0 1 {!  !}\n  [ i = 0 ↦ k. {!  !}\n  | i = 1 ↦ k. n\n  ]`
  );
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 5 },
    contentChanges: [{ text: hcom1dText }],
  });
  const cap1dIdx = hcom1dText.indexOf("hcom 0 1 {!  !}") + "hcom 0 1 {! ".length;
  const cap1dBefore = hcom1dText.slice(0, cap1dIdx).split("\n");
  const cap1dPos = { line: cap1dBefore.length - 1, character: cap1dBefore[cap1dBefore.length - 1].length };
  const cap1dState = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: cap1dPos,
  });
  const cap1dGoal = cap1dState.goals[cap1dState.activeGoalIndex];
  assert.ok(cap1dGoal.hcomNet, "expected 1D hcomNet on path_demo cap");
  assert.equal(cap1dGoal.hcomNet.role, "cap");
  assert.deepEqual(cap1dGoal.hcomNet.dims, ["i"]);
  assert.equal(cap1dGoal.hcomNet.from, "0");
  assert.equal(cap1dGoal.hcomNet.to, "1");
  assert.equal(cap1dGoal.hcomNet.tubeVar, "k");
  assert.equal(cap1dGoal.hcomNet.tubes.length, 2);
  assert.equal(cap1dGoal.hcomNet.targets.length, 2);
  console.log(`✓ 1D hcomNet (dims=[${cap1dGoal.hcomNet.dims}], tubes=${cap1dGoal.hcomNet.tubes.length}, targets=${cap1dGoal.hcomNet.targets.length})`);

  // 18. Nested hcom inside outer hcom tube (cap unfilled tube links, scrubbed outer metavar target, inherited outer target p j)
  const nestedText = demoText.replace(
    "conn_demo {x = x} p = λ i j. {!  !}",
    `conn_demo {x = x} p = λ i j. hcom 0 1 x\n  [ i = 0 ↦ k. {!  !}\n  | j = 0 ↦ k. {!  !}\n  | i = 1 ↦ k. hcom 0 j {!  !}\n      [ k = 0 ↦ m. {!  !}\n      | k = 1 ↦ m. {!  !}\n      ]\n  | j = 1 ↦ k. {!  !}\n  ]`
  );
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 6 },
    contentChanges: [{ text: nestedText }],
  });
  const nestedCapIdx = nestedText.indexOf("hcom 0 j {!  !}") + "hcom 0 j {! ".length;
  const nestedCapBefore = nestedText.slice(0, nestedCapIdx).split("\n");
  const nestedCapPos = {
    line: nestedCapBefore.length - 1,
    character: nestedCapBefore[nestedCapBefore.length - 1].length,
  };
  const nestedState = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: nestedCapPos,
  });
  const nestedCapGoal = nestedState.goals[nestedState.activeGoalIndex];
  const nestedCapFaces = Object.fromEntries(
    nestedCapGoal.goal.boundary.map((f) => [f.face, f])
  );
  assert.ok(nestedCapFaces["k = 0"]?.unfilledHole?.range, "expected cap k = 0 unfilledHole link");
  assert.ok(nestedCapFaces["k = 1"]?.unfilledHole?.range, "expected cap k = 1 unfilledHole link");
  assert.ok(nestedCapGoal.hcomNet, "expected hcomNet on nested hcom cap");
  const nestedTargets = Object.fromEntries(
    nestedCapGoal.hcomNet.targets.map((t) => [t.face, t])
  );
  assert.equal(nestedTargets["k = 0"]?.term, "x", "expected nested target k = 0 ↦ x");
  assert.equal(nestedTargets["k = 1"]?.term, "p j", "expected inherited outer target k = 1 ↦ p j");
  assert.equal(nestedTargets["j = 0"]?.term, "", "expected raw metavar spine scrubbed from j = 0 target");
  assert.ok(nestedTargets["j = 0"]?.unfilledHole?.range, "expected clickable unfilledHole link on j = 0 target");

  // Also check nested tube holes under symbolic endpoint `to = j` inject diagonal target faces `m = j`.
  const k0Idx = nestedText.indexOf("k = 0 ↦ m. {!  !}") + "k = 0 ↦ m. {! ".length;
  const k0Before = nestedText.slice(0, k0Idx).split("\n");
  const k0State = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: { line: k0Before.length - 1, character: k0Before[k0Before.length - 1].length },
  });
  const k0Faces = Object.fromEntries(
    k0State.goals[k0State.activeGoalIndex].goal.boundary.map((f) => [f.face, f])
  );
  assert.equal(k0Faces["j = m"]?.term?.glued, "x", "expected diagonal j = m ↦ x on k = 0 tube");

  const k1Idx = nestedText.indexOf("k = 1 ↦ m. {!  !}") + "k = 1 ↦ m. {! ".length;
  const k1Before = nestedText.slice(0, k1Idx).split("\n");
  const k1State = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: { line: k1Before.length - 1, character: k1Before[k1Before.length - 1].length },
  });
  const k1Faces = Object.fromEntries(
    k1State.goals[k1State.activeGoalIndex].goal.boundary.map((f) => [f.face, f])
  );
  assert.equal(k1Faces["j = m"]?.term?.glued, "p j", "expected diagonal j = m ↦ p j on k = 1 tube");
  console.log(`✓ nested hcom (cap links k=0,k=1; inherited target k=1↦p j; scrubbed j=0→${nestedTargets["j = 0"].unfilledHole.label}; tube diagonals j=m↦x, j=m↦p j)`);

  // 19. 3D+ hcomNet and $/antt/slice server-side evaluation
  const slice3dText = `from std.Path use Path, refl, ◌≡◌, conn_and
cube_asym : {A : Type 0} {x y : A} (p : x ≡ y) (i j k : 𝕀)
  → A [ i = 0 ↦ x | j = 0 ↦ x | k = 0 ↦ x | i = 1 ↦ conn_and p j k | j = 1 ↦ conn_and p i k | k = 1 ↦ conn_and p i j ]
cube_asym p = λ i j k. {!  !}

cube_hcom : {A : Type 0} {x : A} (i j k : 𝕀)
  → A [ i = 0 ↦ x | i = 1 ↦ x | j = 0 ↦ x | j = 1 ↦ x | k = 0 ↦ x | k = 1 ↦ x ]
cube_hcom {x = x} = λ i j k. hcom 0 1 {!  !}
  [ i = 0 ↦ m. x | i = 1 ↦ m. {!  !} | j = 0 ↦ m. x | j = 1 ↦ m. x | k = 0 ↦ m. x | k = 1 ↦ m. x ]
`;
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 7 },
    contentChanges: [{ text: slice3dText }],
  });
  const asymIdx = slice3dText.indexOf("cube_asym p = λ i j k. {!  !}") + "cube_asym p = λ i j k. {! ".length;
  const asymBefore = slice3dText.slice(0, asymIdx).split("\n");
  const asymPos = { line: asymBefore.length - 1, character: asymBefore[asymBefore.length - 1].length };
  const asymState = await lsp.request("$/antt/state", { textDocument: { uri: demoUri }, position: asymPos });
  const asymGoal = asymState.goals[asymState.activeGoalIndex];
  const sliceK1 = await lsp.request("$/antt/slice", {
    textDocument: { uri: demoUri },
    position: asymPos,
    pins: { k: 1 },
  });
  assert.equal(sliceK1.ok, true);
  const k1ByFace = Object.fromEntries(
    sliceK1.results.map((r) => [asymGoal.goal.boundary[r.idx].face, r])
  );
  assert.equal(k1ByFace["i = 1"]?.term, "p j");
  assert.equal(k1ByFace["j = 1"]?.term, "p i");

  const c3CapIdx = slice3dText.indexOf("hcom 0 1 {!  !}") + "hcom 0 1 {! ".length;
  const c3CapBefore = slice3dText.slice(0, c3CapIdx).split("\n");
  const c3CapPos = { line: c3CapBefore.length - 1, character: c3CapBefore[c3CapBefore.length - 1].length };
  const c3State = await lsp.request("$/antt/state", { textDocument: { uri: demoUri }, position: c3CapPos });
  const c3Net = c3State.goals[c3State.activeGoalIndex].hcomNet;
  assert.ok(c3Net, "expected 3D hcomNet on cube_hcom cap");
  assert.deepEqual(c3Net.dims, ["i", "j", "k"]);
  assert.equal(c3Net.tubes.length, 6);

  // 20. $/antt/slice preserves in-scope implicit args (`{a = x}`) while stripping out-of-scope (`{A = A}`)
  const deformSliceText = `from std.Path use conn, refl
deform {ℓ} : {A : Type ℓ} (x : A) (k i j : 𝕀)
  → A [ k = 0 ↦ conn (refl {a = x}) i j | k = 1 ↦ x | i = 0 ↦ x | i = 1 ↦ x | j = 0 ↦ x ]
deform x = λ k i j. {!  !}
`;
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 8 },
    contentChanges: [{ text: deformSliceText }],
  });
  const defIdx = deformSliceText.indexOf("deform x = λ k i j. {!  !}") + "deform x = λ k i j. {! ".length;
  const defBefore = deformSliceText.slice(0, defIdx).split("\n");
  const defPos = { line: defBefore.length - 1, character: defBefore[defBefore.length - 1].length };
  const defState = await lsp.request("$/antt/state", { textDocument: { uri: demoUri }, position: defPos });
  const defGoal = defState.goals[defState.activeGoalIndex];
  const defSlice0 = await lsp.request("$/antt/slice", {
    textDocument: { uri: demoUri },
    position: defPos,
    pins: { j: 0 },
  });
  assert.equal(defSlice0.ok, true);
  const defJ0 = Object.fromEntries(defSlice0.results.map((r) => [defGoal.goal.boundary[r.idx].face, r]));
  assert.equal(defJ0["k = 0"]?.evaluated, true);
  assert.equal(defJ0["k = 0"]?.term, "x");
  const defSlice1 = await lsp.request("$/antt/slice", {
    textDocument: { uri: demoUri },
    position: defPos,
    pins: { j: 1 },
  });
  assert.equal(defSlice1.ok, true);
  const defJ1 = Object.fromEntries(defSlice1.results.map((r) => [defGoal.goal.boundary[r.idx].face, r]));
  assert.equal(defJ1["k = 0"]?.evaluated, true);
  assert.ok(defJ1["k = 0"]?.term.startsWith("hcom 0 1 x"), `unexpected j=1 slice: ${defJ1["k = 0"]?.term}`);
  console.log(`✓ $/antt/slice (k=1: i=1↦p j, j=1↦p i; deform j=0↦x, j=1↦hcom 0 1 x ...) + 3D hcomNet (dims=[${c3Net.dims}], tubes=${c3Net.tubes.length})`);

  // 21. General refinement under interval binders: Σ-types/pairs, records, dependent records, data constructors
  const sigmaText = `from std.Circle use S¹, base, loop
from std.Nat use ℕ, suc
from std.Path use Path, Singl, refl, ◌≡◌
from std.Torus use T², line₁, line₂, point, square

t2c : T² → S¹ × S¹
t2c point = (base, base)
t2c (line₁ i) = (loop i, base)
t2c (line₂ i) = (base, loop i)
t2c (square i i₁) = ({!  !}, {!  !})

singl_contract {ℓ} : {A : Type ℓ} {x y : A} (p : x ≡ y) → Path (Singl x) (x, refl) (y, p)
singl_contract {x = x} p = λ i. ({!  !}, {!  !})

record Pair : Type 0 where
  fst : S¹
  snd : S¹

rec_path : (r : Pair) → Path Pair r r
rec_path r = λ i. record { fst = {!  !}; snd = {!  !} }

record DepRec : Type 0 where
  pt : S¹
  lp : pt ≡ base

dep_rec_path : Path DepRec (record { pt = base; lp = refl }) (record { pt = base; lp = refl })
dep_rec_path = λ i. record { pt = {!  !}; lp = {!  !} }

nat_path : (n : ℕ) → Path ℕ (suc n) (suc n)
nat_path n = λ i. suc {!  !}
`;
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 9 },
    contentChanges: [{ text: sigmaText }],
  });
  const facesAt = async (needle, offset) => {
    const idx = sigmaText.indexOf(needle) + offset;
    assert.ok(idx >= offset, `needle not found: ${needle}`);
    const before = sigmaText.slice(0, idx).split("\n");
    const st = await lsp.request("$/antt/state", {
      textDocument: { uri: demoUri },
      position: { line: before.length - 1, character: before[before.length - 1].length },
    });
    return Object.fromEntries(
      st.goals[st.activeGoalIndex].goal.boundary.map((f) => [f.face, f.term?.glued])
    );
  };

  const sqFirstFaces = await facesAt("t2c (square i i₁) = ({!  !}, {!  !})", "t2c (square i i₁) = ({! ".length);
  assert.equal(sqFirstFaces["i = 0"], "base");
  assert.equal(sqFirstFaces["i = 1"], "base");
  assert.equal(sqFirstFaces["i₁ = 0"], "loop i");
  assert.equal(sqFirstFaces["i₁ = 1"], "loop i");

  const sqSecondFaces = await facesAt("t2c (square i i₁) = ({!  !}, {!  !})", "t2c (square i i₁) = ({!  !}, {! ".length);
  assert.equal(sqSecondFaces["i = 0"], "loop i₁");
  assert.equal(sqSecondFaces["i = 1"], "loop i₁");
  assert.equal(sqSecondFaces["i₁ = 0"], "base");
  assert.equal(sqSecondFaces["i₁ = 1"], "base");

  const depFirstFaces = await facesAt("singl_contract {x = x} p = λ i. ({!  !}, {!  !})", "singl_contract {x = x} p = λ i. ({! ".length);
  assert.equal(depFirstFaces["i = 0"], "x");
  assert.equal(depFirstFaces["i = 1"], "y");

  const recFstFaces = await facesAt("rec_path r = λ i. record { fst = {!  !}; snd = {!  !} }", "rec_path r = λ i. record { fst = {! ".length);
  assert.equal(recFstFaces["i = 0"], "r.fst");
  assert.equal(recFstFaces["i = 1"], "r.fst");

  const depRecPtFaces = await facesAt("dep_rec_path = λ i. record { pt = {!  !}; lp = {!  !} }", "dep_rec_path = λ i. record { pt = {! ".length);
  assert.equal(depRecPtFaces["i = 0"], "base");
  assert.equal(depRecPtFaces["i = 1"], "base");

  const natSucFaces = await facesAt("nat_path n = λ i. suc {!  !}", "nat_path n = λ i. suc {! ".length);
  assert.equal(natSucFaces["i = 0"], "n");
  assert.equal(natSucFaces["i = 1"], "n");

  console.log(`✓ General refinement boundary projection (product 2×4, dependent Σ, record, dependent record, data constructor)`);

  // 22. Disjunctive-face goal slicing respects goalId and never conflates branches
  const disjSliceText = `disj_slice : {A : Type 0} (f : 𝕀 → 𝕀 → A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (j k : 𝕀)
  → A [ k = 0 ↦ f i j ]
disj_slice f i = λ j k. {!  !}
`;
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: demoUri, version: 10 },
    contentChanges: [{ text: disjSliceText }],
  });
  const disjIdx = disjSliceText.indexOf("{!  !}") + "{! ".length;
  const disjBefore = disjSliceText.slice(0, disjIdx).split("\n");
  const disjPos = { line: disjBefore.length - 1, character: disjBefore[disjBefore.length - 1].length };
  const disjState = await lsp.request("$/antt/state", {
    textDocument: { uri: demoUri },
    position: disjPos,
  });
  assert.equal(disjState.goals.length, 2, "expected 2 disjunctive branch goals");
  assert.equal(disjState.activeGoalIndex, 0, "expected first branch selected on equal-span tie");
  const [g0, g1] = disjState.goals;
  assert.equal(g0.goal.cofibration, "i = 0");
  assert.equal(g1.goal.cofibration, "i = 1");

  const slice0 = await lsp.request("$/antt/slice", {
    textDocument: { uri: demoUri },
    position: disjPos,
    goalId: g0.id,
    pins: { j: 0 },
  });
  assert.equal(slice0.ok, true);
  assert.equal(slice0.results.length, 1);
  assert.equal(slice0.results[0].term, "f 0 0");

  const slice1 = await lsp.request("$/antt/slice", {
    textDocument: { uri: demoUri },
    position: disjPos,
    goalId: g1.id,
    pins: { j: 0 },
  });
  assert.equal(slice1.ok, true);
  assert.equal(slice1.results.length, 1);
  assert.equal(slice1.results[0].term, "f 1 0");

  const sliceStale = await lsp.request("$/antt/slice", {
    textDocument: { uri: demoUri },
    position: disjPos,
    goalId: "disj_slice/?99",
    pins: { j: 0 },
  });
  assert.equal(sliceStale.ok, true);
  assert.deepEqual(sliceStale.results, []);
  console.log(`✓ Disjunctive-face $/antt/slice (${g0.id}→f 0 0, ${g1.id}→f 1 0, stale→[])`);

  // 23. The opposite tube can delay a boundary mismatch in a probe.
  async function tubeProbe(version, left, right) {
    const text = `from std.Path use ◌≡◌

compose : {A : Type 0} {x y : A} {p q r : x ≡ y} → p ≡ r → q ≡ r → p ≡ q
compose {x = x} {y = y} {r = r} a b = λ j i. hcom 1 0 (r i)
  [ j = 0 ↦ k. ${left}
  | j = 1 ↦ k. {! ${right} !}
  | i = 0 ↦ k. x
  | i = 1 ↦ k. y
  ]
`;
    lsp.notify("textDocument/didChange", {
      textDocument: { uri: demoUri, version },
      contentChanges: [{ text }],
    });
    const state = await lsp.request("$/antt/state", {
      textDocument: { uri: demoUri },
      position: findPos(`{! ${right} !}`, 3, text),
    });
    return state.goals[state.activeGoalIndex].goal.probe;
  }

  const pending = await tubeProbe(11, "{!  !}", "a k i");
  assert.equal(pending.fits, true);
  assert.ok(pending.unchecked);
  assert.deepEqual(probeFeedback(pending), {
    kind: "pending", label: "Probe Partially Checked", text: pending.unchecked,
  });
  const refused = probeFeedback(await tubeProbe(12, "a k i", "a k i"));
  assert.equal(refused.kind, "err");
  assert.match(refused.text, /j = 1/);
  const checked = probeFeedback(await tubeProbe(13, "a k i", "b k i"));
  assert.equal(checked.kind, "ok");
  console.log("✓ hcom probe feedback (partially checked → refused → fits)");

  await lsp.request("shutdown", null);
  lsp.notify("exit", null);
  await new Promise((r) => proc.on("close", r));
  console.log("\nALL 23 END-TO-END TESTS PASSED!");
}

main().catch((err) => {
  console.error("TEST FAILED:", err);
  process.exit(1);
});
