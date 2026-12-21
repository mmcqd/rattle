#!/usr/bin/env node
/**
 * Unit tests for selective hcom introduction planning (`extension/src/hcom.ts`).
 */
import assert from "node:assert/strict";
import {
  buildDirectionPresets,
  extractFreeDims,
  formatHcomSnippet,
  pickFreshTubeVar,
  planTubeFaces,
  sortBoundaryFaces,
} from "../extension/src/hcom.ts";

// 1. Fixed dim under cofibration (`j = 1`) is excluded from freeDims
const j1Goal = {
  id: "conn_demo/?0",
  name: null,
  cofibration: "j = 1",
  context: [
    { name: "A", kind: "val", type: null, value: null, in_scope: true, note: null },
    { name: "x", kind: "val", type: null, value: null, in_scope: true, note: null },
    { name: "p", kind: "val", type: null, value: null, in_scope: true, note: null },
    { name: "i", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "j", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "k", kind: "dim", type: null, value: null, in_scope: true, note: null },
  ],
  goal: { glued: "A" },
  boundary: [
    { face: "k = 0", term: { glued: "x" } },
    { face: "i = 0", term: { glued: "x" } },
    { face: "i = 1", term: { glued: "hcom 0 1 x [ k = 0 ↦ m. x | k = 1 ↦ m. p m ]" } },
    { face: "k = 1", term: { glued: "p i" } },
  ],
  probe: null,
  unreachable: null,
  normal_note: null,
  computed: null,
};

const freeDims = extractFreeDims(j1Goal);
assert.deepEqual(freeDims, ["i", "k"], "j is fixed by cofibration and must not be a free dim");
assert.equal(pickFreshTubeVar(j1Goal.context), "m");

// 2. Boundary faces sorted cleanly by dim order
const sorted = sortBoundaryFaces(j1Goal.boundary, freeDims).map((f) => f.face);
assert.deepEqual(sorted, ["i = 0", "i = 1", "k = 0", "k = 1"]);

// 3. Matching endpoint hcom (`i = 1 ↦ hcom 0 1 …`) promotes `0 → i` to the top preset
const presets = buildDirectionPresets(j1Goal.boundary, freeDims);
assert.equal(presets[0].label, "0 → i");
assert.equal(presets[0].matchedFace, "i = 1");
assert.deepEqual(presets[0].defaultFaces, ["k = 0", "k = 1"]);
assert.equal(presets[1].label, "0 → 1");
assert.deepEqual(presets[1].defaultFaces, ["i = 0", "i = 1", "k = 0", "k = 1"]);

// 4. `planTubeFaces` for `0 → i` skips `i = 0` (collapses to cap) and `i = 1` (fill endpoint)
const plan0i = planTubeFaces(j1Goal.boundary, freeDims, "0", "i");
assert.deepEqual(
  plan0i.filter((o) => o.picked).map((o) => o.face),
  ["k = 0", "k = 1"]
);
const i0Opt = plan0i.find((o) => o.face === "i = 0");
const i1Opt = plan0i.find((o) => o.face === "i = 1");
assert.equal(i0Opt?.picked, false);
assert.match(i0Opt?.reason ?? "", /collapses to cap/);
assert.equal(i1Opt?.picked, false);
assert.match(i1Opt?.reason ?? "", /fill endpoint/);

// 5. `∙_refl` style (`k → 1`): `k = 0` is `hcom 0 1`, `k → 1` matches `k = 0` and only picks `i = 0, i = 1`
const reflFaces = [
  { face: "k = 0", term: { glued: "hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ _. b ]" } },
  { face: "k = 1", term: { glued: "p i" } },
  { face: "i = 0", term: { glued: "a" } },
  { face: "i = 1", term: { glued: "b" } },
];
const reflPresets = buildDirectionPresets(reflFaces, ["k", "i"]);
assert.equal(reflPresets[0].label, "k → 1");
assert.equal(reflPresets[0].matchedFace, "k = 0");
assert.deepEqual(reflPresets[0].defaultFaces, ["i = 0", "i = 1"]);

// 6. 1D path goal only offers `0 → 1` and `1 → 0` (no empty-tube fillers)
const pathFaces = [
  { face: "i = 0", term: { glued: "n" } },
  { face: "i = 1", term: { glued: "n" } },
];
const pathPresets = buildDirectionPresets(pathFaces, ["i"]);
assert.deepEqual(
  pathPresets.map((p) => p.label),
  ["0 → 1", "1 → 0"]
);

// 7. Partial boundary (nested `i = 1` tube where `j = 1` is unconstrained) offers `j = 1` unchecked when composing `0 → 1`,
//    but NOT when filling `0 → j` (since `j` is the fill axis)
const partialFaces = [
  { face: "k = 0", term: { glued: "x" } },
  { face: "k = 1", term: { glued: "p j" } },
  { face: "j = 0", term: null, unfilledHole: { label: "?1", range: { start: { line: 19, character: 15 }, end: { line: 19, character: 21 } } } },
];
const planCompose = planTubeFaces(partialFaces, ["j", "k"], "0", "1");
assert.equal(planCompose.find((o) => o.face === "j = 1")?.picked, false);
assert.equal(planCompose.find((o) => o.face === "j = 1")?.isBoundary, false);
const planFillJ = planTubeFaces(partialFaces, ["j", "k"], "0", "j");
assert.equal(planFillJ.find((o) => o.face === "j = 1"), undefined);
assert.deepEqual(
  planFillJ.filter((o) => o.picked).map((o) => o.face),
  ["k = 0", "k = 1"]
);

// 8. Symbolic-to-symbolic `i → j` skips diagonal `i = j` / `j = i`
const diagFaces = [
  { face: "m = 0", term: { glued: "x" } },
  { face: "m = j", term: { glued: "p j" } },
];
const planDiag = planTubeFaces(diagFaces, ["j", "m"], "j", "m");
assert.equal(planDiag.find((o) => o.face === "m = j")?.picked, false);
assert.equal(planDiag.find((o) => o.face === "m = 0")?.picked, true);

// 9. Snippet formatting (with chosen endpoints, zero faces, and custom tabstops)
const snippet2 = formatHcomSnippet({
  from: "0",
  to: "i",
  selectedFaces: ["k = 0", "k = 1"],
  kName: "m",
  freeDims: ["i", "k"],
  probeInner: "",
  agdaStyle: true,
  sysIndent: "    ",
  needsParens: false,
});
assert.equal(
  snippet2,
  "hcom 0 i {! $0 !}\n    [ k = 0 ↦ m. {!  !}\n    | k = 1 ↦ m. {!  !}\n    ]"
);

const snippetEmpty = formatHcomSnippet({
  from: "0",
  to: "i",
  selectedFaces: [],
  kName: "m",
  freeDims: ["i", "k"],
  probeInner: "x",
  agdaStyle: true,
  sysIndent: "    ",
  needsParens: true,
});
assert.equal(snippetEmpty, "(hcom 0 i x [])");

// 10. A probe must occupy just the cap, leaving the first tube as the next tabstop.
const withCap = (probeInner) => formatHcomSnippet({
  from: "1",
  to: "0",
  selectedFaces: ["j = 0"],
  kName: "k",
  freeDims: ["j", "i"],
  probeInner,
  agdaStyle: true,
  sysIndent: "  ",
  needsParens: false,
});
const tube = "\n  [ j = 0 ↦ k. {! $0 !}\n  ]";
assert.equal(withCap("diagonal i"), "hcom 1 0 (diagonal i)" + tube);
assert.equal(withCap("(diagonal i)"), "hcom 1 0 (diagonal i)" + tube);
assert.equal(withCap("(f x) (g i)"), "hcom 1 0 ((f x) (g i))" + tube);
assert.equal(withCap("f {a = x} i"), "hcom 1 0 (f {a = x\\} i)" + tube);
assert.equal(withCap("p.0"), "hcom 1 0 p.0" + tube);

console.log("ALL 10 HCOM INTRODUCTION TESTS PASSED!");
