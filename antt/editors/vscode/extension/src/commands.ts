import * as vscode from "vscode";
import type {
  ConstraintsResponse,
  EditResponse,
  EditsResponse,
  HelperResponse,
  NormalFormResponse,
  SliceResponse,
} from "./types";
import type { InfoViewAction } from "./protocol";
import { advancePosition, insideHolePosition } from "./holes";
import {
  buildDirectionPresets,
  extractFreeDims,
  formatHcomSnippet,
  pickFreshTubeVar,
  planTubeFaces,
} from "./hcom";
import { AnttSession, focusAtPosition, toVsRange, useAgdaHoles } from "./client";

interface CommandTargetArg {
  uri?: string;
  position?: { line: number; character: number };
}

interface ResolvedTarget {
  uri: vscode.Uri;
  position: vscode.Position;
  selection?: vscode.Selection;
}

function resolveTarget(arg?: CommandTargetArg): ResolvedTarget | null {
  if (arg?.uri && arg.position) {
    return {
      uri: vscode.Uri.parse(arg.uri),
      position: new vscode.Position(arg.position.line, arg.position.character),
    };
  }
  const editor = vscode.window.activeTextEditor;
  if (!editor || editor.document.languageId !== "antt") {
    return null;
  }
  return {
    uri: editor.document.uri,
    position: editor.selection.active,
    selection: editor.selection,
  };
}

function posParams(uri: vscode.Uri, pos: vscode.Position) {
  return {
    textDocument: { uri: uri.toString() },
    position: { line: pos.line, character: pos.character },
  };
}

export async function dispatchAction(
  session: AnttSession,
  action: InfoViewAction,
  uri: vscode.Uri,
  pos: vscode.Position,
  variable?: string
): Promise<void> {
  switch (action) {
    case "openHole":
      await runOpenHole(session, uri, pos);
      break;
    case "refine":
      await runRefine(session, uri, pos);
      break;
    case "auto":
      await runAuto(session, uri, pos);
      break;
    case "solve":
      await runSolve(session, uri, pos);
      break;
    case "split":
      if (variable) {
        await runSplit(session, uri, pos, variable);
      } else {
        await runSplitPrompt(session, uri, pos);
      }
      break;
    case "splitPrompt":
      await runSplitPrompt(session, uri, pos);
      break;
    case "helper":
      await runHelper(session, uri, pos);
      break;
    case "introHcom":
      await runIntroHcom(session, uri, pos);
      break;
    case "normalForm":
      await runNormalForm(session, uri, pos);
      break;
    case "constraints":
      await runConstraints(session, uri, pos);
      break;
  }
}

export async function runLoadAndExpand(session: AnttSession): Promise<void> {
  const editor = vscode.window.activeTextEditor;
  if (!editor || editor.document.languageId !== "antt" || !session.isExtendedSupported()) {
    return;
  }
  const infoView = session.getInfoView();
  if (!infoView?.isOpen()) {
    infoView?.open(true);
  }
  const uri = editor.document.uri;
  const cur = editor.selection.active;
  const state = await session.requestState(uri, cur);
  if (!state) return;

  // Collect unique non-probe `?` / `?name` holes sorted in ascending document order.
  const seen = new Set<string>();
  const toExpand = state.goals
    .filter((g) => !g.isProbe && g.holeText.startsWith("?"))
    .filter((g) => {
      const k = `${g.range.start.line}:${g.range.start.character}-${g.range.end.line}:${g.range.end.character}`;
      if (seen.has(k)) return false;
      seen.add(k);
      return true;
    })
    .sort((a, b) =>
      a.range.start.line !== b.range.start.line
        ? a.range.start.line - b.range.start.line
        : a.range.start.character - b.range.start.character
    );

  if (toExpand.length > 0) {
    const activeExpanded = toExpand.find((g) => toVsRange(g.range).contains(cur));
    let targetCursor: vscode.Position | null = null;
    if (activeExpanded) {
      let delta = 0;
      for (const h of toExpand) {
        if (
          h.range.start.line === activeExpanded.range.start.line &&
          h.range.start.character < activeExpanded.range.start.character
        ) {
          delta += "{!  !}".length - (h.range.end.character - h.range.start.character);
        }
      }
      targetCursor = new vscode.Position(
        activeExpanded.range.start.line,
        activeExpanded.range.start.character + delta + 3
      );
    }

    const wsEdit = new vscode.WorkspaceEdit();
    for (const g of toExpand) {
      wsEdit.replace(uri, toVsRange(g.range), "{!  !}");
    }
    await vscode.workspace.applyEdit(wsEdit);
    if (targetCursor) {
      editor.selection = new vscode.Selection(targetCursor, targetCursor);
    }
    vscode.window.setStatusBarMessage(
      `AnTT: Expanded ${toExpand.length} hole${toExpand.length === 1 ? "" : "s"} to {!  !}`,
      2500
    );
  } else {
    vscode.window.setStatusBarMessage(
      `AnTT: Loaded (${state.goals.length} goal${state.goals.length === 1 ? "" : "s"})`,
      2000
    );
  }
  await session.refreshActiveEditor(true);
}

async function runOpenHole(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const state = await session.requestState(uri, pos);
  const goal = state && state.activeGoalIndex !== null ? state.goals[state.activeGoalIndex] : null;
  if (!goal) {
    vscode.window.showWarningMessage("AnTT: Place the cursor on a hole to open it.");
    return;
  }
  const range = toVsRange(goal.range);
  if (goal.isProbe) {
    const doc = await vscode.workspace.openTextDocument(uri);
    await focusAtPosition(uri, insideHolePosition(doc, range));
    return;
  }
  const wsEdit = new vscode.WorkspaceEdit();
  wsEdit.replace(uri, range, "{!  !}");
  await vscode.workspace.applyEdit(wsEdit);
  await focusAtPosition(
    uri,
    new vscode.Position(goal.range.start.line, goal.range.start.character + 3)
  );
  session.scheduleRefresh(15);
}

async function runRefine(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const res = await session.request<EditResponse>("$/antt/refine", posParams(uri, pos));
  if (!res) return;
  if (res.ok && res.edit) {
    await session.applyHoleEdit(uri, res.edit);
  } else if (res.error) {
    vscode.window.showWarningMessage(`AnTT Refine: ${res.error}`);
  }
}

async function runAuto(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const res = await session.request<EditResponse>("$/antt/auto", posParams(uri, pos));
  if (!res) return;
  if (res.ok && res.edit) {
    await session.applyTextEdits(uri, [res.edit]);
  } else if (res.error) {
    vscode.window.showWarningMessage(`AnTT Auto: ${res.error}`);
  }
}

async function runSolve(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const res = await session.request<EditsResponse>("$/antt/solve", posParams(uri, pos));
  if (!res) return;
  if (res.ok && res.edits && res.edits.length > 0) {
    await session.applyTextEdits(uri, res.edits);
  } else if (res.error) {
    vscode.window.showWarningMessage(`AnTT Solve: ${res.error}`);
  }
}

async function runSplitPrompt(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const state = session.getInfoView()?.getLastState();
  const activeGoal =
    state && state.activeGoalIndex !== null ? state.goals[state.activeGoalIndex] : null;
  const candidates = activeGoal?.splittableVars ?? [];

  const variable =
    candidates.length > 0
      ? await vscode.window.showQuickPick(candidates, {
          placeHolder: "Choose variable to case-split",
        })
      : await vscode.window.showInputBox({
          prompt: "Variable name to case-split at this hole",
        });
  if (!variable) return;
  await runSplit(session, uri, pos, variable);
}

async function runSplit(
  session: AnttSession,
  uri: vscode.Uri,
  pos: vscode.Position,
  variable: string
): Promise<void> {
  const res = await session.request<EditResponse>("$/antt/split", {
    ...posParams(uri, pos),
    variable,
  });
  if (!res) return;
  if (res.ok && res.edit) {
    await session.applyHoleEdit(uri, res.edit);
  } else if (res.error) {
    vscode.window.showWarningMessage(`AnTT Split: ${res.error}`);
  }
}

async function runHelper(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const res = await session.request<HelperResponse>("$/antt/helper", posParams(uri, pos));
  if (!res) return;
  if (!res.ok || !res.signature || !res.call) {
    vscode.window.showWarningMessage(`AnTT Helper: ${res.error ?? "could not synthesize helper"}`);
    return;
  }
  const wsEdit = new vscode.WorkspaceEdit();
  if (res.holeRange) {
    wsEdit.replace(uri, toVsRange(res.holeRange), res.call);
  }
  const insertAt = res.insertPosition
    ? new vscode.Position(res.insertPosition.line, res.insertPosition.character)
    : new vscode.Position(0, 0);
  const helperName = res.signature.replace(/^pub\s+/, "").split(/\s*[:{⦃]/)[0].trim();
  const agdaStyle = useAgdaHoles();
  const holeBody = agdaStyle ? "{!  !}" : "?";
  const prefix = `${res.signature}\n${helperName} = `;
  wsEdit.insert(uri, insertAt, `${prefix}${holeBody}\n\n`);
  await vscode.workspace.applyEdit(wsEdit);
  if (agdaStyle) {
    await focusAtPosition(uri, advancePosition(insertAt, `${prefix}{! `));
  }
  session.scheduleRefresh(15);
}

async function runIntroHcom(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const state = await session.requestState(uri, pos);
  const goal = state && state.activeGoalIndex !== null ? state.goals[state.activeGoalIndex] : null;
  if (!goal) {
    vscode.window.showWarningMessage("AnTT: Place the cursor inside a cubical hole to introduce hcom.");
    return;
  }
  const faces = goal.goal.boundary ?? [];
  const freeDims = extractFreeDims(goal.goal);
  if (faces.length === 0 && freeDims.length === 0) {
    vscode.window.showWarningMessage(
      "AnTT: This hole has no cubical boundary faces or free dimensions for hcom."
    );
    return;
  }

  const presets = buildDirectionPresets(faces, freeDims);
  interface DirQuickPickItem extends vscode.QuickPickItem {
    from: string | null;
    to: string | null;
    isCustom?: boolean;
  }
  const dirItems: DirQuickPickItem[] = presets.map((p) => {
    const kindNote =
      p.kind === "compose"
        ? p.from === "0"
          ? "compose"
          : "compose (reverse)"
        : `fill along ${p.from === "0" || p.from === "1" ? p.to : p.from}`;
    const matchNote = p.matchedFace ? ` · matches ${p.matchedFace}` : "";
    const tubeSummary = p.defaultFaces.length > 0 ? p.defaultFaces.join(", ") : "none";
    return {
      label: p.label,
      description: `${kindNote}${matchNote}`,
      detail: `tubes: ${tubeSummary}`,
      from: p.from,
      to: p.to,
    };
  });
  dirItems.push({
    label: "Custom direction…",
    description: "enter endpoints (e.g. i j) or leave blank for snippet choices",
    from: null,
    to: null,
    isCustom: true,
  });

  const dirChoice = await vscode.window.showQuickPick(dirItems, {
    title: "AnTT: hcom direction (from → to)",
    placeHolder: "Pick composition or filler direction (Enter to insert, Esc to cancel)",
    matchOnDescription: true,
  });
  if (!dirChoice) return;

  let from: string | null = dirChoice.from;
  let to: string | null = dirChoice.to;
  if (dirChoice.isCustom) {
    const dimHint = freeDims.length > 0 ? `0, 1, ${freeDims.join(", ")}` : "0, 1";
    const raw = await vscode.window.showInputBox({
      title: "AnTT: Custom hcom endpoints",
      prompt: `Enter \`from to\` separated by a space (dims: ${dimHint}), or leave empty for snippet choices`,
      placeHolder: freeDims.length >= 2 ? `${freeDims[0]} ${freeDims[1]}` : "0 1",
    });
    if (raw === undefined) return;
    const parts = raw.trim().split(/\s+/).filter(Boolean);
    from = parts[0] ?? null;
    to = parts[1] ?? null;
  }

  const selectedFaces = planTubeFaces(faces, freeDims, from, to)
    .filter((opt) => opt.picked)
    .map((opt) => opt.face);

  const kName = pickFreshTubeVar(goal.goal.context ?? []);
  const probeInner =
    goal.isProbe && goal.holeText.length >= 4 ? goal.holeText.slice(2, -2).trim() : "";

  const doc = await vscode.workspace.openTextDocument(uri);
  const startPos = new vscode.Position(goal.range.start.line, goal.range.start.character);
  const lineText = doc.lineAt(startPos.line).text;
  const lineIndent = lineText.match(/^\s*/)?.[0] ?? "";
  const sysIndent = lineIndent + "  ";
  const beforeHole = lineText.slice(0, startPos.character).trimEnd();
  const needsParens =
    beforeHole.length > 0 &&
    !/[=.↦(\[{,;]$/.test(beforeHole) &&
    !/\b(in|then|else)$/.test(beforeHole);

  const snippetStr = formatHcomSnippet({
    from,
    to,
    selectedFaces,
    kName,
    freeDims,
    probeInner,
    agdaStyle: useAgdaHoles(),
    sysIndent,
    needsParens,
  });

  const existing = vscode.window.visibleTextEditors.find(
    (e) => e.document.uri.toString() === uri.toString()
  );
  const editor = await vscode.window.showTextDocument(doc, {
    viewColumn: existing?.viewColumn ?? vscode.ViewColumn.One,
    preserveFocus: false,
  });
  await editor.insertSnippet(new vscode.SnippetString(snippetStr), toVsRange(goal.range));
  session.scheduleRefresh(15);
}

async function runNormalForm(
  session: AnttSession,
  uri: vscode.Uri,
  pos: vscode.Position,
  sel?: vscode.Selection
): Promise<void> {
  const range =
    sel && !sel.isEmpty
      ? {
          start: { line: sel.start.line, character: sel.start.character },
          end: { line: sel.end.line, character: sel.end.character },
        }
      : {
          start: { line: pos.line, character: pos.character },
          end: { line: pos.line, character: pos.character },
        };

  let res = await session.request<NormalFormResponse>("$/antt/normalForm", {
    textDocument: { uri: uri.toString() },
    range,
  });
  if (!res) return;

  if (!res.ok && res.error?.includes("empty")) {
    const state = session.getInfoView()?.getLastState();
    const activeGoal =
      state && state.activeGoalIndex !== null ? state.goals[state.activeGoalIndex] : null;
    const goalType = activeGoal?.goal.goal?.glued;
    const expr = await vscode.window.showInputBox({
      prompt: goalType
        ? "Expression to normalize in this hole's context (leave empty to normalize the goal type)"
        : "Expression to normalize in this hole's context",
      placeHolder: goalType ?? undefined,
    });
    if (expr === undefined) return;
    const targetExpr = expr.trim() || goalType;
    if (!targetExpr) return;
    res = await session.request<NormalFormResponse>("$/antt/normalForm", {
      textDocument: { uri: uri.toString() },
      range,
      expression: targetExpr,
      abstractDefinitions: !expr.trim(),
    });
    if (!res) return;
  }

  if (res.ok && res.text !== undefined) {
    const note = res.proofsLeft ? "\n\n(proof subterms left unevaluated)" : "";
    session.getInfoView()?.showExtra("Normal Form", `${res.text}${note}`);
  } else if (res.error) {
    vscode.window.showWarningMessage(`AnTT Normalize: ${res.error}`);
  }
}

export async function runNormalizeGoal(
  session: AnttSession,
  uri: vscode.Uri,
  pos: vscode.Position,
  goalKey: string,
  expression: string,
  abstractDefinitions: boolean
): Promise<void> {
  const res = await session.request<NormalFormResponse>("$/antt/normalForm", {
    textDocument: { uri: uri.toString() },
    range: {
      start: { line: pos.line, character: pos.character },
      end: { line: pos.line, character: pos.character },
    },
    expression,
    abstractDefinitions,
  });
  const infoView = session.getInfoView();
  if (res?.ok && res.text !== undefined) {
    const note = res.proofsLeft ? "proof subterms left unevaluated" : undefined;
    infoView?.showGoalNormal(goalKey, res.text, abstractDefinitions, note);
  } else {
    infoView?.showGoalNormal(goalKey, null, abstractDefinitions);
    if (res?.error) {
      vscode.window.showWarningMessage(`AnTT Normalize Goal: ${res.error}`);
    }
  }
}

export async function runSliceFaces(
  session: AnttSession,
  uri: vscode.Uri,
  pos: vscode.Position,
  goalId: string | undefined,
  sliceKey: string,
  pins: Record<string, 0 | 1>
): Promise<void> {
  const res = await session.request<SliceResponse>(
    "$/antt/slice",
    { ...posParams(uri, pos), ...(goalId ? { goalId } : {}), pins },
    { silent: true }
  );
  if (res?.ok && res.results) {
    session.getInfoView()?.showSliceResult(sliceKey, res.results);
  }
}

async function runConstraints(session: AnttSession, uri: vscode.Uri, pos: vscode.Position): Promise<void> {
  const res = await session.request<ConstraintsResponse>("$/antt/constraints", posParams(uri, pos));
  if (!res) return;
  if (!res.ok) {
    vscode.window.showWarningMessage(`AnTT Constraints: ${res.error ?? "failed"}`);
    return;
  }
  const lines: string[] = [];
  if (res.solved && res.solved.length > 0) {
    lines.push("Solvable holes:");
    for (const s of res.solved) {
      lines.push(`  L${s.range.start.line + 1}:${s.range.start.character + 1} := ${s.term}`);
    }
  }
  if (res.waiting && res.waiting.length > 0) {
    lines.push("Waiting constraints:");
    for (const w of res.waiting) {
      lines.push(`  L${w.range.start.line + 1}:${w.range.start.character + 1}  ${w.text}`);
    }
  }
  if (res.blanks && res.blanks.length > 0) {
    lines.push("Open blanks:");
    for (const b of res.blanks) {
      lines.push(`  L${b.range.start.line + 1}:${b.range.start.character + 1}  ${b.id}`);
    }
  }
  session.getInfoView()?.showExtra(
    "Constraints",
    lines.length > 0 ? lines.join("\n") : "No waiting constraints or open blanks."
  );
}

export async function runToggleImplicits(session: AnttSession): Promise<void> {
  const res = await session.request<{ showImplicits: boolean }>("$/antt/toggleImplicits", {});
  if (!res) return;
  vscode.window.setStatusBarMessage(
    `AnTT: Implicits ${res.showImplicits ? "shown" : "hidden"}`,
    2500
  );
  await session.refreshActiveEditor(true);
}

function jumpHole(session: AnttSession, direction: 1 | -1): void {
  const editor = vscode.window.activeTextEditor;
  const state = session.getInfoView()?.getLastState();
  if (!editor || !state || state.goals.length === 0) return;

  const cur = editor.selection.active;
  const goals = state.goals;
  const currentIdx = goals.findIndex((g) => toVsRange(g.range).contains(cur));
  let target = goals[0];
  if (currentIdx !== -1) {
    target = goals[(currentIdx + direction + goals.length) % goals.length];
  } else if (direction === 1) {
    target =
      goals.find(
        (g) =>
          g.range.start.line > cur.line ||
          (g.range.start.line === cur.line && g.range.start.character > cur.character)
      ) ?? goals[0];
  } else {
    for (let i = goals.length - 1; i >= 0; i--) {
      const g = goals[i];
      if (
        g.range.end.line < cur.line ||
        (g.range.end.line === cur.line && g.range.end.character < cur.character)
      ) {
        target = g;
        break;
      }
      if (i === 0) {
        target = goals[goals.length - 1];
      }
    }
  }
  const range = toVsRange(target.range);
  const p = insideHolePosition(editor.document, range);
  editor.selection = new vscode.Selection(p, p);
  editor.revealRange(range, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
}

export function registerCommands(context: vscode.ExtensionContext, session: AnttSession): void {
  const infoView = () => session.getInfoView();
  context.subscriptions.push(
    vscode.commands.registerCommand("antt.toggleInfoView", () => {
      infoView()?.toggle();
      if (infoView()?.isOpen()) {
        void session.refreshActiveEditor(true);
      }
    }),
    vscode.commands.registerCommand("antt.load", () => runLoadAndExpand(session)),
    vscode.commands.registerCommand("antt.openHole", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runOpenHole(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.refine", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runRefine(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.split", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runSplitPrompt(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.auto", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runAuto(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.solve", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runSolve(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.helper", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runHelper(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.introHcom", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runIntroHcom(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.normalForm", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runNormalForm(session, t.uri, t.position, t.selection);
    }),
    vscode.commands.registerCommand("antt.normalizeGoal", async () => {
      if (!infoView()?.isOpen()) {
        infoView()?.open(true);
        await session.refreshActiveEditor(true);
      }
      infoView()?.cycleGoalNormal();
    }),
    vscode.commands.registerCommand("antt.constraints", async (arg?: CommandTargetArg) => {
      const t = resolveTarget(arg);
      if (t) await runConstraints(session, t.uri, t.position);
    }),
    vscode.commands.registerCommand("antt.toggleImplicits", () => runToggleImplicits(session)),
    vscode.commands.registerCommand("antt.nextHole", () => jumpHole(session, 1)),
    vscode.commands.registerCommand("antt.prevHole", () => jumpHole(session, -1)),
    vscode.commands.registerCommand("antt.restartServer", () => session.restart())
  );
}
