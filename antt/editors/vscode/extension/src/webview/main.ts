import type { AnttStateResponse, CursorInfo, GoalItem } from "../types";
import type { HostToWebviewMessage, InfoViewAction } from "../protocol";
import type { SliceOverride } from "./cubical";
import { createCubicalViewState, renderCubicalVisualizer } from "./cubeViews";
import { probeFeedback } from "./probe";
import {
  esc,
  fmtPos,
  getRootEl,
  hideTooltip,
  highlightFaceRows,
  postMessage,
  renderInteractiveTerm,
} from "./dom";

interface GoalNormState {
  key: string;
  mode: "folded" | "normal" | "loading" | "unfolded";
  text: string | null;
  note: string | null;
}

let currentState: AnttStateResponse | null = null;
let pinned = false;
let goalNorm: GoalNormState = { key: "", mode: "folded", text: null, note: null };
let extraPanel: { title: string; body: string } | null = null;
const cubicalState = createCubicalViewState();

window.addEventListener("mousemove", (e) => {
  if (!cubicalState.cubeDrag.active) return;
  const dx = e.clientX - cubicalState.cubeDrag.lastX;
  const dy = e.clientY - cubicalState.cubeDrag.lastY;
  if (Math.abs(dx) + Math.abs(dy) > 2) {
    cubicalState.cubeDrag.moved = true;
  }
  cubicalState.cubeRot.yaw -= dx * 0.012;
  cubicalState.cubeRot.pitch = Math.max(
    -1.4,
    Math.min(1.4, cubicalState.cubeRot.pitch + dy * 0.012)
  );
  cubicalState.cubeDrag.lastX = e.clientX;
  cubicalState.cubeDrag.lastY = e.clientY;
  if (cubicalState.active3DRedraw) {
    cubicalState.active3DRedraw();
  }
});

window.addEventListener("mouseup", () => {
  cubicalState.cubeDrag.active = false;
});

function renderGoalCard(goalItem: GoalItem, uri: string): HTMLDivElement {
  const g = goalItem.goal;
  const inter = goalItem.interactive;
  const splittable = new Set(goalItem.splittableVars || []);
  const card = document.createElement("div");
  card.className = "card active-goal";

  const hdr = document.createElement("div");
  hdr.className = "card-header";
  const title = document.createElement("div");
  title.className = "card-title";
  const holeLabel = goalItem.name ? `?${goalItem.name}` : goalItem.id;
  title.innerHTML = `<span>Goal <code>${esc(holeLabel)}</code></span>`;

  const locBadge = document.createElement("span");
  locBadge.className = "badge clickable";
  locBadge.textContent = fmtPos(goalItem.range);
  locBadge.title = "Jump to hole in editor";
  locBadge.addEventListener("click", () => {
    postMessage({ type: "jumpTo", location: { uri, range: goalItem.range } });
  });
  title.appendChild(locBadge);

  if (g.cofibration) {
    const cofBadge = document.createElement("span");
    cofBadge.className = "badge cof";
    cofBadge.textContent = `under ${g.cofibration}`;
    title.appendChild(cofBadge);
  }
  hdr.appendChild(title);

  if (pinned) {
    const jumpBtn = document.createElement("button");
    jumpBtn.textContent = "Jump to pinned";
    jumpBtn.addEventListener("click", () => {
      postMessage({ type: "jumpTo", location: { uri, range: goalItem.range } });
    });
    hdr.appendChild(jumpBtn);
  }
  card.appendChild(hdr);

  // Action Bar: Left = Hole Edit actions, Right = Read-only Inspect actions
  const actions = document.createElement("div");
  actions.className = "action-bar";
  const posPayload = { uri, position: goalItem.range.start };

  const editGroup = document.createElement("div");
  editGroup.className = "action-group";
  const probeInner =
    goalItem.isProbe && typeof goalItem.holeText === "string"
      ? goalItem.holeText.slice(2, -2).trim()
      : "";

  const editBtns: Array<{ label: string; title: string; cmd: InfoViewAction; primary?: boolean }> = [
    ...(!goalItem.isProbe
      ? [
          {
            label: "Open {! !}",
            title: "Convert ? hole to editable {!  !} (C-c C-o, or C-c C-l for all)",
            cmd: "openHole" as const,
          },
        ]
      : []),
    { label: "Refine", title: "Refine hole (C-c C-r)", cmd: "refine", primary: true },
    { label: "Auto", title: "Proof search (C-c C-a)", cmd: "auto" },
    { label: "Solve", title: "Solve hole via _ (C-c C-s)", cmd: "solve" },
    ...(probeInner.length > 0
      ? [{ label: "Helper", title: "Synthesize helper signature (C-c C-h)", cmd: "helper" as const }]
      : []),
  ];
  for (const b of editBtns) {
    const btn = document.createElement("button");
    btn.textContent = b.label;
    btn.title = b.title;
    if (b.primary) btn.className = "primary";
    btn.addEventListener("click", () => {
      postMessage({ type: "action", action: b.cmd, ...posPayload });
    });
    editGroup.appendChild(btn);
  }

  const inspectGroup = document.createElement("div");
  inspectGroup.className = "action-group";
  const inspectBtns: Array<{ label: string; title: string; cmd: InfoViewAction }> = [
    { label: "Normalize…", title: "Compute normal form in this context (C-c C-n)", cmd: "normalForm" },
    { label: "Constraints", title: "Show waiting constraints & solvable holes (C-c C-=)", cmd: "constraints" },
  ];
  for (const b of inspectBtns) {
    const btn = document.createElement("button");
    btn.className = "ghost";
    btn.textContent = b.label;
    btn.title = b.title;
    btn.addEventListener("click", () => {
      postMessage({ type: "action", action: b.cmd, ...posPayload });
    });
    inspectGroup.appendChild(btn);
  }

  actions.append(editGroup, inspectGroup);
  card.appendChild(actions);

  const body = document.createElement("div");
  body.className = "card-body";

  if (g.unreachable) {
    const u = document.createElement("div");
    u.className = "code-block probe-ok";
    u.textContent = `Unreachable hole: ${g.unreachable}`;
    body.appendChild(u);
  }

  // Expected Goal Type (folded by default; normalize on demand via header link or C-c C-g)
  const computedText =
    g.computed || (g.goal?.normal && g.goal.normal !== g.goal.glued ? g.goal.normal : null);
  if (g.goal?.glued) {
    const goalGlued = g.goal.glued;
    const gKey = `${uri}#${goalItem.id}#${goalGlued}`;
    if (goalNorm.key !== gKey) {
      goalNorm = { key: gKey, mode: "folded", text: null, note: null };
    }

    const requestUnfoldOpaque = () => {
      goalNorm = { key: gKey, mode: "loading", text: null, note: null };
      render();
      postMessage({
        type: "normalizeGoal",
        uri,
        position: goalItem.range.start,
        goalKey: gKey,
        expression: goalGlued,
        abstractDefinitions: true,
      });
    };

    const sec = document.createElement("div");
    const hdrRow = document.createElement("div");
    hdrRow.className = "section-header-row";

    const lbl = document.createElement("div");
    lbl.className = "section-label";
    lbl.style.margin = "0";
    if (goalNorm.mode === "normal") {
      lbl.textContent = g.computed ? "Expected Type · Computed" : "Expected Type · Normal";
    } else if (goalNorm.mode === "unfolded") {
      lbl.textContent = "Expected Type · Unfolded";
    } else if (goalNorm.mode === "loading") {
      lbl.textContent = "Expected Type · Normalizing…";
    } else {
      lbl.textContent = "Expected Type";
    }
    hdrRow.appendChild(lbl);

    const ctrlRow = document.createElement("div");
    ctrlRow.className = "inline-toggle-group";

    if (goalNorm.mode === "folded") {
      const normBtn = document.createElement("button");
      normBtn.className = "inline-toggle";
      normBtn.textContent = "Normalize";
      normBtn.title = "Normalize goal type (C-c C-g)";
      normBtn.addEventListener("click", () => {
        if (computedText) {
          goalNorm = { key: gKey, mode: "normal", text: computedText, note: null };
          render();
        } else {
          requestUnfoldOpaque();
        }
      });
      ctrlRow.appendChild(normBtn);
    } else {
      if (goalNorm.mode === "normal") {
        const unfoldBtn = document.createElement("button");
        unfoldBtn.className = "inline-toggle";
        unfoldBtn.textContent = "Unfold opaque";
        unfoldBtn.title = "Normalize unfolding opaque definitions too";
        unfoldBtn.addEventListener("click", requestUnfoldOpaque);
        ctrlRow.appendChild(unfoldBtn);
      }
      const foldBtn = document.createElement("button");
      foldBtn.className = "inline-toggle";
      foldBtn.textContent = "Folded";
      foldBtn.title = "Show folded goal type (C-c C-g)";
      foldBtn.addEventListener("click", () => {
        goalNorm = { key: gKey, mode: "folded", text: null, note: null };
        render();
      });
      ctrlRow.appendChild(foldBtn);
    }

    hdrRow.appendChild(ctrlRow);
    sec.appendChild(hdrRow);

    const block = document.createElement("div");
    const isNormalized = goalNorm.mode === "normal" || goalNorm.mode === "unfolded";
    block.className = `code-block ${isNormalized ? "goal-computed" : "goal-type"}`;
    if (goalNorm.mode === "normal" && computedText) {
      const names = g.computed ? inter?.computed : inter?.goalNormal;
      block.appendChild(renderInteractiveTerm(computedText, names));
    } else if (goalNorm.mode === "unfolded" && goalNorm.text !== null) {
      block.textContent = goalNorm.text;
      if (goalNorm.text === goalGlued || goalNorm.note) {
        const noteEl = document.createElement("div");
        noteEl.className = "cubical-hint";
        noteEl.style.textAlign = "left";
        noteEl.style.marginTop = "4px";
        noteEl.textContent =
          goalNorm.text === goalGlued ? "(already in normal form)" : `(${goalNorm.note})`;
        block.appendChild(noteEl);
      }
    } else {
      block.appendChild(renderInteractiveTerm(goalGlued, inter?.goalGlued));
    }
    sec.appendChild(block);
    body.appendChild(sec);
  }

  if (g.probe) {
    const feedback = probeFeedback(g.probe);
    const pending = feedback.kind === "pending";
    const sec = document.createElement(pending ? "details" : "div");
    const lbl = document.createElement(pending ? "summary" : "div");
    lbl.className = pending ? "section-label pending" : "section-label";
    lbl.textContent = feedback.label;
    sec.appendChild(lbl);

    const block = document.createElement("div");
    block.className = `code-block probe-${feedback.kind}`;
    block.textContent = feedback.text;
    sec.appendChild(block);
    body.appendChild(sec);
  }

  // Cubical Boundary Visualizer
  let cubicalBox: HTMLDivElement | null = null;
  cubicalBox = renderCubicalVisualizer(
    cubicalState,
    goalItem,
    uri,
    (idx) => {
      cubicalState.highlightedFaceIdx = idx;
      if (cubicalBox) highlightFaceRows(cubicalBox, idx);
    },
    render
  );
  if (cubicalBox) {
    body.appendChild(cubicalBox);
  }

  // Context
  if (g.context && g.context.length > 0) {
    const fixedDimVals = new Map<string, string>();
    if (g.cofibration) {
      for (const part of String(g.cofibration).split("∧")) {
        const m = part.trim().match(/^([^\s=∧∨]+)\s*=\s*([01])$/);
        if (m) fixedDimVals.set(m[1], m[2]);
      }
    }

    const sec = document.createElement("div");
    const lbl = document.createElement("div");
    lbl.className = "section-label";
    lbl.textContent = `Context (${g.context.length})`;
    sec.appendChild(lbl);

    const table = document.createElement("table");
    table.className = "context-table";
    const ctxInter = inter?.context || [];
    g.context.forEach((entry, idx) => {
      const fixedVal = entry.kind === "dim" ? fixedDimVals.get(entry.name) : undefined;
      const tr = document.createElement("tr");
      const tdName = document.createElement("td");
      tdName.className = `ctx-name kind-${entry.kind}` + (entry.in_scope ? "" : " out-of-scope");
      tdName.textContent = entry.name;
      tr.appendChild(tdName);

      const tdColon = document.createElement("td");
      tdColon.className = "ctx-colon";
      tdColon.textContent = ":";
      tr.appendChild(tdColon);

      const tdType = document.createElement("td");
      tdType.className = "ctx-type";
      if (entry.type?.glued) {
        tdType.appendChild(renderInteractiveTerm(entry.type.glued, ctxInter[idx]?.type));
      }
      if (entry.value?.glued) {
        const valSpan = document.createElement("span");
        valSpan.style.color = "var(--muted)";
        valSpan.textContent = `  ≔ ${entry.value.glued}`;
        tdType.appendChild(valSpan);
      } else if (fixedVal !== undefined) {
        const badge = document.createElement("span");
        badge.className = "badge cof";
        badge.style.marginLeft = "8px";
        badge.textContent = `${entry.name} = ${fixedVal}`;
        tdType.appendChild(badge);
      }
      tr.appendChild(tdType);

      const tdAct = document.createElement("td");
      tdAct.className = "ctx-actions";
      if (splittable.has(entry.name)) {
        const splitBtn = document.createElement("button");
        splitBtn.className = "ctx-split-btn";
        splitBtn.textContent = "split";
        splitBtn.title = `Case split on ${entry.name} (C-c C-c)`;
        splitBtn.addEventListener("click", () => {
          postMessage({
            type: "action",
            action: "split",
            variable: entry.name,
            ...posPayload,
          });
        });
        tdAct.appendChild(splitBtn);
      }
      tr.appendChild(tdAct);
      table.appendChild(tr);
    });
    sec.appendChild(table);
    body.appendChild(sec);
  }

  if (g.unfolding && g.unfolding.length > 0) {
    const sec = document.createElement("div");
    const lbl = document.createElement("div");
    lbl.className = "section-label";
    lbl.textContent = "Unfolding";
    sec.appendChild(lbl);
    const pills = document.createElement("div");
    pills.className = "pill-list";
    for (const name of g.unfolding) {
      const p = document.createElement("span");
      p.className = "pill";
      p.textContent = name;
      pills.appendChild(p);
    }
    sec.appendChild(pills);
    body.appendChild(sec);
  }

  if (g.opened && g.opened.length > 0) {
    const det = document.createElement("details");
    const sum = document.createElement("summary");
    const extra = g.opened_left_out ? ` (+${g.opened_left_out} more)` : "";
    sum.textContent = `Opened in scope (${g.opened.length}${extra})`;
    det.appendChild(sum);
    const tbl = document.createElement("table");
    tbl.className = "context-table";
    tbl.style.marginTop = "6px";
    for (const e of g.opened) {
      const tr = document.createElement("tr");
      const td1 = document.createElement("td");
      td1.className = "ctx-name";
      td1.textContent = e.name;
      const td2 = document.createElement("td");
      td2.className = "ctx-colon";
      td2.textContent = ":";
      const td3 = document.createElement("td");
      td3.className = "ctx-type";
      td3.textContent = e.type?.glued ?? "";
      tr.append(td1, td2, td3);
      tbl.appendChild(tr);
    }
    det.appendChild(tbl);
    body.appendChild(det);
  }

  if (g.waiting && g.waiting.length > 0) {
    const det = document.createElement("details");
    const sum = document.createElement("summary");
    sum.textContent = `Waiting on this hole (${g.waiting.length})`;
    det.appendChild(sum);
    const block = document.createElement("div");
    block.className = "code-block";
    block.style.marginTop = "6px";
    block.textContent = g.waiting.map((w) => w.text).join("\n");
    det.appendChild(block);
    body.appendChild(det);
  }

  card.appendChild(body);
  return card;
}

function renderCursorCard(info: CursorInfo): HTMLDivElement {
  const card = document.createElement("div");
  card.className = "card";
  const hdr = document.createElement("div");
  hdr.className = "card-header";
  hdr.innerHTML = `<div class="card-title">At Cursor <span class="badge">${esc(fmtPos(info.range))}</span></div>`;
  card.appendChild(hdr);

  const body = document.createElement("div");
  body.className = "card-body";

  const sec1 = document.createElement("div");
  sec1.innerHTML = `<div class="section-label">Type / Signature</div>`;
  const b1 = document.createElement("div");
  b1.className = "code-block goal-type";
  b1.appendChild(renderInteractiveTerm(info.declared, info.declaredNames));
  sec1.appendChild(b1);
  body.appendChild(sec1);

  if (info.instantiated) {
    const sec2 = document.createElement("div");
    sec2.innerHTML = `<div class="section-label">Instantiated Here</div>`;
    const b2 = document.createElement("div");
    b2.className = "code-block goal-computed";
    b2.appendChild(renderInteractiveTerm(info.instantiated, info.instantiatedNames));
    sec2.appendChild(b2);
    body.appendChild(sec2);
  }

  if (info.computedType) {
    const sec3 = document.createElement("div");
    sec3.innerHTML = `<div class="section-label">Computed</div>`;
    const b3 = document.createElement("div");
    b3.className = "code-block";
    b3.textContent = info.computedType;
    sec3.appendChild(b3);
    body.appendChild(sec3);
  }

  card.appendChild(body);
  return card;
}

function renderExtraPanel(): HTMLDivElement | null {
  if (!extraPanel) return null;
  const box = document.createElement("div");
  box.className = "result-banner";
  const hdr = document.createElement("div");
  hdr.className = "result-banner-header";
  const title = document.createElement("strong");
  title.textContent = extraPanel.title;
  const close = document.createElement("button");
  close.textContent = "Dismiss";
  close.addEventListener("click", () => {
    extraPanel = null;
    render();
  });
  hdr.append(title, close);
  box.appendChild(hdr);

  const block = document.createElement("div");
  block.className = "code-block";
  block.textContent = extraPanel.body;
  box.appendChild(block);
  return box;
}

function render(): void {
  const root = getRootEl();
  // Replacing the hovered face (e.g. on a slice) won't fire mouseleave.
  hideTooltip();
  cubicalState.highlightedFaceIdx = -1;
  cubicalState.active3DRedraw = null;
  root.innerHTML = "";

  const top = document.createElement("div");
  top.className = "topbar";

  const title = document.createElement("div");
  title.className = "topbar-title";
  title.textContent = "AnTT InfoView";

  const goals = currentState?.goals || [];
  const errors = (currentState?.diagnostics || []).filter((d) => d.severity === 1);

  const goalBadge = document.createElement("span");
  goalBadge.className = goals.length === 0 ? "badge ok" : "badge warn";
  goalBadge.textContent =
    goals.length === 0 ? "0 goals ✓" : `${goals.length} goal${goals.length === 1 ? "" : "s"}`;
  title.appendChild(goalBadge);

  if (errors.length > 0) {
    const errBadge = document.createElement("span");
    errBadge.className = "badge err";
    errBadge.textContent = `${errors.length} err`;
    title.appendChild(errBadge);
  }

  const controls = document.createElement("div");
  controls.className = "topbar-controls";

  const impBtn = document.createElement("button");
  impBtn.textContent = currentState?.showImplicits ? "Implicits: ON" : "Implicits: off";
  if (currentState?.showImplicits) impBtn.className = "active-toggle";
  impBtn.addEventListener("click", () => {
    postMessage({ type: "toggleImplicits" });
  });

  const pinBtn = document.createElement("button");
  pinBtn.textContent = pinned ? "Pinned" : "Pin";
  if (pinned) pinBtn.className = "active-toggle";
  pinBtn.addEventListener("click", () => {
    pinned = !pinned;
    postMessage({ type: "setPinned", pinned });
    render();
  });

  controls.append(impBtn, pinBtn);
  top.append(title, controls);
  root.appendChild(top);

  const container = document.createElement("div");
  container.className = "container";

  if (!currentState) {
    const empty = document.createElement("div");
    empty.className = "empty-state";
    empty.textContent =
      "Open an .antt file and place the cursor on any term or hole (? / {! … !}).";
    container.appendChild(empty);
    root.appendChild(container);
    return;
  }

  const stateUri = currentState.uri;
  const extra = renderExtraPanel();
  if (extra) container.appendChild(extra);

  const activeGoal =
    currentState.activeGoalIndex !== null && currentState.activeGoalIndex !== undefined
      ? goals[currentState.activeGoalIndex]
      : null;

  if (activeGoal) {
    container.appendChild(renderGoalCard(activeGoal, stateUri));
  } else if (currentState.cursorInfo) {
    container.appendChild(renderCursorCard(currentState.cursorInfo));
  }

  if (goals.length > 0) {
    const card = document.createElement("div");
    card.className = "card";
    const hdr = document.createElement("div");
    hdr.className = "card-header";
    hdr.innerHTML = `<div class="card-title">All Goals in File <span class="badge">${goals.length}</span></div>`;
    card.appendChild(hdr);
    const body = document.createElement("div");
    body.className = "card-body";
    body.style.gap = "4px";
    for (const g of goals) {
      const item = document.createElement("div");
      item.className = "goal-list-item";
      if (g.isActive) item.style.borderColor = "var(--accent)";
      const id = document.createElement("span");
      id.className = "goal-list-id";
      id.textContent = g.name ? `?${g.name}` : g.id;
      const ty = document.createElement("span");
      ty.className = "goal-list-type";
      ty.textContent = g.goal.goal?.glued || g.goal.unreachable || "(goal)";
      const loc = document.createElement("span");
      loc.className = "goal-list-loc";
      loc.textContent = fmtPos(g.range);
      item.append(id, ty, loc);
      item.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri: stateUri, range: g.range } });
      });
      body.appendChild(item);
    }
    card.appendChild(body);
    container.appendChild(card);
  }

  const importantDiags = (currentState.diagnostics || []).filter((d) => d.severity <= 2);
  if (importantDiags.length > 0) {
    const card = document.createElement("div");
    card.className = "card";
    const hdr = document.createElement("div");
    hdr.className = "card-header";
    hdr.innerHTML = `<div class="card-title">Messages <span class="badge err">${importantDiags.length}</span></div>`;
    card.appendChild(hdr);
    const body = document.createElement("div");
    body.className = "card-body";
    body.style.gap = "6px";
    for (const d of importantDiags.slice(0, 20)) {
      const el = document.createElement("div");
      el.className = `diag-item sev-${d.severity}`;
      const meta = document.createElement("div");
      meta.className = "diag-meta";
      meta.textContent = `${fmtPos(d.range)} · ${d.code || "AnTT"}`;
      const msg = document.createElement("div");
      msg.className = "diag-msg";
      msg.textContent = d.message;
      el.append(meta, msg);
      el.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri: stateUri, range: d.range } });
      });
      body.appendChild(el);
    }
    card.appendChild(body);
    container.appendChild(card);
  }

  root.appendChild(container);
}

window.addEventListener("message", (ev: MessageEvent<HostToWebviewMessage>) => {
  const msg = ev.data;
  switch (msg.type) {
    case "state":
      if (!pinned || msg.force) {
        currentState = msg.state;
        cubicalState.stateGeneration += 1;
        cubicalState.sliceCache.clear();
        render();
      }
      break;
    case "sliceResult": {
      if (!msg.sliceKey.startsWith(`${cubicalState.stateGeneration}#`)) {
        break;
      }
      const resultsMap = new Map<number, SliceOverride>();
      for (const r of msg.results || []) {
        resultsMap.set(r.idx, {
          term: r.term,
          names: r.names || [],
          evaluated: Boolean(r.evaluated),
        });
      }
      cubicalState.sliceCache.set(msg.sliceKey, { loading: false, results: resultsMap });
      render();
      break;
    }
    case "extra":
      extraPanel = { title: msg.title, body: msg.body };
      render();
      break;
    case "goalNormalized":
      if (msg.goalKey === goalNorm.key) {
        if (msg.text === null || msg.text === undefined) {
          goalNorm = { key: msg.goalKey, mode: "folded", text: null, note: null };
        } else {
          goalNorm = {
            key: msg.goalKey,
            mode: "unfolded",
            text: msg.text,
            note: msg.note || null,
          };
        }
        render();
      }
      break;
    case "cycleGoalNormal": {
      const goals = currentState?.goals || [];
      const activeGoal =
        currentState &&
        currentState.activeGoalIndex !== null &&
        currentState.activeGoalIndex !== undefined
          ? goals[currentState.activeGoalIndex]
          : null;
      const g = activeGoal?.goal;
      if (!activeGoal || !g?.goal?.glued || !currentState) return;
      const gKey = `${currentState.uri}#${activeGoal.id}#${g.goal.glued}`;
      const computedText =
        g.computed || (g.goal.normal && g.goal.normal !== g.goal.glued ? g.goal.normal : null);
      if (goalNorm.key !== gKey || goalNorm.mode === "folded") {
        if (computedText) {
          goalNorm = { key: gKey, mode: "normal", text: computedText, note: null };
          render();
        } else {
          goalNorm = { key: gKey, mode: "loading", text: null, note: null };
          render();
          postMessage({
            type: "normalizeGoal",
            uri: currentState.uri,
            position: activeGoal.range.start,
            goalKey: gKey,
            expression: g.goal.glued,
            abstractDefinitions: true,
          });
        }
      } else if (goalNorm.mode === "normal") {
        goalNorm = { key: gKey, mode: "loading", text: null, note: null };
        render();
        postMessage({
          type: "normalizeGoal",
          uri: currentState.uri,
          position: activeGoal.range.start,
          goalKey: gKey,
          expression: g.goal.glued,
          abstractDefinitions: true,
        });
      } else {
        goalNorm = { key: gKey, mode: "folded", text: null, note: null };
        render();
      }
      break;
    }
  }
});

render();
postMessage({ type: "ready" });
