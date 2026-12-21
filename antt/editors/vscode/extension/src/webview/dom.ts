import type { LspRange, ShownName } from "../types";
import type { WebviewToHostMessage } from "../protocol";
import { axisColor, type ParsedFace } from "./cubical";

declare function acquireVsCodeApi(): {
  postMessage(message: WebviewToHostMessage): void;
};

const vscode = acquireVsCodeApi();

export function postMessage(message: WebviewToHostMessage): void {
  vscode.postMessage(message);
}

export function getRootEl(): HTMLElement {
  return document.getElementById("root")!;
}

function getTooltipEl(): HTMLElement {
  return document.getElementById("tooltip")!;
}

export function esc(s: unknown): string {
  return String(s ?? "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

export function fmtPos(range: LspRange | null | undefined): string {
  if (!range || !range.start) return "";
  return `L${range.start.line + 1}:${range.start.character + 1}`;
}

export function svgEl<K extends keyof SVGElementTagNameMap>(
  tag: K,
  attrs: Record<string, string | number> = {},
  text: string | null = null
): SVGElementTagNameMap[K] {
  const el = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [k, v] of Object.entries(attrs)) {
    el.setAttribute(k, String(v));
  }
  if (text !== null) el.textContent = text;
  return el;
}

export function moveTooltip(ev: MouseEvent): void {
  const tooltip = getTooltipEl();
  const pad = 14;
  const x = Math.min(ev.clientX + pad, window.innerWidth - tooltip.offsetWidth - 10);
  const y = Math.min(ev.clientY + pad, window.innerHeight - tooltip.offsetHeight - 10);
  tooltip.style.left = `${Math.max(8, x)}px`;
  tooltip.style.top = `${Math.max(8, y)}px`;
}

export function hideTooltip(): void {
  getTooltipEl().style.display = "none";
}

export function showTooltip(ev: MouseEvent, sym: ShownName): void {
  if (!sym.signature && !sym.builtin && !sym.location) return;
  const tooltip = getTooltipEl();
  tooltip.innerHTML = "";
  const kindEl = document.createElement("div");
  kindEl.className = "tt-kind";
  kindEl.textContent = sym.builtin ? `${sym.kind} · ${sym.builtin}` : sym.kind;
  tooltip.appendChild(kindEl);

  if (sym.signature) {
    const sigEl = document.createElement("div");
    sigEl.textContent = sym.signature;
    tooltip.appendChild(sigEl);
  }
  if (sym.location) {
    const hint = document.createElement("div");
    hint.className = "tt-hint";
    hint.textContent = "Click to jump to definition";
    tooltip.appendChild(hint);
  }
  tooltip.style.display = "block";
  moveTooltip(ev);
}

export function showFaceTooltip(ev: MouseEvent, face: ParsedFace, hintText = ""): void {
  const tooltip = getTooltipEl();
  tooltip.innerHTML = "";
  const kindEl = document.createElement("div");
  kindEl.className = "tt-kind";
  kindEl.textContent = `Boundary face · ${face.face}`;
  tooltip.appendChild(kindEl);

  const bodyEl = document.createElement("div");
  if (face.unfilledHole) {
    const lineNum = face.unfilledHole.range?.start
      ? ` (L${face.unfilledHole.range.start.line + 1})`
      : "";
    bodyEl.textContent = `${face.face} ↦ ${face.unfilledHole.label}${lineNum} (unfilled)`;
  } else {
    bodyEl.textContent = `${face.face} ↦ ${face.term}`;
  }
  tooltip.appendChild(bodyEl);
  if (hintText) {
    const hintEl = document.createElement("div");
    hintEl.className = "tt-hint";
    hintEl.textContent = hintText;
    tooltip.appendChild(hintEl);
  }
  tooltip.style.display = "block";
  moveTooltip(ev);
}

/**
 * Render a printed AnTT term with clickable/hoverable `ShownName` spans.
 * `names` uses UTF-16 code-unit offsets matching JS string indexing.
 */
export function renderInteractiveTerm(
  text: string | null | undefined,
  names?: ShownName[] | null
): DocumentFragment {
  const frag = document.createDocumentFragment();
  if (!text) return frag;
  if (!names || names.length === 0) {
    frag.appendChild(document.createTextNode(text));
    return frag;
  }
  const sorted = [...names].sort((a, b) => a.start - b.start);
  let pos = 0;
  for (const n of sorted) {
    if (n.start < pos || n.end > text.length || n.start >= n.end) continue;
    if (n.start > pos) {
      frag.appendChild(document.createTextNode(text.slice(pos, n.start)));
    }
    const span = document.createElement("span");
    span.className = `sym kind-${n.kind || "variable"}`;
    span.textContent = text.slice(n.start, n.end);
    span.addEventListener("mouseenter", (ev) => showTooltip(ev, n));
    span.addEventListener("mousemove", (ev) => moveTooltip(ev));
    span.addEventListener("mouseleave", hideTooltip);
    if (n.location) {
      const loc = n.location;
      span.addEventListener("click", (ev) => {
        ev.stopPropagation();
        postMessage({ type: "jumpTo", location: loc });
      });
    }
    frag.appendChild(span);
    pos = n.end;
  }
  if (pos < text.length) {
    frag.appendChild(document.createTextNode(text.slice(pos)));
  }
  return frag;
}

export function makeAxisLegend(
  activeDims: string[],
  allDims: string[],
  extraHint?: string
): HTMLDivElement {
  const row = document.createElement("div");
  row.className = "cubical-axis-legend";
  for (const d of activeDims) {
    const chip = document.createElement("span");
    chip.className = "cubical-axis-chip";
    const col = axisColor(d, allDims);
    chip.style.color = col;
    const dot = document.createElement("span");
    dot.className = "cubical-axis-dot";
    dot.style.background = col;
    chip.append(dot, document.createTextNode(d));
    row.appendChild(chip);
  }
  if (extraHint) {
    const sep = document.createElement("span");
    sep.textContent = `· ${extraHint}`;
    row.appendChild(sep);
  }
  return row;
}

export function highlightFaceRows(container: HTMLElement, idx: number): void {
  container.querySelectorAll<HTMLElement>(".cubical-edge-card").forEach((el) => {
    if (el.dataset.faceIdx === undefined) return;
    el.classList.toggle("highlighted", Number(el.dataset.faceIdx) === idx);
  });
  container.querySelectorAll<SVGElement>("[data-svg-face]").forEach((el) => {
    const active = idx >= 0 && Number(el.getAttribute("data-svg-face")) === idx;
    if (el.tagName === "polygon") {
      el.setAttribute("fill-opacity", active ? "0.46" : el.getAttribute("data-base-fill") || "0.2");
      el.setAttribute("stroke-width", active ? "2.8" : el.getAttribute("data-base-sw") || "1.6");
      el.setAttribute(
        "stroke-dasharray",
        active ? "none" : el.getAttribute("data-base-dash") || "none"
      );
    } else if (el.tagName === "circle") {
      el.setAttribute("r", active ? "5.6" : el.getAttribute("data-base-r") || "4.2");
      el.setAttribute("stroke-width", active ? "2.6" : el.getAttribute("data-base-sw") || "2");
    } else {
      el.setAttribute("stroke-width", active ? "4.2" : el.getAttribute("data-base-sw") || "2.8");
      el.setAttribute("opacity", active ? "1" : el.getAttribute("data-base-opacity") || "0.95");
    }
  });
}

export function makeEdgeCard(
  axisLabel: string,
  face: ParsedFace | undefined,
  color: string,
  uri: string,
  interactiveBoundary: ShownName[][],
  shownInline: Set<number>,
  onFaceSelect: (idx: number) => void,
  extraClass = ""
): HTMLDivElement | null {
  if (!face) return null;
  const card = document.createElement("div");
  const unfilled = face.unfilledHole || null;
  card.className = `cubical-edge-card ${unfilled ? "unfilled" : ""} ${extraClass}`.trim();
  if (color) {
    card.style.setProperty("--axis-color", color);
  }
  const tag = document.createElement("div");
  tag.className = "cubical-edge-tag";
  tag.textContent = axisLabel;
  card.appendChild(tag);

  const val = document.createElement("div");
  shownInline.add(face.idx);
  card.dataset.faceIdx = String(face.idx);
  card.addEventListener("mouseenter", () => onFaceSelect(face.idx));
  card.addEventListener("mouseleave", () => onFaceSelect(-1));

  if (unfilled) {
    const lineNum = unfilled.range?.start ? `L${unfilled.range.start.line + 1}` : "";
    val.className = "cubical-unfilled-link";
    val.textContent = lineNum ? `${unfilled.label} (${lineNum})` : unfilled.label;
    card.title = `Jump to unfilled hole ${unfilled.label}${lineNum ? ` at ${lineNum}` : ""}`;
    if (unfilled.range) {
      const range = unfilled.range;
      card.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri, range } });
      });
    }
  } else {
    val.appendChild(renderInteractiveTerm(face.term, interactiveBoundary[face.idx] || []));
  }
  card.appendChild(val);
  return card;
}
