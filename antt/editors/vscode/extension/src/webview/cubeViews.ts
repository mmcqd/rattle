import type { GoalItem, ShownName } from "../types";
import {
  analyzeCubicalGoal,
  axisColor,
  computeColorDims,
  computeFace2DOrientation,
  computeSlicedFaces,
  project3D,
  rotateNormal3D,
  type CubeRotation,
  type ParsedFace,
  type SliceOverride,
} from "./cubical";
import {
  hideTooltip,
  highlightFaceRows,
  makeAxisLegend,
  makeEdgeCard,
  moveTooltip,
  postMessage,
  showFaceTooltip,
  svgEl,
} from "./dom";
import { buildHcomNet1D, buildHcomNet2D, buildHcomStrip3D } from "./hcomNet";

export interface CubicalViewState {
  cubeRot: CubeRotation;
  cubeDrag: { active: boolean; lastX: number; lastY: number; moved: boolean };
  active3DRedraw: (() => void) | null;
  highlightedFaceIdx: number;
  pinnedDims: Record<string, 0 | 1>;
  lastGoalKey: string;
  stateGeneration: number;
  sliceCache: Map<string, { loading: boolean; results: Map<number, SliceOverride> }>;
  hcomViewPref: { key: string; mode: "net" | "face" | null };
}

export function createCubicalViewState(): CubicalViewState {
  return {
    cubeRot: { yaw: -0.58, pitch: 0.42 },
    cubeDrag: { active: false, lastX: 0, lastY: 0, moved: false },
    active3DRedraw: null,
    highlightedFaceIdx: -1,
    pinnedDims: {},
    lastGoalKey: "",
    stateGeneration: 0,
    sliceCache: new Map(),
    hcomViewPref: { key: "", mode: null },
  };
}

function build1DView(
  d0: string,
  dims: string[],
  faces: ParsedFace[],
  uri: string,
  interactiveBoundary: ShownName[][],
  shownInline: Set<number>,
  onFaceSelect: (idx: number) => void
): HTMLDivElement {
  const grid = document.createElement("div");
  grid.className = "cubical-1d";
  const c0 = axisColor(d0, dims);
  const f0 = faces.find((f) => f.dim === d0 && f.val === 0);
  const f1 = faces.find((f) => f.dim === d0 && f.val === 1);

  const leftCard = makeEdgeCard(`${d0} = 0`, f0, c0, uri, interactiveBoundary, shownInline, onFaceSelect, "cubical-1d-left");
  const rightCard = makeEdgeCard(`${d0} = 1`, f1, c0, uri, interactiveBoundary, shownInline, onFaceSelect, "cubical-1d-right");

  const center = document.createElement("div");
  center.className = "cubical-1d-center";
  const svg = svgEl("svg", { class: "cubical-svg", viewBox: "0 0 128 42", width: 128, height: 42 });

  svg.appendChild(
    svgEl("line", {
      x1: 14, y1: 16, x2: 114, y2: 16,
      stroke: c0, "stroke-width": 2.8, opacity: "0.9",
    })
  );

  const makeDot = (cx: number, face: ParsedFace | undefined) => {
    const filled = Boolean(face && !face.unfilledHole);
    const c = svgEl("circle", {
      cx, cy: 16, r: 4.2,
      fill: filled ? c0 : "var(--bg)",
      stroke: face ? c0 : "var(--border)",
      "stroke-width": 2,
      "data-svg-face": face ? face.idx : -1,
      "data-base-r": "4.2",
      "data-base-sw": "2",
      style: face ? "cursor:pointer" : "default",
    });
    if (face) {
      c.addEventListener("mouseenter", () => onFaceSelect(face.idx));
      c.addEventListener("mouseleave", () => onFaceSelect(-1));
      if (face.unfilledHole?.range) {
        const range = face.unfilledHole.range;
        c.addEventListener("click", () => {
          postMessage({ type: "jumpTo", location: { uri, range } });
        });
      }
    }
    return c;
  };
  svg.appendChild(makeDot(14, f0));
  svg.appendChild(makeDot(114, f1));

  svg.appendChild(
    svgEl(
      "text",
      {
        x: 64, y: 34, "text-anchor": "middle",
        fill: c0, "font-size": 10.5, "font-family": "var(--mono)", "font-weight": "600",
      },
      `${d0} →`
    )
  );

  center.appendChild(svg);
  if (leftCard) grid.appendChild(leftCard);
  grid.appendChild(center);
  if (rightCard) grid.appendChild(rightCard);
  return grid;
}

function build2DView(
  d0: string,
  d1: string,
  dims: string[],
  faces: ParsedFace[],
  uri: string,
  interactiveBoundary: ShownName[][],
  shownInline: Set<number>,
  onFaceSelect: (idx: number) => void,
  dir0: 1 | -1 = 1,
  dir1: 1 | -1 = 1
): HTMLDivElement {
  const grid = document.createElement("div");
  grid.className = "cubical-2d";
  const c0 = axisColor(d0, dims);
  const c1 = axisColor(d1, dims);

  const leftVal: 0 | 1 = dir0 >= 0 ? 0 : 1;
  const rightVal: 0 | 1 = dir0 >= 0 ? 1 : 0;
  const bottomVal: 0 | 1 = dir1 >= 0 ? 0 : 1;
  const topVal: 0 | 1 = dir1 >= 0 ? 1 : 0;

  const findFace = (dim: string, val: 0 | 1) => faces.find((f) => f.dim === dim && f.val === val);
  const left = findFace(d0, leftVal);
  const right = findFace(d0, rightVal);
  const bottom = findFace(d1, bottomVal);
  const top = findFace(d1, topVal);
  const diag = faces.find(
    (f) => f.diag && ((f.diag[0] === d0 && f.diag[1] === d1) || (f.diag[0] === d1 && f.diag[1] === d0))
  );

  const topCard = makeEdgeCard(`${d1} = ${topVal}`, top, c1, uri, interactiveBoundary, shownInline, onFaceSelect, "cubical-2d-top");
  const leftCard = makeEdgeCard(`${d0} = ${leftVal}`, left, c0, uri, interactiveBoundary, shownInline, onFaceSelect, "cubical-2d-left");
  const rightCard = makeEdgeCard(`${d0} = ${rightVal}`, right, c0, uri, interactiveBoundary, shownInline, onFaceSelect, "cubical-2d-right");
  const bottomCard = makeEdgeCard(`${d1} = ${bottomVal}`, bottom, c1, uri, interactiveBoundary, shownInline, onFaceSelect, "cubical-2d-bottom");

  const center = document.createElement("div");
  center.className = "cubical-2d-center";
  const svg = svgEl("svg", { class: "cubical-svg", viewBox: "0 0 144 124", width: 144, height: 124 });
  const x0 = 24;
  const x1 = 128;
  const y0 = 102;
  const y1 = 14;

  svg.appendChild(
    svgEl("rect", {
      x: x0, y: y1, width: x1 - x0, height: y0 - y1,
      fill: "color-mix(in srgb, var(--fg) 5%, transparent)",
      rx: 2,
    })
  );

  const drawEdge = (
    ax: number,
    ay: number,
    bx: number,
    by: number,
    face: ParsedFace | undefined,
    color: string
  ) => {
    const filled = Boolean(face && !face.unfilledHole);
    const isUnfilled = Boolean(face?.unfilledHole);
    const line = svgEl("line", {
      x1: ax, y1: ay, x2: bx, y2: by,
      stroke: face ? color : "var(--border)",
      "stroke-width": filled ? 2.8 : isUnfilled ? 2 : 1.4,
      "stroke-dasharray": filled ? "none" : "4 4",
      opacity: filled ? "0.95" : isUnfilled ? "0.65" : "0.9",
      "data-svg-face": face ? face.idx : -1,
      "data-base-sw": filled ? "2.8" : isUnfilled ? "2" : "1.4",
      "data-base-opacity": filled ? "0.95" : isUnfilled ? "0.65" : "0.9",
      style: face ? "cursor:pointer" : "default",
    });
    if (face) {
      line.addEventListener("mouseenter", () => onFaceSelect(face.idx));
      line.addEventListener("mouseleave", () => onFaceSelect(-1));
      if (face.unfilledHole?.range) {
        const range = face.unfilledHole.range;
        line.addEventListener("click", () => {
          postMessage({ type: "jumpTo", location: { uri, range } });
        });
      }
    }
    svg.appendChild(line);
  };

  drawEdge(x0, y0, x0, y1, left, c0);
  drawEdge(x1, y0, x1, y1, right, c0);
  drawEdge(x0, y0, x1, y0, bottom, c1);
  drawEdge(x0, y1, x1, y1, top, c1);

  if (diag) {
    const sameSign = (dir0 >= 0) === (dir1 >= 0);
    const line = svgEl("line", {
      x1: x0, y1: sameSign ? y0 : y1, x2: x1, y2: sameSign ? y1 : y0,
      stroke: "var(--hole-color)", "stroke-width": 2.4, "stroke-dasharray": "5 3",
      "data-svg-face": diag.idx,
      "data-base-sw": "2.4",
      "data-base-opacity": "0.95",
      style: "cursor:pointer",
    });
    line.addEventListener("mouseenter", (ev) => {
      onFaceSelect(diag.idx);
      showFaceTooltip(ev, diag);
    });
    line.addEventListener("mousemove", moveTooltip);
    line.addEventListener("mouseleave", () => {
      onFaceSelect(-1);
      hideTooltip();
    });
    if (diag.unfilledHole?.range) {
      const range = diag.unfilledHole.range;
      line.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri, range } });
      });
    }
    svg.appendChild(line);
  }

  for (const [cx, cy] of [[x0, y0], [x1, y0], [x0, y1], [x1, y1]]) {
    svg.appendChild(svgEl("circle", { cx, cy, r: 3.2, fill: "var(--fg)", opacity: "0.75" }));
  }
  svg.appendChild(
    svgEl(
      "text",
      {
        x: (x0 + x1) / 2, y: y0 + 16, "text-anchor": "middle",
        fill: c0, "font-size": 10.5, "font-family": "var(--mono)", "font-weight": "600",
      },
      dir0 >= 0 ? `${d0} →` : `← ${d0}`
    )
  );
  svg.appendChild(
    svgEl(
      "text",
      {
        x: x0 - 11, y: (y0 + y1) / 2 + 4, "text-anchor": "middle",
        fill: c1, "font-size": 10.5, "font-family": "var(--mono)", "font-weight": "600",
      },
      dir1 >= 0 ? `↑${d1}` : `↓${d1}`
    )
  );

  center.appendChild(svg);
  if (topCard) grid.appendChild(topCard);
  if (leftCard) grid.appendChild(leftCard);
  grid.appendChild(center);
  if (rightCard) grid.appendChild(rightCard);
  if (bottomCard) grid.appendChild(bottomCard);
  return grid;
}

function build3DSvg(
  viewState: CubicalViewState,
  d0: string,
  d1: string,
  d2: string,
  dims: string[],
  faces: ParsedFace[],
  uri: string,
  onFaceSelect: (idx: number) => void,
  onSliceFace: (dim: string, val: 0 | 1) => void
): HTMLDivElement {
  const stage = document.createElement("div");
  stage.className = "cubical-3d-stage";

  const c0 = axisColor(d0, dims);
  const c1 = axisColor(d1, dims);
  const c2 = axisColor(d2, dims);

  const corners: Array<[number, number, number]> = [
    [-1, -1, -1], [1, -1, -1], [1, 1, -1], [-1, 1, -1],
    [-1, -1, 1], [1, -1, 1], [1, 1, 1], [-1, 1, 1],
  ];
  const findFace = (dim: string, val: 0 | 1) => faces.find((f) => f.dim === dim && f.val === val);

  interface FaceSpec {
    verts: [number, number, number, number];
    normal: [number, number, number];
    dim: string;
    val: 0 | 1;
    face: ParsedFace | undefined;
    label: string;
    color: string;
  }

  const faceSpecs: FaceSpec[] = [
    { verts: [0, 3, 7, 4], normal: [-1, 0, 0], dim: d0, val: 0, face: findFace(d0, 0), label: `${d0}=0`, color: c0 },
    { verts: [1, 2, 6, 5], normal: [1, 0, 0], dim: d0, val: 1, face: findFace(d0, 1), label: `${d0}=1`, color: c0 },
    { verts: [0, 1, 5, 4], normal: [0, -1, 0], dim: d1, val: 0, face: findFace(d1, 0), label: `${d1}=0`, color: c1 },
    { verts: [3, 2, 6, 7], normal: [0, 1, 0], dim: d1, val: 1, face: findFace(d1, 1), label: `${d1}=1`, color: c1 },
    { verts: [0, 1, 2, 3], normal: [0, 0, -1], dim: d2, val: 0, face: findFace(d2, 0), label: `${d2}=0`, color: c2 },
    { verts: [4, 5, 6, 7], normal: [0, 0, 1], dim: d2, val: 1, face: findFace(d2, 1), label: `${d2}=1`, color: c2 },
  ];

  // Diagonal planes slicing through the 3D cube (e.g. `m = k` in a 3D filler)
  const diagPlanes: Array<{ face: ParsedFace; verts: [number, number, number, number] }> = [];
  for (const f of faces) {
    if (!f.diag) continue;
    const pair = new Set(f.diag);
    if (pair.has(d0) && pair.has(d1)) {
      diagPlanes.push({ face: f, verts: [0, 2, 6, 4] });
    } else if (pair.has(d0) && pair.has(d2)) {
      diagPlanes.push({ face: f, verts: [0, 5, 6, 3] });
    } else if (pair.has(d1) && pair.has(d2)) {
      diagPlanes.push({ face: f, verts: [0, 1, 6, 7] });
    }
  }

  const drawSvg = () => {
    const svg = svgEl("svg", {
      class: "cubical-svg rotatable",
      viewBox: "0 0 288 184",
      width: 268,
      height: 172,
    });

    const P = corners.map(([x, y, z]) => project3D(viewState.cubeRot, x, y, z, 52, 144, 92));
    const sortedFaces = [...faceSpecs].sort((a, b) => {
      const da = a.verts.reduce((s, v) => s + P[v].depth, 0) / 4;
      const db = b.verts.reduce((s, v) => s + P[v].depth, 0) / 4;
      return da - db;
    });

    const drawFace = (cf: FaceSpec, front: boolean) => {
      const pts = cf.verts.map((v) => `${P[v].sx.toFixed(1)},${P[v].sy.toFixed(1)}`).join(" ");
      const cx = cf.verts.reduce((s, v) => s + P[v].sx, 0) / 4;
      const cy = cf.verts.reduce((s, v) => s + P[v].sy, 0) / 4;
      const isUnfilled = Boolean(cf.face?.unfilledHole);
      const isFilled = Boolean(cf.face && !isUnfilled);

      const baseFill = front
        ? isFilled
          ? "0.18"
          : isUnfilled
            ? "0.08"
            : "0.01"
        : cf.face
          ? "0.03"
          : "0";
      const baseSw = front ? (isFilled ? "1.9" : isUnfilled ? "1.7" : "0.8") : "0.9";
      const baseDash = front ? (isFilled ? "none" : "4 3") : "3 3";

      const poly = svgEl("polygon", {
        points: pts,
        fill: cf.face ? cf.color : "transparent",
        "fill-opacity": baseFill,
        stroke: cf.face ? cf.color : "var(--border)",
        "stroke-width": baseSw,
        "stroke-dasharray": baseDash,
        "stroke-linejoin": "round",
        "data-svg-face": cf.face ? cf.face.idx : -1,
        "data-base-fill": baseFill,
        "data-base-sw": baseSw,
        "data-base-dash": baseDash,
        style: front ? "cursor:pointer" : "pointer-events:none",
      });

      if (front) {
        if (cf.face) {
          const face = cf.face;
          const hint = isUnfilled
            ? `Click to jump to ${face.unfilledHole!.label}`
            : `Click to slice ${cf.dim} = ${cf.val}`;
          poly.addEventListener("mouseenter", (ev) => {
            onFaceSelect(face.idx);
            showFaceTooltip(ev, face, hint);
          });
          poly.addEventListener("mousemove", moveTooltip);
          poly.addEventListener("mouseleave", () => {
            onFaceSelect(-1);
            hideTooltip();
          });
        }
        poly.addEventListener("click", () => {
          if (viewState.cubeDrag.moved) return;
          if (isUnfilled && cf.face?.unfilledHole?.range) {
            postMessage({
              type: "jumpTo",
              location: { uri, range: cf.face.unfilledHole.range },
            });
          } else {
            onSliceFace(cf.dim, cf.val);
          }
        });
      }
      svg.appendChild(poly);

      if (front && cf.face) {
        svg.appendChild(
          svgEl(
            "text",
            {
              x: cx,
              y: isUnfilled ? cy - 2 : cy + 3.5,
              "text-anchor": "middle",
              fill: cf.color,
              "font-size": 10,
              "font-weight": "700",
              opacity: "0.95",
              "font-family": "var(--mono)",
              "pointer-events": "none",
              "paint-order": "stroke",
              stroke: "var(--bg)",
              "stroke-width": 2.6,
            },
            cf.label
          )
        );
        if (isUnfilled && cf.face.unfilledHole) {
          svg.appendChild(
            svgEl(
              "text",
              {
                x: cx,
                y: cy + 10.5,
                "text-anchor": "middle",
                fill: "var(--hole-color)",
                "font-size": 9,
                "font-weight": "600",
                "font-family": "var(--mono)",
                "pointer-events": "none",
                "paint-order": "stroke",
                stroke: "var(--bg)",
                "stroke-width": 2.4,
              },
              cf.face.unfilledHole.label
            )
          );
        }
      }
    };

    // 1. Back faces
    for (const cf of sortedFaces) {
      if (rotateNormal3D(viewState.cubeRot, ...cf.normal) <= 0) drawFace(cf, false);
    }

    // 2. Diagonal planes inside the cube
    for (const dp of diagPlanes) {
      const pts = dp.verts.map((v) => `${P[v].sx.toFixed(1)},${P[v].sy.toFixed(1)}`).join(" ");
      const cx = dp.verts.reduce((s, v) => s + P[v].sx, 0) / 4;
      const cy = dp.verts.reduce((s, v) => s + P[v].sy, 0) / 4;
      const poly = svgEl("polygon", {
        points: pts,
        fill: "var(--hole-color)",
        "fill-opacity": "0.14",
        stroke: "var(--hole-color)",
        "stroke-width": "1.8",
        "stroke-dasharray": "4 3",
        "stroke-linejoin": "round",
        "data-svg-face": dp.face.idx,
        "data-base-fill": "0.14",
        "data-base-sw": "1.8",
        "data-base-dash": "4 3",
        style: "cursor:pointer",
      });
      poly.addEventListener("mouseenter", (ev) => {
        onFaceSelect(dp.face.idx);
        showFaceTooltip(ev, dp.face);
      });
      poly.addEventListener("mousemove", moveTooltip);
      poly.addEventListener("mouseleave", () => {
        onFaceSelect(-1);
        hideTooltip();
      });
      if (dp.face.unfilledHole?.range) {
        const range = dp.face.unfilledHole.range;
        poly.addEventListener("click", () => {
          if (viewState.cubeDrag.moved) return;
          postMessage({ type: "jumpTo", location: { uri, range } });
        });
      }
      svg.appendChild(poly);
      svg.appendChild(
        svgEl(
          "text",
          {
            x: cx, y: cy + 3, "text-anchor": "middle",
            fill: "var(--hole-color)", "font-size": 9, "font-weight": "700",
            "font-family": "var(--mono)", "pointer-events": "none",
            "paint-order": "stroke", stroke: "var(--bg)", "stroke-width": 2.4,
          },
          dp.face.face
        )
      );
    }

    // 3. Front faces
    for (const cf of sortedFaces) {
      if (rotateNormal3D(viewState.cubeRot, ...cf.normal) > 0) drawFace(cf, true);
    }

    // 4. Corner dots
    for (const pt of P) {
      svg.appendChild(
        svgEl("circle", {
          cx: pt.sx.toFixed(1), cy: pt.sy.toFixed(1), r: 2.3,
          fill: "var(--fg)", opacity: "0.6", "pointer-events": "none",
        })
      );
    }

    // 5. Origin `(0, 0, 0)` axis direction arrows
    const o = P[0];
    const axes = [
      { tip: project3D(viewState.cubeRot, -0.18, -1, -1, 52, 144, 92), lbl: d0, col: c0 },
      { tip: project3D(viewState.cubeRot, -1, -0.18, -1, 52, 144, 92), lbl: d1, col: c1 },
      { tip: project3D(viewState.cubeRot, -1, -1, -0.18, 52, 144, 92), lbl: d2, col: c2 },
    ];
    for (const ax of axes) {
      const dx = ax.tip.sx - o.sx;
      const dy = ax.tip.sy - o.sy;
      const len = Math.hypot(dx, dy);
      if (len < 4) continue;
      svg.appendChild(
        svgEl("line", {
          x1: o.sx.toFixed(1), y1: o.sy.toFixed(1),
          x2: ax.tip.sx.toFixed(1), y2: ax.tip.sy.toFixed(1),
          stroke: ax.col, "stroke-width": 2.1, "stroke-linecap": "round", "pointer-events": "none",
        })
      );
      const ux = dx / len;
      const uy = dy / len;
      const px = -uy;
      const py = ux;
      const bx = ax.tip.sx - ux * 5.2;
      const by = ax.tip.sy - uy * 5.2;
      svg.appendChild(
        svgEl("polyline", {
          points: `${(bx + px * 2.8).toFixed(1)},${(by + py * 2.8).toFixed(1)} ${ax.tip.sx.toFixed(1)},${ax.tip.sy.toFixed(1)} ${(bx - px * 2.8).toFixed(1)},${(by - py * 2.8).toFixed(1)}`,
          fill: "none", stroke: ax.col, "stroke-width": 1.6,
          "stroke-linecap": "round", "stroke-linejoin": "round", "pointer-events": "none",
        })
      );
      svg.appendChild(
        svgEl(
          "text",
          {
            x: (ax.tip.sx + ux * 8.5).toFixed(1), y: (ax.tip.sy + uy * 8.5 + 3).toFixed(1),
            "text-anchor": "middle", fill: ax.col, "font-size": 9.5, "font-weight": "700",
            "font-family": "var(--mono)", "pointer-events": "none",
            "paint-order": "stroke", stroke: "var(--bg)", "stroke-width": 2.4,
          },
          ax.lbl
        )
      );
    }

    svg.addEventListener("mousedown", (e) => {
      viewState.cubeDrag.active = true;
      viewState.cubeDrag.moved = false;
      viewState.cubeDrag.lastX = e.clientX;
      viewState.cubeDrag.lastY = e.clientY;
    });

    stage.replaceChildren(svg);
    if (viewState.highlightedFaceIdx >= 0) {
      highlightFaceRows(stage, viewState.highlightedFaceIdx);
    }
  };

  drawSvg();
  viewState.active3DRedraw = drawSvg;
  return stage;
}

/**
 * 4D+ Paired Opposite-Face Table: pairs `d = 0` and `d = 1` side by side per axis
 * with 1-click slicing down to a 3D cube or 2D square.
 */
function buildHigherDimTable(
  activeDims: string[],
  colorDims: string[],
  faces: ParsedFace[],
  uri: string,
  interactiveBoundary: ShownName[][],
  shownInline: Set<number>,
  onFaceSelect: (idx: number) => void,
  onSliceFace: (dim: string, val: 0 | 1) => void
): HTMLDivElement {
  const wrap = document.createElement("div");
  wrap.className = "cubical-nd-wrap";

  const hint = document.createElement("div");
  hint.className = "cubical-hint";
  hint.textContent =
    activeDims.length === 4
      ? "Pin 1 dim above for a 3D cube, or 2 dims for a 2D square."
      : `Pin ${activeDims.length - 3} dim(s) for a 3D cube, or ${activeDims.length - 2} for a 2D square.`;
  wrap.appendChild(hint);

  const grid = document.createElement("div");
  grid.className = "cubical-nd-grid";

  for (const d of activeDims) {
    const col = axisColor(d, colorDims);
    for (const v of [0, 1] as const) {
      const f = faces.find((x) => x.dim === d && x.val === v);
      const makeSliceBtn = () => {
        const btn = document.createElement("button");
        btn.className = "cubical-nd-slice-btn";
        btn.textContent = "slice";
        btn.title = `Slice at ${d} = ${v}`;
        btn.addEventListener("click", (ev) => {
          ev.stopPropagation();
          onSliceFace(d, v);
        });
        return btn;
      };

      if (f) {
        const card = makeEdgeCard(
          `${d} = ${v}`,
          f,
          col,
          uri,
          interactiveBoundary,
          shownInline,
          onFaceSelect
        );
        if (card) {
          const tagEl = card.querySelector(".cubical-edge-tag");
          if (tagEl) {
            const row = document.createElement("div");
            row.className = "cubical-nd-card-hdr";
            tagEl.replaceWith(row);
            row.append(tagEl, makeSliceBtn());
          }
          grid.appendChild(card);
        }
      } else {
        const empty = document.createElement("div");
        empty.className = "cubical-edge-card free";
        empty.style.setProperty("--axis-color", col);
        const row = document.createElement("div");
        row.className = "cubical-nd-card-hdr";
        const tag = document.createElement("div");
        tag.className = "cubical-edge-tag";
        tag.textContent = `${d} = ${v}`;
        row.append(tag, makeSliceBtn());
        const body = document.createElement("div");
        body.className = "cubical-nd-unconstrained";
        body.textContent = "—";
        empty.append(row, body);
        grid.appendChild(empty);
      }
    }
  }

  wrap.appendChild(grid);
  return wrap;
}

export function renderCubicalVisualizer(
  viewState: CubicalViewState,
  goalItem: GoalItem,
  uri: string,
  onFaceSelect: (idx: number) => void,
  onRerender: () => void
): HTMLDivElement | null {
  const goalRaw = goalItem.goal;
  const hcomNet = goalItem.hcomNet || null;
  const { dims, faces } = analyzeCubicalGoal(goalRaw);
  if (faces.length === 0 && !hcomNet) return null;

  const hasUnfoldedNet = Boolean(hcomNet && (hcomNet.dims?.length === 1 || hcomNet.dims?.length === 2));
  const hasHigherHcomStrip = Boolean(hcomNet && hcomNet.dims?.length >= 3);

  let showNet = false;
  if (hasUnfoldedNet && hcomNet) {
    if (viewState.hcomViewPref.key !== hcomNet.key) {
      viewState.hcomViewPref = { key: hcomNet.key, mode: null };
    }
    const effectiveMode = viewState.hcomViewPref.mode || (hcomNet.role === "cap" ? "net" : "face");
    showNet = effectiveMode === "net";
  }

  const goalKey = `${goalItem.id}@${dims.join(",")}`;
  if (goalKey !== viewState.lastGoalKey) {
    viewState.pinnedDims = {};
    viewState.lastGoalKey = goalKey;
  }

  const activeDims = dims.filter((d) => viewState.pinnedDims[d] === undefined);
  const slicePairs = dims
    .filter((d) => viewState.pinnedDims[d] !== undefined)
    .map((d) => `${d}=${viewState.pinnedDims[d]}`);

  const colorDims = computeColorDims(dims, hcomNet);
  const face2DOrient =
    !showNet && hasUnfoldedNet && slicePairs.length === 0
      ? computeFace2DOrientation(hcomNet, activeDims)
      : null;

  const box = document.createElement("div");
  box.className = "cubical-box";

  const hdr = document.createElement("div");
  hdr.className = "cubical-header";

  const titleWrap = document.createElement("div");
  titleWrap.className = "cubical-title-wrap";

  const title = document.createElement("div");
  title.className = "section-label";
  title.style.margin = "0";
  if (showNet && hcomNet) {
    title.textContent = `Hcom Net · ${hcomNet.dims.length}D (${hcomNet.dims.join(", ")})`;
    titleWrap.appendChild(title);
    const dirPill = document.createElement("span");
    dirPill.className = "hcom-dir-pill";
    dirPill.textContent = hcomNet.tubeVar
      ? `${hcomNet.tubeVar}: ${hcomNet.from} → ${hcomNet.to}`
      : `${hcomNet.from} → ${hcomNet.to}`;
    titleWrap.appendChild(dirPill);
  } else {
    const dimNames: Record<number, string> = { 0: "Corner", 1: "1D Path", 2: "2D Square", 3: "3D Cube" };
    const dimLabel = dimNames[activeDims.length] || `${activeDims.length}D Hypercube`;
    const shownDims = face2DOrient ? [face2DOrient.d0, face2DOrient.d1] : activeDims;
    const sliceSuffix = slicePairs.length > 0 ? ` · slice ${slicePairs.join(", ")}` : "";
    title.textContent = `Cubical Boundary · ${dimLabel}${shownDims.length ? ` (${shownDims.join(", ")})` : ""}${sliceSuffix}`;
    titleWrap.appendChild(title);
  }
  hdr.appendChild(titleWrap);

  const hdrBtns = document.createElement("div");
  hdrBtns.className = "cubical-header-actions";
  if (hasUnfoldedNet && hcomNet) {
    const seg = document.createElement("div");
    seg.className = "cubical-seg";

    const netBtn = document.createElement("button");
    netBtn.textContent = "Net";
    netBtn.title = "Unfolded open-box view of the entire hcom";
    if (showNet) netBtn.className = "active-toggle";
    netBtn.addEventListener("click", () => {
      viewState.hcomViewPref = { key: hcomNet.key, mode: "net" };
      onRerender();
    });

    const faceBtn = document.createElement("button");
    faceBtn.textContent = "Face";
    faceBtn.title = "Single-face boundary of the active hole";
    if (!showNet) faceBtn.className = "active-toggle";
    faceBtn.addEventListener("click", () => {
      viewState.hcomViewPref = { key: hcomNet.key, mode: "face" };
      onRerender();
    });

    seg.append(netBtn, faceBtn);
    hdrBtns.appendChild(seg);
  }
  if (!showNet && faces.length > 0) {
    const hcomBtn = document.createElement("button");
    hcomBtn.textContent = "+ hcom";
    hcomBtn.title = "Introduce hcom for this boundary (C-c C-k; uses probe text as cap if present)";
    hcomBtn.addEventListener("click", () => {
      postMessage({
        type: "action",
        action: "introHcom",
        uri,
        position: goalItem.range.start,
      });
    });
    hdrBtns.appendChild(hcomBtn);
  }
  if (!showNet && activeDims.length === 3) {
    const resetBtn = document.createElement("button");
    resetBtn.textContent = "Reset view";
    resetBtn.addEventListener("click", () => {
      viewState.cubeRot = { yaw: -0.58, pitch: 0.42 };
      if (viewState.active3DRedraw) viewState.active3DRedraw();
      else onRerender();
    });
    hdrBtns.appendChild(resetBtn);
  }
  if (hdrBtns.childElementCount > 0) {
    hdr.appendChild(hdrBtns);
  }
  box.appendChild(hdr);

  if (showNet && hcomNet) {
    const wrap = document.createElement("div");
    wrap.className = "cubical-svg-wrap";
    if (hcomNet.dims.length === 1) {
      wrap.appendChild(buildHcomNet1D(hcomNet, uri));
    } else {
      wrap.appendChild(buildHcomNet2D(hcomNet, faces, goalItem.interactive?.boundary || [], uri));
    }
    box.appendChild(wrap);
    return box;
  }

  if (hasHigherHcomStrip && hcomNet) {
    box.appendChild(buildHcomStrip3D(hcomNet, colorDims, uri));
  }

  const onSliceFace = (dim: string, val: 0 | 1) => {
    if (viewState.pinnedDims[dim] === val) {
      delete viewState.pinnedDims[dim];
    } else {
      viewState.pinnedDims[dim] = val;
    }
    onRerender();
  };

  if (dims.length >= 3) {
    const slices = document.createElement("div");
    slices.className = "cubical-slices";

    const allBtn = document.createElement("button");
    allBtn.textContent = `All (${dims.length}D)`;
    if (slicePairs.length === 0) allBtn.className = "active-toggle";
    allBtn.addEventListener("click", () => {
      viewState.pinnedDims = {};
      onRerender();
    });
    slices.appendChild(allBtn);

    for (const d of dims) {
      const col = axisColor(d, colorDims);
      const grp = document.createElement("div");
      grp.className = "cubical-dim-slice";
      grp.style.setProperty("--axis-color", col);

      const lbl = document.createElement("span");
      lbl.className = "cubical-dim-slice-lbl";
      lbl.textContent = d;
      grp.appendChild(lbl);

      for (const v of [0, 1] as const) {
        const b = document.createElement("button");
        b.textContent = String(v);
        b.title = viewState.pinnedDims[d] === v ? `Unpin ${d} = ${v}` : `Slice at ${d} = ${v}`;
        if (viewState.pinnedDims[d] === v) b.className = "active-toggle";
        b.addEventListener("click", () => onSliceFace(d, v));
        grp.appendChild(b);
      }
      slices.appendChild(grp);
    }
    box.appendChild(slices);
  }

  // Request server-side face evaluation when one or more dimensions are pinned
  const rawInteractive = goalItem.interactive?.boundary || [];
  const sliceKey = `${viewState.stateGeneration}#${uri}#${goalItem.id}#${dims.join(",")}#${slicePairs.join(",")}`;
  let sliceEntry: { loading: boolean; results: Map<number, SliceOverride> } | null = null;
  if (slicePairs.length > 0) {
    sliceEntry = viewState.sliceCache.get(sliceKey) || null;
    if (!sliceEntry) {
      const hasFacesToEval = faces.some(
        (f) => !(f.dim && viewState.pinnedDims[f.dim] !== undefined) && f.term && !f.unfilledHole
      );
      sliceEntry = { loading: hasFacesToEval, results: new Map() };
      viewState.sliceCache.set(sliceKey, sliceEntry);
      if (hasFacesToEval) {
        postMessage({
          type: "sliceFaces",
          uri,
          position: goalItem.range.start,
          goalId: goalItem.id,
          sliceKey,
          pins: { ...viewState.pinnedDims },
        });
      }
    }
  }

  const { sliceFaces, activeFaces, slicedInteractive } = computeSlicedFaces(
    faces,
    rawInteractive,
    viewState.pinnedDims,
    sliceEntry?.results || null
  );
  const shownInline = new Set<number>();

  if (sliceFaces.length > 0) {
    const sliceGrid = document.createElement("div");
    sliceGrid.className = "cubical-slice-banner";
    for (const sf of sliceFaces) {
      const sc = makeEdgeCard(
        `slice ${sf.face}`,
        sf,
        sf.dim ? axisColor(sf.dim, colorDims) : "var(--cof-color)",
        uri,
        rawInteractive,
        shownInline,
        onFaceSelect
      );
      if (sc) sliceGrid.appendChild(sc);
    }
    box.appendChild(sliceGrid);
  }

  const wrap = document.createElement("div");
  wrap.className = "cubical-svg-wrap";
  if (activeDims.length === 0) {
    const hint = document.createElement("div");
    hint.className = "cubical-hint";
    hint.textContent = `Corner (${slicePairs.join(", ")}) — unpin a dimension above to expand.`;
    wrap.appendChild(hint);
    box.appendChild(wrap);
  } else if (activeDims.length === 1) {
    wrap.appendChild(
      build1DView(activeDims[0], colorDims, activeFaces, uri, slicedInteractive, shownInline, onFaceSelect)
    );
    box.appendChild(wrap);
  } else if (activeDims.length === 2) {
    const d0 = face2DOrient ? face2DOrient.d0 : activeDims[0];
    const d1 = face2DOrient ? face2DOrient.d1 : activeDims[1];
    const dir0 = face2DOrient ? face2DOrient.dir0 : 1;
    const dir1 = face2DOrient ? face2DOrient.dir1 : 1;
    wrap.appendChild(
      build2DView(d0, d1, colorDims, activeFaces, uri, slicedInteractive, shownInline, onFaceSelect, dir0, dir1)
    );
    box.appendChild(wrap);
  } else if (activeDims.length === 3) {
    wrap.appendChild(
      build3DSvg(
        viewState,
        activeDims[0],
        activeDims[1],
        activeDims[2],
        colorDims,
        activeFaces,
        uri,
        onFaceSelect,
        onSliceFace
      )
    );
    wrap.appendChild(makeAxisLegend(activeDims, colorDims, "Drag to rotate · Click face to slice"));
    box.appendChild(wrap);
  } else {
    box.appendChild(
      buildHigherDimTable(
        activeDims,
        colorDims,
        activeFaces,
        uri,
        slicedInteractive,
        shownInline,
        onFaceSelect,
        onSliceFace
      )
    );
  }

  const orderedRemaining: Array<{ face: ParsedFace; label: string; color: string }> = [];
  const visited = new Set(shownInline);
  for (const d of activeDims) {
    for (const v of [0, 1] as const) {
      const f = activeFaces.find((x) => x.dim === d && x.val === v && !visited.has(x.idx));
      if (f) {
        orderedRemaining.push({ face: f, label: `${d} = ${v}`, color: axisColor(d, colorDims) });
        visited.add(f.idx);
      }
    }
  }
  for (const f of activeFaces) {
    if (!visited.has(f.idx)) {
      const col = f.dim ? axisColor(f.dim, colorDims) : "var(--hole-color)";
      orderedRemaining.push({ face: f, label: f.face, color: col });
      visited.add(f.idx);
    }
  }

  if (orderedRemaining.length > 0) {
    const cardGrid = document.createElement("div");
    cardGrid.className = "cubical-card-grid";
    if (orderedRemaining.length === 1) {
      cardGrid.style.gridTemplateColumns = "1fr";
    }
    for (const item of orderedRemaining) {
      const card = makeEdgeCard(
        item.label,
        item.face,
        item.color,
        uri,
        slicedInteractive,
        shownInline,
        onFaceSelect
      );
      if (card) cardGrid.appendChild(card);
    }
    box.appendChild(cardGrid);
  }

  return box;
}
