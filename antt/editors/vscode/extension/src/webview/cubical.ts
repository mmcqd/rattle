import type { GoalRaw, HcomNet, LspRange, ShownName } from "../types";

export interface ParsedFace {
  idx: number;
  face: string;
  term: string;
  unfilledHole: { label: string; range: LspRange } | null;
  dim: string | null;
  val: 0 | 1 | null;
  diag: [string, string] | null;
  fromDiag?: string;
}

export interface AnalyzedCubicalGoal {
  dims: string[];
  faces: ParsedFace[];
  fixedDims: Set<string>;
}

export interface Face2DOrientation {
  d0: string;
  dir0: 1 | -1;
  d1: string;
  dir1: 1 | -1;
}

export interface SliceOverride {
  term: string;
  names: ShownName[];
  evaluated: boolean;
}

export interface CubeRotation {
  yaw: number;
  pitch: number;
}

export interface ProjectedPoint {
  sx: number;
  sy: number;
  depth: number;
}

/** Consistent per-axis color palette shared across 1D, 2D, 3D, Net, and 4D+ views. */
export const AXIS_PALETTE = [
  "#4ec9b0",
  "#569cd6",
  "#c586c0",
  "#dcdcaa",
  "#ce9178",
  "#9cdcfe",
] as const;

export function axisColor(dim: string, dims: string[]): string {
  const idx = dims.indexOf(dim);
  return AXIS_PALETTE[(idx >= 0 ? idx : 0) % AXIS_PALETTE.length];
}

export function project3D(
  rot: CubeRotation,
  x: number,
  y: number,
  z: number,
  scale = 68,
  cx = 160,
  cy = 104
): ProjectedPoint {
  const cY = Math.cos(rot.yaw);
  const sY = Math.sin(rot.yaw);
  const cP = Math.cos(rot.pitch);
  const sP = Math.sin(rot.pitch);
  const rx = x * cY - z * sY;
  const rz = x * sY + z * cY;
  const ry = y * cP - rz * sP;
  const rz2 = y * sP + rz * cP;
  return { sx: cx + rx * scale, sy: cy - ry * scale, depth: rz2 };
}

export function rotateNormal3D(rot: CubeRotation, nx: number, ny: number, nz: number): number {
  const cY = Math.cos(rot.yaw);
  const sY = Math.sin(rot.yaw);
  const cP = Math.cos(rot.pitch);
  const sP = Math.sin(rot.pitch);
  const rz = nx * sY + nz * cY;
  return ny * sP + rz * cP;
}

/**
 * Parse boundary face formulas (e.g. "i = 0", "j = 1", "i = j", "i = 0 ∧ j = 1")
 * and extract free dimension variables + structured face assignments.
 * Dimensions fixed to 0 or 1 by `goalRaw.cofibration` are excluded from the free cube dims.
 */
export function analyzeCubicalGoal(goalRaw: GoalRaw): AnalyzedCubicalGoal {
  const fixedDims = new Set<string>();
  if (goalRaw.cofibration) {
    for (const part of String(goalRaw.cofibration).split("∧")) {
      const m = part.trim().match(/^([^\s=∧∨]+)\s*=\s*([01])$/);
      if (m) fixedDims.add(m[1]);
    }
  }

  const dims = (goalRaw.context || [])
    .filter((e) => e.kind === "dim" && e.in_scope && !fixedDims.has(e.name))
    .map((e) => e.name);

  const faces: ParsedFace[] = (goalRaw.boundary || []).map((f, idx) => {
    const termText = f.term?.glued ?? f.call?.glued ?? "";
    const raw = (f.face || "").trim();
    const eqConst = raw.match(/^([^\s=∧∨]+)\s*=\s*([01])$/);
    const eqDiag = !eqConst ? raw.match(/^([^\s=∧∨]+)\s*=\s*([^\s=∧∨]+)$/) : null;
    return {
      idx,
      face: raw,
      term: termText,
      unfilledHole: f.unfilledHole || null,
      dim: eqConst ? eqConst[1] : null,
      val: eqConst ? (Number(eqConst[2]) as 0 | 1) : null,
      diag: eqDiag ? [eqDiag[1], eqDiag[2]] : null,
    };
  });

  for (const f of faces) {
    if (f.dim && !fixedDims.has(f.dim) && !dims.includes(f.dim)) {
      dims.push(f.dim);
    }
    if (f.diag) {
      if (!fixedDims.has(f.diag[0]) && !dims.includes(f.diag[0])) dims.push(f.diag[0]);
      if (!fixedDims.has(f.diag[1]) && !dims.includes(f.diag[1])) dims.push(f.diag[1]);
    }
  }

  return { dims, faces, fixedDims };
}

/**
 * Lock axis colors across Net and Face views when inside an hcom/com
 * (`i` teal, `j` blue, `k` lavender in both 1D and 2D).
 */
export function computeColorDims(dims: string[], hcomNet: HcomNet | null): string[] {
  if (!hcomNet) return dims;
  const arr = [...(hcomNet.dims || [])];
  if (hcomNet.tubeVar && !arr.includes(hcomNet.tubeVar)) {
    while (arr.length < 2) arr.push("");
    arr.push(hcomNet.tubeVar);
  }
  for (const d of dims) {
    if (!arr.includes(d)) arr.push(d);
  }
  return arr;
}

/**
 * Align 2D Face view with the active flap's exact orientation in the 2D hcom Net
 * so switching Net <-> Face acts like a direct zoom with zero rotation or flip.
 */
export function computeFace2DOrientation(
  hcomNet: HcomNet | null,
  activeDims: string[]
): Face2DOrientation | null {
  if (!hcomNet || hcomNet.role !== "tube" || hcomNet.dims?.length !== 2 || activeDims.length !== 2) {
    return null;
  }
  const [nd0, nd1] = hcomNet.dims;
  const kVar = hcomNet.tubeVar;
  const activeTube = (hcomNet.tubes || []).find((t) => t.isActive);
  const kOutDir: 1 | -1 = hcomNet.from === "1" && hcomNet.to === "0" ? -1 : 1;
  const negKOutDir: 1 | -1 = kOutDir === 1 ? -1 : 1;

  if (!activeTube || !kVar || !activeDims.includes(kVar)) {
    return null;
  }
  if (activeTube.dim === nd1 && activeTube.val === 1 && activeDims.includes(nd0)) {
    return { d0: nd0, dir0: 1, d1: kVar, dir1: kOutDir };
  }
  if (activeTube.dim === nd1 && activeTube.val === 0 && activeDims.includes(nd0)) {
    return { d0: nd0, dir0: 1, d1: kVar, dir1: negKOutDir };
  }
  if (activeTube.dim === nd0 && activeTube.val === 1 && activeDims.includes(nd1)) {
    return { d0: kVar, dir0: kOutDir, d1: nd1, dir1: 1 };
  }
  if (activeTube.dim === nd0 && activeTube.val === 0 && activeDims.includes(nd1)) {
    return { d0: kVar, dir0: negKOutDir, d1: nd1, dir1: 1 };
  }
  return null;
}

/**
 * Filter and specialize boundary faces under pinned dimensions (`pins`).
 * - Matched pinned faces (`d = v`) are returned in `sliceFaces` for the slice banner.
 * - Opposite pinned faces (`d = 1 - v`) are dropped so they never leak into the slice.
 * - Diagonal faces (`a = b`) with one pinned side specialize to a const face (`b = v`).
 * - Server-evaluated overrides (`cachedResults`) replace specialized face terms + names.
 */
export function computeSlicedFaces(
  faces: ParsedFace[],
  interactiveBoundary: ShownName[][],
  pins: Record<string, 0 | 1>,
  cachedResults: Map<number, SliceOverride> | null
): {
  sliceFaces: ParsedFace[];
  activeFaces: ParsedFace[];
  slicedInteractive: ShownName[][];
} {
  if (Object.keys(pins).length === 0) {
    return {
      sliceFaces: [],
      activeFaces: faces,
      slicedInteractive: interactiveBoundary,
    };
  }

  const slicedInteractive = [...interactiveBoundary];
  const sliceFaces: ParsedFace[] = [];
  const rawActive: ParsedFace[] = [];
  const seenConst = new Set<string>();

  for (const f of faces) {
    if (f.dim && pins[f.dim] !== undefined) {
      if (f.val === pins[f.dim]) {
        sliceFaces.push(f);
      }
      continue;
    }

    const ov = cachedResults?.get(f.idx);
    const nextTerm = ov ? ov.term : f.term;
    if (ov) {
      slicedInteractive[f.idx] = ov.names || [];
    }

    if (f.diag) {
      const [a, b] = f.diag;
      const pa = pins[a];
      const pb = pins[b];
      if (pa !== undefined && pb !== undefined) {
        continue;
      }
      if (pa !== undefined) {
        rawActive.push({
          ...f,
          face: `${b} = ${pa}`,
          dim: b,
          val: pa,
          diag: null,
          term: nextTerm,
          fromDiag: f.face,
        });
        continue;
      }
      if (pb !== undefined) {
        rawActive.push({
          ...f,
          face: `${a} = ${pb}`,
          dim: a,
          val: pb,
          diag: null,
          term: nextTerm,
          fromDiag: f.face,
        });
        continue;
      }
    }

    if (f.dim && f.val !== null) {
      seenConst.add(`${f.dim}=${f.val}`);
    }
    rawActive.push({ ...f, term: nextTerm });
  }

  // Dedupe specialized diagonals that collapse onto an already-present const face (e.g. m = k at k = 0)
  const activeFaces: ParsedFace[] = [];
  for (const f of rawActive) {
    if (f.fromDiag && f.dim && f.val !== null && seenConst.has(`${f.dim}=${f.val}`)) {
      continue;
    }
    if (f.dim && f.val !== null) {
      seenConst.add(`${f.dim}=${f.val}`);
    }
    activeFaces.push(f);
  }

  return { sliceFaces, activeFaces, slicedInteractive };
}

export function formatNetSlot(
  text: string | null | undefined,
  isHole: boolean,
  holeLabel: string | null | undefined
): { display: string; isHoleStyle: boolean } {
  if (isHole) {
    const trimmed = (text || "").trim();
    const isEmpty = /^\?[^\s]*$/.test(trimmed) || /^\{\!\s*\!\}$/.test(trimmed);
    return { display: isEmpty ? holeLabel || "?" : trimmed, isHoleStyle: true };
  }
  return { display: text || "?", isHoleStyle: false };
}
