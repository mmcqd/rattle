import type { BoundaryFace, ContextEntry, GoalRaw } from "./types";

export interface HcomFaceOption {
  face: string;
  picked: boolean;
  termPreview: string;
  reason: string | null;
  isBoundary: boolean;
}

export interface HcomDirectionPreset {
  from: string;
  to: string;
  label: string;
  kind: "compose" | "fill";
  defaultFaces: string[];
  matchedFace: string | null;
}

const TUBE_VAR_CANDIDATES = ["k", "m", "r", "l", "t", "s", "k0", "k1", "k2", "k3", "k4"];

export function escapeSnippetText(s: string): string {
  return s.replace(/([\\$}])/g, "\\$1");
}

export function extractFixedDims(cofibration: string | null | undefined): Set<string> {
  const fixed = new Set<string>();
  if (!cofibration) return fixed;
  for (const part of cofibration.split("∧")) {
    const m = part.trim().match(/^([^\s=∧∨]+)\s*=\s*([01])$/);
    if (m) fixed.add(m[1]);
  }
  return fixed;
}

export function parseConstFace(face: string): { dim: string; val: "0" | "1" } | null {
  const m = face.trim().match(/^([^\s=∧∨]+)\s*=\s*([01])$/);
  if (!m) return null;
  return { dim: m[1], val: m[2] as "0" | "1" };
}

export function parseDiagFace(face: string): [string, string] | null {
  if (parseConstFace(face)) return null;
  const m = face.trim().match(/^([^\s=∧∨]+)\s*=\s*([^\s=∧∨]+)$/);
  if (!m) return null;
  return [m[1], m[2]];
}

export function extractFreeDims(goal: GoalRaw): string[] {
  const fixedDims = extractFixedDims(goal.cofibration);
  const dims: string[] = [];
  const addDim = (name: string) => {
    if (
      name &&
      name !== "0" &&
      name !== "1" &&
      !fixedDims.has(name) &&
      !/[,|\\}\s=∧∨]/.test(name) &&
      !dims.includes(name)
    ) {
      dims.push(name);
    }
  };
  for (const e of goal.context ?? []) {
    if (e.kind === "dim" && e.in_scope) {
      addDim(e.name);
    }
  }
  for (const f of goal.boundary ?? []) {
    const cf = parseConstFace(f.face);
    if (cf) {
      addDim(cf.dim);
      continue;
    }
    const dg = parseDiagFace(f.face);
    if (dg) {
      addDim(dg[0]);
      addDim(dg[1]);
    }
  }
  return dims;
}

export function pickFreshTubeVar(ctx: ContextEntry[]): string {
  const used = new Set<string>(ctx.map((e) => e.name));
  return TUBE_VAR_CANDIDATES.find((c) => !used.has(c)) ?? "k_";
}

export function sortBoundaryFaces(faces: BoundaryFace[], freeDims: string[]): BoundaryFace[] {
  const dimRank = new Map<string, number>();
  freeDims.forEach((d, idx) => dimRank.set(d, idx));

  return faces
    .map((face, origIdx) => ({ face, origIdx }))
    .sort((a, b) => {
      const ca = parseConstFace(a.face.face);
      const cb = parseConstFace(b.face.face);
      if (ca && cb) {
        const ra = dimRank.get(ca.dim) ?? 1000;
        const rb = dimRank.get(cb.dim) ?? 1000;
        if (ra !== rb) return ra - rb;
        if (ca.dim !== cb.dim) return ca.dim.localeCompare(cb.dim);
        if (ca.val !== cb.val) return ca.val === "0" ? -1 : 1;
        return a.origIdx - b.origIdx;
      }
      if (ca) return -1;
      if (cb) return 1;
      return a.origIdx - b.origIdx;
    })
    .map((x) => x.face);
}

function isConstEndpoint(ep: string | null): ep is "0" | "1" {
  return ep === "0" || ep === "1";
}

function summarizeTerm(f: BoundaryFace): string {
  if (f.unfilledHole) {
    const lineNum = f.unfilledHole.range?.start
      ? ` (L${f.unfilledHole.range.start.line + 1})`
      : "";
    return `${f.unfilledHole.label}${lineNum}`;
  }
  const raw = (f.term?.glued ?? f.call?.glued ?? "").replace(/\s+/g, " ").trim();
  if (raw.length <= 52) return raw;
  return raw.slice(0, 49) + "…";
}

function fillerInfo(
  from: string | null,
  to: string | null
): { fillDim: string; constEnd: "0" | "1"; oppEnd: "0" | "1" } | null {
  if (!from || !to) return null;
  if (isConstEndpoint(from) && !isConstEndpoint(to)) {
    return { fillDim: to, constEnd: from, oppEnd: from === "0" ? "1" : "0" };
  }
  if (isConstEndpoint(to) && !isConstEndpoint(from)) {
    return { fillDim: from, constEnd: to, oppEnd: to === "0" ? "1" : "0" };
  }
  return null;
}

/**
 * Decide which tube faces should be pre-selected vs skipped for `hcom from to`.
 *
 * For a filler along a dimension variable `d` (e.g. `0 → i`, `1 → i`, `i → 1`, `i → 0`):
 * - `d = constEnd` collapses directly to the cap (`hcom 0 0 cap tubes ≡ cap`), so it is skipped.
 * - `d = oppEnd` is the full composition endpoint (`hcom 0 1 cap tubes`), so it is skipped by default.
 * All remaining boundary faces are pre-selected. Unconstrained non-fill `d' = 0 / 1` faces are
 * offered unchecked so the user can still opt into them if needed.
 */
export function planTubeFaces(
  faces: BoundaryFace[],
  freeDims: string[],
  from: string | null,
  to: string | null
): HcomFaceOption[] {
  const sorted = sortBoundaryFaces(faces, freeDims);
  const fill = fillerInfo(from, to);
  const bothSymbolic =
    Boolean(from && to && !isConstEndpoint(from) && !isConstEndpoint(to) && from !== to);

  const pickedList: HcomFaceOption[] = [];
  const skippedList: HcomFaceOption[] = [];
  const seenConst = new Set<string>();

  for (const f of sorted) {
    const faceLabel = f.face.trim();
    const cf = parseConstFace(faceLabel);
    if (cf) seenConst.add(`${cf.dim}=${cf.val}`);
    const termPreview = summarizeTerm(f);

    if (fill && cf && cf.dim === fill.fillDim) {
      const reason =
        cf.val === fill.constEnd
          ? `skipped · ${fill.fillDim} = ${fill.constEnd} collapses to cap`
          : `skipped · fill endpoint along ${fill.fillDim}`;
      skippedList.push({
        face: faceLabel,
        picked: false,
        termPreview,
        reason,
        isBoundary: true,
      });
      continue;
    }

    if (bothSymbolic && from && to) {
      const dg = parseDiagFace(faceLabel);
      if (dg && ((dg[0] === from && dg[1] === to) || (dg[0] === to && dg[1] === from))) {
        skippedList.push({
          face: faceLabel,
          picked: false,
          termPreview,
          reason: `skipped · ${from} = ${to} collapses to cap`,
          isBoundary: true,
        });
        continue;
      }
    }

    pickedList.push({
      face: faceLabel,
      picked: true,
      termPreview,
      reason: null,
      isBoundary: true,
    });
  }

  const unconstrainedList: HcomFaceOption[] = [];
  for (const d of freeDims) {
    if (fill && d === fill.fillDim) continue;
    for (const v of ["0", "1"] as const) {
      if (seenConst.has(`${d}=${v}`)) continue;
      unconstrainedList.push({
        face: `${d} = ${v}`,
        picked: false,
        termPreview: "",
        reason: "unconstrained · add optional tube",
        isBoundary: false,
      });
    }
  }

  return [...pickedList, ...skippedList, ...unconstrainedList];
}

function matchesEndpointHcom(
  faces: BoundaryFace[],
  from: string,
  to: string
): string | null {
  const fill = fillerInfo(from, to);
  if (!fill) return null;

  // At `fillDim = oppEnd`, `hcom from to` evaluates to `hcom r' s'` with both endpoints constant:
  const expectedFrom = from === fill.fillDim ? fill.oppEnd : from;
  const expectedTo = to === fill.fillDim ? fill.oppEnd : to;
  const targetPrefix = `hcom ${expectedFrom} ${expectedTo} `;

  for (const f of faces) {
    const cf = parseConstFace(f.face);
    if (!cf || cf.dim !== fill.fillDim || cf.val !== fill.oppEnd) continue;
    const candidates = [f.term?.glued, f.term?.normal, f.call?.glued];
    for (const cand of candidates) {
      if (!cand) continue;
      const raw = cand
        .replace(/\s+/g, " ")
        .trim()
        .replace(/^\(\s*/, "");
      if (raw.startsWith(targetPrefix)) {
        return `${fill.fillDim} = ${fill.oppEnd}`;
      }
    }
  }
  return null;
}

export function buildDirectionPresets(
  faces: BoundaryFace[],
  freeDims: string[]
): HcomDirectionPreset[] {
  const makePreset = (from: string, to: string, kind: "compose" | "fill"): HcomDirectionPreset => {
    const plan = planTubeFaces(faces, freeDims, from, to);
    return {
      from,
      to,
      label: `${from} → ${to}`,
      kind,
      defaultFaces: plan.filter((p) => p.picked).map((p) => p.face),
      matchedFace: kind === "fill" ? matchesEndpointHcom(faces, from, to) : null,
    };
  };

  const composeFwd = makePreset("0", "1", "compose");
  const composeRev = makePreset("1", "0", "compose");

  const matchedFills: HcomDirectionPreset[] = [];
  const primaryFills: HcomDirectionPreset[] = [];
  const secondaryFills: HcomDirectionPreset[] = [];

  for (const d of freeDims) {
    const dirPairs: Array<[string, string, boolean]> = [
      ["0", d, true],
      ["1", d, false],
      [d, "1", false],
      [d, "0", false],
    ];
    for (const [from, to, isPrimary] of dirPairs) {
      const preset = makePreset(from, to, "fill");
      // Skip filler presets when there are no perpendicular faces/dims at all (e.g. 1D path).
      if (preset.defaultFaces.length === 0 && freeDims.length < 2) continue;
      if (preset.matchedFace) {
        matchedFills.push(preset);
      } else if (isPrimary) {
        primaryFills.push(preset);
      } else {
        secondaryFills.push(preset);
      }
    }
  }

  return [...matchedFills, composeFwd, ...primaryFills, composeRev, ...secondaryFills];
}

export interface FormatHcomSnippetOptions {
  from: string | null;
  to: string | null;
  selectedFaces: string[];
  kName: string;
  freeDims: string[];
  probeInner: string;
  agdaStyle: boolean;
  sysIndent: string;
  needsParens: boolean;
}

// The parser reads one atom for the cap. Leave simple names, projections and
// single groups alone, and group anything more complex, including "(f x) (g i)".
function formatProbeCap(term: string): string {
  const atom = /^[\p{L}\p{M}\p{N}_'.-]+$|^\([^()]*\)$/u.test(term);
  return escapeSnippetText(atom ? term : `(${term})`);
}

export function formatHcomSnippet(opts: FormatHcomSnippetOptions): string {
  const {
    from,
    to,
    selectedFaces,
    kName,
    freeDims,
    probeInner,
    agdaStyle,
    sysIndent,
    needsParens,
  } = opts;

  const rChoices = ["0", "1", ...freeDims].join(",");
  const sChoices = ["1", "0", ...freeDims].join(",");
  const fromPart = from ? escapeSnippetText(from) : `\${1|${rChoices}|}`;
  const toPart = to ? escapeSnippetText(to) : `\${2|${sChoices}|}`;

  const emptyHole = agdaStyle ? "{!  !}" : "?";
  const emptyHoleTabstop = agdaStyle ? "{! $0 !}" : "$0?";
  const hasCap = probeInner.length > 0;
  const capSnippet = hasCap ? formatProbeCap(probeInner) : emptyHoleTabstop;

  let body: string;
  if (selectedFaces.length === 0) {
    body = `hcom ${fromPart} ${toPart} ${capSnippet} []`;
  } else {
    const branches = selectedFaces.map((face, idx) => {
      const sep = idx === 0 ? "[ " : "| ";
      const hole = hasCap && idx === 0 ? emptyHoleTabstop : emptyHole;
      return `${sysIndent}${sep}${escapeSnippetText(face)} ↦ ${escapeSnippetText(kName)}. ${hole}`;
    });
    body = `hcom ${fromPart} ${toPart} ${capSnippet}\n${branches.join("\n")}\n${sysIndent}]`;
  }
  return needsParens ? `(${body})` : body;
}
