import type { HcomNet, HcomNetTarget, HcomNetTube, ShownName } from "../types";
import { AXIS_PALETTE, axisColor, formatNetSlot, type ParsedFace } from "./cubical";
import { postMessage, renderInteractiveTerm, svgEl } from "./dom";

function pickByDimVal<T extends { dim: string | null; val: number | null }>(
  list: T[] | undefined,
  usedSet: Set<number>,
  dim: string,
  val: number
): T | null {
  const idx = (list || []).findIndex((x, i) => !usedSet.has(i) && x.dim === dim && x.val === val);
  if (idx >= 0 && list) {
    usedSet.add(idx);
    return list[idx];
  }
  return null;
}

function makeNetBaseCard(
  net: HcomNet,
  uri: string,
  borderColors?: { lr?: string; tb?: string }
): HTMLDivElement {
  const cap = net.cap;
  const { display, isHoleStyle } = formatNetSlot(cap.text, cap.isHole, cap.holeLabel);
  const card = document.createElement("div");
  card.className = `hcom-base${isHoleStyle ? " hole" : ""}${cap.isActive ? " active" : ""}`;
  if (borderColors?.lr) card.style.setProperty("--base-lr", borderColors.lr);
  if (borderColors?.tb) card.style.setProperty("--base-tb", borderColors.tb);
  card.title = cap.isActive ? "Active base hole" : "Jump to base";
  if (cap.range) {
    card.addEventListener("click", () => {
      postMessage({ type: "jumpTo", location: { uri, range: cap.range } });
    });
  }

  const tag = document.createElement("div");
  tag.className = "hcom-base-tag";
  tag.textContent = net.tubeVar ? `${net.tubeVar} = ${net.from}` : net.from;
  card.appendChild(tag);

  const val = document.createElement("div");
  val.className = isHoleStyle ? "hcom-hole-text" : "hcom-term-text";
  val.textContent = display;
  card.appendChild(val);
  return card;
}

function makeNetFlapCard(
  side: "top" | "bottom" | "left" | "right",
  dim: string,
  val: 0 | 1,
  faceCol: string,
  sideCol: string,
  rimCol: string,
  tube: HcomNetTube,
  hasRim: boolean,
  uri: string
): HTMLDivElement {
  const { display, isHoleStyle } = formatNetSlot(tube.body, tube.isHole, tube.holeLabel);
  const flap = document.createElement("div");
  flap.className = `hcom-flap hcom-flap-${side}${isHoleStyle ? " hole" : ""}${tube.isActive ? " active" : ""}${hasRim ? " has-rim" : ""}`;
  flap.style.setProperty("--axis-color", faceCol);
  flap.style.setProperty("--face-color", faceCol);
  flap.style.setProperty("--side-color", sideCol);
  flap.style.setProperty("--rim-color", rimCol);
  flap.title = tube.isActive ? `Active ${dim} = ${val} face` : `Jump to ${dim} = ${val} tube`;
  if (tube.range) {
    flap.addEventListener("click", () => {
      postMessage({ type: "jumpTo", location: { uri, range: tube.range } });
    });
  }

  const tag = document.createElement("div");
  tag.className = "cubical-edge-tag";
  tag.textContent = `${dim} = ${val}`;
  flap.appendChild(tag);

  const bodyEl = document.createElement("div");
  bodyEl.className = isHoleStyle ? "hcom-hole-text" : "hcom-term-text";
  bodyEl.textContent = display;
  flap.appendChild(bodyEl);
  return flap;
}

function makeNetEdgeLabel(
  side: "top" | "bottom" | "left" | "right",
  dim: string,
  val: 0 | 1,
  axisCol: string,
  target: HcomNetTarget,
  net: HcomNet,
  linkedFlap: HTMLElement | null,
  uri: string,
  detached = false
): HTMLDivElement {
  const el = document.createElement("div");
  const unfilled = target.unfilledHole || null;
  el.className = `hcom-edge-label hcom-edge-${side}${detached ? " detached" : ""}${unfilled ? " unfilled" : ""}`;
  el.style.setProperty("--axis-color", axisCol);
  const kLbl = net.tubeVar ? `${net.tubeVar} = ${net.to}` : `at ${net.to}`;
  if (detached) {
    const tag = document.createElement("div");
    tag.className = "cubical-edge-tag";
    tag.textContent = `${dim} = ${val}`;
    el.appendChild(tag);
  }
  const term = document.createElement("div");
  term.className = "hcom-rim-term";
  if (unfilled) {
    const lineNum = unfilled.range?.start ? `L${unfilled.range.start.line + 1}` : "";
    term.classList.add("cubical-unfilled-link");
    term.textContent = lineNum ? `${unfilled.label} (${lineNum})` : unfilled.label;
    el.title = `Unfilled outer tube ${unfilled.label}${lineNum ? ` at ${lineNum}` : ""} on ${dim} = ${val}`;
    if (unfilled.range) {
      const range = unfilled.range;
      el.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri, range } });
      });
    }
  } else {
    el.title = detached
      ? `Outer boundary on ${dim} = ${val}`
      : `Outer edge (${kLbl}) on ${dim} = ${val}`;
    term.appendChild(renderInteractiveTerm(target.term, target.names || []));
  }
  el.appendChild(term);
  if (linkedFlap) {
    el.addEventListener("mouseenter", () => linkedFlap.classList.add("rim-hover"));
    el.addEventListener("mouseleave", () => linkedFlap.classList.remove("rim-hover"));
  }
  return el;
}

function appendNetExtras(
  container: HTMLElement,
  net: HcomNet,
  usedTubes: Set<number>,
  usedTargets: Set<number>,
  uri: string
): void {
  const extraTubes = (net.tubes || []).filter((_, i) => !usedTubes.has(i));
  const extraTargets = (net.targets || []).filter((_, i) => !usedTargets.has(i));
  if (extraTubes.length === 0 && extraTargets.length === 0) return;

  const grid = document.createElement("div");
  grid.className = "cubical-card-grid";
  if (extraTubes.length + extraTargets.length === 1) {
    grid.style.gridTemplateColumns = "1fr";
  }
  for (const t of extraTubes) {
    const { display, isHoleStyle } = formatNetSlot(t.body, t.isHole, t.holeLabel);
    const card = document.createElement("div");
    card.className = `hcom-flap hcom-flap-extra${isHoleStyle ? " hole" : ""}${t.isActive ? " active" : ""}`;
    card.style.setProperty("--axis-color", "var(--cof-color)");
    if (t.range) {
      card.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri, range: t.range } });
      });
    }
    const tag = document.createElement("div");
    tag.className = "cubical-edge-tag";
    tag.textContent = t.face;
    const body = document.createElement("div");
    body.className = isHoleStyle ? "hcom-hole-text" : "hcom-term-text";
    body.textContent = display;
    card.append(tag, body);
    grid.appendChild(card);
  }
  for (const tg of extraTargets) {
    const card = document.createElement("div");
    const unfilled = tg.unfilledHole || null;
    card.className = `hcom-edge-label detached${unfilled ? " unfilled" : ""}`;
    card.style.setProperty("--axis-color", "var(--cof-color)");
    const tag = document.createElement("div");
    tag.className = "cubical-edge-tag";
    tag.textContent = tg.face;
    const body = document.createElement("div");
    body.className = "hcom-rim-term";
    if (unfilled) {
      const lineNum = unfilled.range?.start ? `L${unfilled.range.start.line + 1}` : "";
      body.classList.add("cubical-unfilled-link");
      body.textContent = lineNum ? `${unfilled.label} (${lineNum})` : unfilled.label;
      if (unfilled.range) {
        const range = unfilled.range;
        card.addEventListener("click", () => {
          postMessage({ type: "jumpTo", location: { uri, range } });
        });
      }
    } else {
      body.appendChild(renderInteractiveTerm(tg.term, tg.names || []));
    }
    card.append(tag, body);
    grid.appendChild(card);
  }
  container.appendChild(grid);
}

export function buildHcomNet1D(net: HcomNet, uri: string): HTMLDivElement {
  const d0 = net.dims[0];
  const c0 = AXIS_PALETTE[0];
  const ck = AXIS_PALETTE[2];
  const usedTubes = new Set<number>();
  const usedTargets = new Set<number>();

  const t0 = pickByDimVal(net.tubes, usedTubes, d0, 0);
  const t1 = pickByDimVal(net.tubes, usedTubes, d0, 1);
  const g0 = pickByDimVal(net.targets, usedTargets, d0, 0);
  const g1 = pickByDimVal(net.targets, usedTargets, d0, 1);

  const rootWrap = document.createElement("div");
  rootWrap.className = "hcom-net-root";

  const grid = document.createElement("div");
  grid.className = "hcom-net-1d";

  let leftFlap: HTMLDivElement | null = null;
  let rightFlap: HTMLDivElement | null = null;
  if (t0) {
    leftFlap = makeNetFlapCard("top", d0, 0, c0, c0, ck, t0, Boolean(g0), uri);
    leftFlap.classList.add("hcom-net-1d-left");
  }
  if (t1) {
    rightFlap = makeNetFlapCard("top", d0, 1, c0, c0, ck, t1, Boolean(g1), uri);
    rightFlap.classList.add("hcom-net-1d-right");
  }

  if (g0) {
    const lbl = makeNetEdgeLabel("top", d0, 0, t0 ? ck : c0, g0, net, leftFlap, uri, !t0);
    lbl.classList.add("hcom-net-1d-top-left");
    grid.appendChild(lbl);
  }
  if (g1) {
    const lbl = makeNetEdgeLabel("top", d0, 1, t1 ? ck : c0, g1, net, rightFlap, uri, !t1);
    lbl.classList.add("hcom-net-1d-top-right");
    grid.appendChild(lbl);
  }

  const lid = document.createElement("div");
  lid.className = "hcom-net-1d-lid";
  const svg = svgEl("svg", { class: "cubical-svg", viewBox: "0 0 112 24", width: 112, height: 24 });
  svg.appendChild(
    svgEl("line", {
      x1: 4, y1: 18, x2: 108, y2: 18,
      stroke: c0, "stroke-width": 1.6, "stroke-dasharray": "4,3", opacity: "0.75",
    })
  );
  svg.appendChild(
    svgEl(
      "text",
      {
        x: 56, y: 12, "text-anchor": "middle",
        fill: c0, "font-size": 10.5, "font-family": "var(--mono)", "font-weight": "600",
      },
      `${d0} →`
    )
  );
  lid.appendChild(svg);
  grid.appendChild(lid);

  if (leftFlap) grid.appendChild(leftFlap);

  const mid = document.createElement("div");
  mid.className = "hcom-net-1d-mid";
  const midSvg = svgEl("svg", { class: "cubical-svg", viewBox: "0 0 112 56", width: 112, height: 56 });
  midSvg.appendChild(
    svgEl("line", {
      x1: 56, y1: 46, x2: 56, y2: 14,
      stroke: ck, "stroke-width": 1.4, opacity: "0.7",
    })
  );
  midSvg.appendChild(
    svgEl("polyline", {
      points: "52,19 56,13 60,19",
      fill: "none", stroke: ck, "stroke-width": 1.4, opacity: "0.85",
    })
  );
  if (net.tubeVar) {
    midSvg.appendChild(
      svgEl(
        "text",
        {
          x: 64, y: 34, "text-anchor": "start",
          fill: ck, "font-size": 10.5, "font-family": "var(--mono)", "font-weight": "600",
        },
        net.tubeVar
      )
    );
  }
  mid.appendChild(midSvg);
  grid.appendChild(mid);

  if (rightFlap) grid.appendChild(rightFlap);

  const baseCard = makeNetBaseCard(net, uri, { lr: c0, tb: c0 });
  baseCard.classList.add("hcom-net-1d-base");
  grid.appendChild(baseCard);

  rootWrap.appendChild(grid);
  appendNetExtras(rootWrap, net, usedTubes, usedTargets, uri);
  return rootWrap;
}

export function buildHcomNet2D(
  net: HcomNet,
  activeFaces: ParsedFace[],
  interactiveBoundary: ShownName[][],
  uri: string
): HTMLDivElement {
  const [d0, d1] = net.dims;
  const c0 = AXIS_PALETTE[0];
  const c1 = AXIS_PALETTE[1];
  const ck = AXIS_PALETTE[2];
  const usedTubes = new Set<number>();
  const usedTargets = new Set<number>();

  const tLeft = pickByDimVal(net.tubes, usedTubes, d0, 0);
  const tRight = pickByDimVal(net.tubes, usedTubes, d0, 1);
  const tBot = pickByDimVal(net.tubes, usedTubes, d1, 0);
  const tTop = pickByDimVal(net.tubes, usedTubes, d1, 1);

  const gLeft = pickByDimVal(net.targets, usedTargets, d0, 0);
  const gRight = pickByDimVal(net.targets, usedTargets, d0, 1);
  const gBot = pickByDimVal(net.targets, usedTargets, d1, 0);
  const gTop = pickByDimVal(net.targets, usedTargets, d1, 1);

  const rootWrap = document.createElement("div");
  rootWrap.className = "hcom-net-root";

  const grid = document.createElement("div");
  grid.className = "hcom-net-2d";

  // Quiet axis compass in top-left corner
  const compass = document.createElement("div");
  compass.className = "hcom-net-compass";
  const yAxis = document.createElement("div");
  yAxis.style.color = c1;
  yAxis.textContent = `↑ ${d1}`;
  const xAxis = document.createElement("div");
  xAxis.style.color = c0;
  xAxis.textContent = `${d0} →`;
  compass.append(yAxis, xAxis);
  grid.appendChild(compass);

  const baseCard = makeNetBaseCard(net, uri, { lr: c0, tb: c1 });
  baseCard.classList.add("hcom-net-2d-center");
  const addBaseRim = (side: "top" | "bottom" | "left" | "right", target: HcomNetTarget, color: string) => {
    const bar = document.createElement("div");
    bar.className = `hcom-base-rim hcom-base-rim-${side}${target.unfilledHole ? " unfilled" : ""}`;
    bar.style.setProperty("--rim-col", color);
    baseCard.appendChild(bar);
  };
  if (!tTop && gTop) addBaseRim("top", gTop, c1);
  if (!tBot && gBot) addBaseRim("bottom", gBot, c1);
  if (!tLeft && gLeft) addBaseRim("left", gLeft, c0);
  if (!tRight && gRight) addBaseRim("right", gRight, c0);
  grid.appendChild(baseCard);

  const topFlap = tTop ? makeNetFlapCard("top", d1, 1, c1, c0, ck, tTop, Boolean(gTop), uri) : null;
  if (topFlap) {
    topFlap.classList.add("hcom-net-2d-top");
    grid.appendChild(topFlap);
  }
  if (gTop) {
    const lbl = makeNetEdgeLabel("top", d1, 1, tTop ? ck : c1, gTop, net, topFlap || baseCard, uri, !tTop);
    lbl.classList.add("hcom-net-2d-top-lbl");
    grid.appendChild(lbl);
  }

  const leftFlap = tLeft ? makeNetFlapCard("left", d0, 0, c0, c1, ck, tLeft, Boolean(gLeft), uri) : null;
  if (leftFlap) {
    leftFlap.classList.add("hcom-net-2d-left");
    grid.appendChild(leftFlap);
  }
  if (gLeft) {
    const lbl = makeNetEdgeLabel("left", d0, 0, tLeft ? ck : c0, gLeft, net, leftFlap || baseCard, uri, !tLeft);
    lbl.classList.add("hcom-net-2d-left-lbl");
    grid.appendChild(lbl);
  }

  const rightFlap = tRight ? makeNetFlapCard("right", d0, 1, c0, c1, ck, tRight, Boolean(gRight), uri) : null;
  if (rightFlap) {
    rightFlap.classList.add("hcom-net-2d-right");
    grid.appendChild(rightFlap);
  }
  if (gRight) {
    const lbl = makeNetEdgeLabel("right", d0, 1, tRight ? ck : c0, gRight, net, rightFlap || baseCard, uri, !tRight);
    lbl.classList.add("hcom-net-2d-right-lbl");
    grid.appendChild(lbl);
  }

  const botFlap = tBot ? makeNetFlapCard("bottom", d1, 0, c1, c0, ck, tBot, Boolean(gBot), uri) : null;
  if (botFlap) {
    botFlap.classList.add("hcom-net-2d-bottom");
    grid.appendChild(botFlap);
  }
  if (gBot) {
    const lbl = makeNetEdgeLabel("bottom", d1, 0, tBot ? ck : c1, gBot, net, botFlap || baseCard, uri, !tBot);
    lbl.classList.add("hcom-net-2d-bottom-lbl");
    grid.appendChild(lbl);
  }

  interface CornerSpec {
    cls: "tl" | "tr" | "bl" | "br";
    a: HcomNetTube | null;
    b: HcomNetTube | null;
    aEl: HTMLDivElement | null;
    bEl: HTMLDivElement | null;
    aOther: [string, 0 | 1];
    bOther: [string, 0 | 1];
    aColor: string;
    bColor: string;
    d: string;
    p1: [number, number];
    p2: [number, number];
  }

  const corners: CornerSpec[] = [
    {
      cls: "tl", a: tLeft, b: tTop, aEl: leftFlap, bEl: topFlap,
      aOther: [d1, 1], bOther: [d0, 0], aColor: c1, bColor: c0,
      d: "M 15 52 A 37 37 0 0 1 52 15", p1: [15, 51], p2: [51, 15],
    },
    {
      cls: "tr", a: tRight, b: tTop, aEl: rightFlap, bEl: topFlap,
      aOther: [d1, 1], bOther: [d0, 1], aColor: c1, bColor: c0,
      d: "M 0 15 A 37 37 0 0 1 37 52", p1: [1, 15], p2: [37, 51],
    },
    {
      cls: "bl", a: tLeft, b: tBot, aEl: leftFlap, bEl: botFlap,
      aOther: [d1, 0], bOther: [d0, 0], aColor: c1, bColor: c0,
      d: "M 15 0 A 37 37 0 0 0 52 37", p1: [15, 1], p2: [51, 37],
    },
    {
      cls: "br", a: tRight, b: tBot, aEl: rightFlap, bEl: botFlap,
      aOther: [d1, 0], bOther: [d0, 1], aColor: c1, bColor: c0,
      d: "M 0 37 A 37 37 0 0 0 37 0", p1: [1, 37], p2: [37, 1],
    },
  ];

  for (const c of corners) {
    if (!c.a || !c.b) continue;
    const cell = document.createElement("div");
    const isLit = Boolean(c.a.isActive || c.b.isActive);
    const activeSeamColor = c.a.isActive ? c.aColor : c.b.isActive ? c.bColor : ck;
    cell.className = `hcom-corner hcom-corner-${c.cls}${isLit ? " lit" : ""}`;
    cell.style.setProperty("--seam-color", activeSeamColor);
    const svg = svgEl("svg", { class: "corner-arc-svg", width: 52, height: 52, viewBox: "0 0 52 52" });
    svg.appendChild(svgEl("path", { class: "arc-path", d: c.d }));
    svg.appendChild(svgEl("circle", { class: "arc-dot", cx: c.p1[0], cy: c.p1[1], r: 2.2 }));
    svg.appendChild(svgEl("circle", { class: "arc-dot", cx: c.p2[0], cy: c.p2[1], r: 2.2 }));
    cell.appendChild(svg);

    if (isLit) {
      const [otherDim, otherVal] = c.a.isActive ? c.aOther : c.bOther;
      const seamFace = (activeFaces || []).find((f) => f.dim === otherDim && f.val === otherVal);
      if (seamFace) {
        const lbl = document.createElement("div");
        lbl.className = "corner-seam-lbl";
        if (seamFace.unfilledHole) {
          lbl.classList.add("unfilled");
          lbl.textContent = seamFace.unfilledHole.label;
          lbl.title = `Seam ${otherDim} = ${otherVal} · Jump to ${seamFace.unfilledHole.label}`;
          if (seamFace.unfilledHole.range) {
            const range = seamFace.unfilledHole.range;
            lbl.addEventListener("click", () => {
              postMessage({ type: "jumpTo", location: { uri, range } });
            });
          }
        } else if (seamFace.term) {
          lbl.classList.add("filled");
          lbl.title = `Evaluated seam at ${otherDim} = ${otherVal}`;
          lbl.appendChild(renderInteractiveTerm(seamFace.term, interactiveBoundary[seamFace.idx] || []));
        }
        if (lbl.childNodes.length > 0) {
          cell.appendChild(lbl);
        }
      }
    }

    grid.appendChild(cell);

    const pairs: Array<[HTMLDivElement | null, string]> = [
      [c.aEl, c.aColor],
      [c.bEl, c.bColor],
    ];
    for (const [flapEl, hoverCol] of pairs) {
      if (!flapEl) continue;
      flapEl.addEventListener("mouseenter", () => {
        if (!isLit) cell.style.setProperty("--seam-color", hoverCol);
        cell.classList.add("hover-lit");
      });
      flapEl.addEventListener("mouseleave", () => {
        if (!isLit) cell.style.setProperty("--seam-color", activeSeamColor);
        cell.classList.remove("hover-lit");
      });
    }
  }

  rootWrap.appendChild(grid);
  appendNetExtras(rootWrap, net, usedTubes, usedTargets, uri);
  return rootWrap;
}

/** Compact cap + tube navigator strip for 3D+ hcoms (where a 2D unfolded cross-net doesn't apply). */
export function buildHcomStrip3D(
  net: HcomNet,
  colorDims: string[],
  uri: string
): HTMLDivElement {
  const strip = document.createElement("div");
  strip.className = "hcom-strip-3d";

  const hdr = document.createElement("div");
  hdr.className = "hcom-strip-header";
  const lbl = document.createElement("span");
  lbl.className = "hcom-strip-title";
  lbl.textContent = `Hcom · ${net.dims.length}D (${net.dims.join(", ")})`;
  const dirPill = document.createElement("span");
  dirPill.className = "hcom-dir-pill";
  dirPill.textContent = net.tubeVar ? `${net.tubeVar}: ${net.from} → ${net.to}` : `${net.from} → ${net.to}`;
  hdr.append(lbl, dirPill);
  strip.appendChild(hdr);

  const chips = document.createElement("div");
  chips.className = "hcom-strip-chips";

  const targetByFace = new Map<string, HcomNetTarget>();
  for (const tg of net.targets || []) {
    targetByFace.set(tg.face, tg);
  }

  if (net.cap) {
    const { display, isHoleStyle } = formatNetSlot(net.cap.text, net.cap.isHole, net.cap.holeLabel);
    const chip = document.createElement("button");
    chip.className = `hcom-slot-chip cap${isHoleStyle ? " hole" : ""}${net.cap.isActive ? " active" : ""}`;
    chip.title = net.cap.isActive ? "Active cap hole" : "Jump to hcom cap";
    const tag = document.createElement("span");
    tag.className = "hcom-slot-tag";
    tag.textContent = net.tubeVar ? `${net.tubeVar}=${net.from}` : "cap";
    const val = document.createElement("span");
    val.className = isHoleStyle ? "hcom-hole-text" : "hcom-slot-val";
    val.textContent = display.length > 18 ? display.slice(0, 16) + "…" : display;
    chip.append(tag, val);
    if (net.cap.range) {
      const range = net.cap.range;
      chip.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri, range } });
      });
    }
    chips.appendChild(chip);
  }

  for (const t of net.tubes || []) {
    const { display, isHoleStyle } = formatNetSlot(t.body, t.isHole, t.holeLabel);
    const chip = document.createElement("button");
    chip.className = `hcom-slot-chip${isHoleStyle ? " hole" : ""}${t.isActive ? " active" : ""}`;
    const col = t.dim ? axisColor(t.dim, colorDims) : "var(--cof-color)";
    chip.style.setProperty("--axis-color", col);
    const target = targetByFace.get(t.face);
    const targetNote = target
      ? target.unfilledHole
        ? ` · target: ${target.unfilledHole.label} (unfilled)`
        : target.term
          ? ` · target: ${target.term}`
          : ""
      : "";
    chip.title = `${t.isActive ? "Active tube" : "Jump to tube"} ${t.face}${targetNote}`;
    const tag = document.createElement("span");
    tag.className = "hcom-slot-tag";
    tag.textContent = t.face.replace(/\s*=\s*/, "=");
    const val = document.createElement("span");
    val.className = isHoleStyle ? "hcom-hole-text" : "hcom-slot-val";
    val.textContent = display.length > 18 ? display.slice(0, 16) + "…" : display;
    chip.append(tag, val);
    if (t.range) {
      const range = t.range;
      chip.addEventListener("click", () => {
        postMessage({ type: "jumpTo", location: { uri, range } });
      });
    }
    chips.appendChild(chip);
  }

  strip.appendChild(chips);
  return strip;
}
