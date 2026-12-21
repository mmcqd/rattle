#!/usr/bin/env node
/**
 * Unit tests for pure cubical geometry, slicing, and Net alignment (`extension/src/webview/cubical.ts`).
 */
import assert from "node:assert/strict";
import {
  analyzeCubicalGoal,
  computeColorDims,
  computeFace2DOrientation,
  computeSlicedFaces,
  formatNetSlot,
  project3D,
} from "../extension/src/webview/cubical.ts";

// 1. analyzeCubicalGoal excludes fixed cofibration dims and parses const + diagonal faces
const analyzed = analyzeCubicalGoal({
  id: "conn_demo/?2",
  name: null,
  cofibration: "i = 1 ∧ k = 0",
  context: [
    { name: "i", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "j", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "k", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "m", kind: "dim", type: null, value: null, in_scope: true, note: null },
  ],
  goal: { glued: "A" },
  boundary: [
    { face: "m = 0", term: { glued: "x" } },
    { face: "m = j", term: { glued: "p j" } },
  ],
  probe: null,
  unreachable: null,
  normal_note: null,
  computed: null,
});
assert.deepEqual(analyzed.dims, ["j", "m"]);
assert.deepEqual([...analyzed.fixedDims].sort(), ["i", "k"]);
assert.equal(analyzed.faces[0].dim, "m");
assert.equal(analyzed.faces[0].val, 0);
assert.deepEqual(analyzed.faces[1].diag, ["m", "j"]);

// 2. computeSlicedFaces hides opposite pinned faces and applies server overrides
const cubeFaces = analyzeCubicalGoal({
  id: "cube_asym/?0",
  name: null,
  cofibration: null,
  context: [
    { name: "i", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "j", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "k", kind: "dim", type: null, value: null, in_scope: true, note: null },
  ],
  goal: { glued: "A" },
  boundary: [
    { face: "i = 0", term: { glued: "x" } },
    { face: "j = 0", term: { glued: "x" } },
    { face: "k = 0", term: { glued: "x" } },
    { face: "i = 1", term: { glued: "conn_and p j k" } },
    { face: "j = 1", term: { glued: "conn_and p i k" } },
    { face: "k = 1", term: { glued: "conn_and p i j" } },
  ],
  probe: null,
  unreachable: null,
  normal_note: null,
  computed: null,
}).faces;

const overrides = new Map([
  [3, { term: "p j", names: [], evaluated: true }],
  [4, { term: "p i", names: [], evaluated: true }],
]);
const sliced = computeSlicedFaces(cubeFaces, [], { k: 1 }, overrides);
assert.deepEqual(sliced.sliceFaces.map((f) => f.face), ["k = 1"]);
assert.equal(
  sliced.activeFaces.find((f) => f.face === "k = 0"),
  undefined,
  "opposite pinned face k = 0 must not leak into k = 1 slice"
);
assert.equal(sliced.activeFaces.find((f) => f.face === "i = 1")?.term, "p j");
assert.equal(sliced.activeFaces.find((f) => f.face === "j = 1")?.term, "p i");

// 3. computeSlicedFaces specializes diagonal `m = k` under `k = 1` -> `m = 1`, and dedupes under `k = 0`
const fillFaces = analyzeCubicalGoal({
  id: "cube_fill/?0",
  name: null,
  cofibration: "i = 1",
  context: [
    { name: "j", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "k", kind: "dim", type: null, value: null, in_scope: true, note: null },
    { name: "m", kind: "dim", type: null, value: null, in_scope: true, note: null },
  ],
  goal: { glued: "A" },
  boundary: [
    { face: "m = 0", term: { glued: "x" } },
    { face: "m = k", term: { glued: "conn_and p j k" } },
    { face: "j = 0", term: { glued: "x" } },
  ],
  probe: null,
  unreachable: null,
  normal_note: null,
  computed: null,
}).faces;

const fillK1 = computeSlicedFaces(fillFaces, [], { k: 1 }, new Map([[1, { term: "p j", names: [], evaluated: true }]]));
const m1 = fillK1.activeFaces.find((f) => f.dim === "m" && f.val === 1);
assert.ok(m1, "diagonal m = k under k = 1 should specialize to const edge m = 1");
assert.equal(m1.term, "p j");

const fillK0 = computeSlicedFaces(fillFaces, [], { k: 0 }, new Map([[1, { term: "x", names: [], evaluated: true }]]));
const m0List = fillK0.activeFaces.filter((f) => f.dim === "m" && f.val === 0);
assert.equal(m0List.length, 1, "specialized diagonal m = 0 should dedupe against existing m = 0");

// 4. computeFace2DOrientation aligns 2D Face with active 2D Net flap
const mockNet = {
  key: "conn:0",
  role: "tube",
  activeFace: "i = 0",
  from: "0",
  to: "1",
  tubeVar: "k",
  dims: ["i", "j"],
  cap: { text: "x", isHole: false, holeLabel: null, isActive: false, range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } } },
  tubes: [
    { face: "i = 0", dim: "i", val: 0, binder: "k", body: "{!  !}", isHole: true, holeLabel: "?0", isActive: true, range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } } },
  ],
  targets: [],
};
assert.deepEqual(computeFace2DOrientation(mockNet, ["j", "k"]), {
  d0: "k",
  dir0: -1,
  d1: "j",
  dir1: 1,
});
assert.deepEqual(computeColorDims(["j", "k"], mockNet), ["i", "j", "k"]);

// 5. Horizontal yaw drag sign: decreasing yaw moves front vertex (0,0,+1) right (+sx)
const p0 = project3D({ yaw: 0, pitch: 0 }, 0, 0, 1);
const pRight = project3D({ yaw: -0.2, pitch: 0 }, 0, 0, 1);
assert.ok(pRight.sx > p0.sx, "dragging right (decreasing yaw) must move front face right");

// 6. formatNetSlot collapses empty probes to hole labels and preserves probe text
assert.deepEqual(formatNetSlot("{!  !}", true, "?2"), { display: "?2", isHoleStyle: true });
assert.deepEqual(formatNetSlot("{! p m !}", true, "?2"), { display: "{! p m !}", isHoleStyle: true });
assert.deepEqual(formatNetSlot("x", false, null), { display: "x", isHoleStyle: false });

console.log("ALL 6 CUBICAL VIEW UNIT TESTS PASSED!");
