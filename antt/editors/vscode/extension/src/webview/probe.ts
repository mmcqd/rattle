import type { ProbeInfo } from "../types";

export function probeFeedback(probe: ProbeInfo) {
  if (!probe.fits) {
    return { kind: "err", label: "Probe Refused", text: probe.error || "Probe does not fit." };
  }
  // AnTT sets `fits` when it has found no conflict so far. A sibling hole can still
  // block the comparison with a required face.
  if (probe.unchecked != null) {
    return { kind: "pending", label: "Probe Partially Checked", text: probe.unchecked };
  }
  return {
    kind: "ok",
    label: "Probe Fits ✓",
    text: "Term fits the goal — click Refine (C-c C-r) to commit.",
  };
}
