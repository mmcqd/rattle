import type { AnttStateResponse, LspLocation, LspPosition, SliceFaceResult } from "./types";

export type InfoViewAction =
  | "openHole"
  | "refine"
  | "auto"
  | "solve"
  | "split"
  | "splitPrompt"
  | "helper"
  | "introHcom"
  | "normalForm"
  | "constraints";

/** Messages sent from the InfoView webview to the VS Code extension host. */
export type WebviewToHostMessage =
  | { type: "ready" }
  | { type: "setPinned"; pinned: boolean }
  | { type: "toggleImplicits" }
  | { type: "jumpTo"; location: LspLocation }
  | {
      type: "action";
      action: InfoViewAction;
      uri: string;
      position: LspPosition;
      variable?: string;
    }
  | {
      type: "normalizeGoal";
      uri: string;
      position: LspPosition;
      goalKey: string;
      expression: string;
      abstractDefinitions: boolean;
    }
  | {
      type: "sliceFaces";
      uri: string;
      position: LspPosition;
      goalId?: string;
      sliceKey: string;
      pins: Record<string, 0 | 1>;
    };

/** Messages sent from the VS Code extension host to the InfoView webview. */
export type HostToWebviewMessage =
  | { type: "state"; state: AnttStateResponse | null; force: boolean }
  | { type: "extra"; title: string; body: string }
  | {
      type: "goalNormalized";
      goalKey: string;
      text: string | null;
      abstractDefinitions: boolean;
      note: string | null;
    }
  | { type: "sliceResult"; sliceKey: string; results: SliceFaceResult[] }
  | { type: "cycleGoalNormal" };
