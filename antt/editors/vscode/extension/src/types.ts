export interface LspPosition {
  line: number;
  character: number;
}

export interface LspRange {
  start: LspPosition;
  end: LspPosition;
}

export interface LspLocation {
  uri: string;
  range: LspRange;
}

export interface LspTextEdit {
  range: LspRange;
  newText: string;
}

export interface ShownName {
  start: number;
  end: number;
  kind: string;
  signature: string | null;
  location: LspLocation | null;
  builtin: string | null;
}

export interface ShownText {
  glued: string;
  normal?: string | null;
}

export interface ContextEntry {
  name: string;
  kind: string;
  type: ShownText | null;
  value: ShownText | null;
  in_scope: boolean;
  note: string | null;
}

export interface BoundaryFace {
  face: string;
  term: ShownText | null;
  call?: ShownText | null;
  lines?: string[];
  unfilledHole?: { label: string; range: LspRange } | null;
}

export interface ProbeInfo {
  fits: boolean;
  error: string | null;
  unchecked?: string;
}

export interface GoalRaw {
  id: string;
  name: string | null;
  context: ContextEntry[];
  opened?: ContextEntry[];
  opened_left_out?: number;
  unfolding?: string[];
  cofibration: string | null;
  goal: ShownText | null;
  boundary: BoundaryFace[];
  probe: ProbeInfo | null;
  unreachable: string | null;
  normal_note: string | null;
  computed: string | null;
  by_shape?: {
    lines: string[];
    whole: boolean;
  };
  waiting?: Array<{ text: string; site?: { range?: LspRange } }>;
  decides?: Array<{ id: string; origin?: { describe?: string } }>;
}

export interface GoalInteractive {
  goalGlued: ShownName[];
  goalNormal: ShownName[];
  computed: ShownName[];
  context: Array<{ type: ShownName[]; value: ShownName[] }>;
  boundary: ShownName[][];
}

export interface HcomNetCap {
  text: string;
  isHole: boolean;
  holeLabel: string | null;
  isActive: boolean;
  range: LspRange;
}

export interface HcomNetTube {
  face: string;
  dim: string | null;
  val: number | null;
  binder: string | null;
  body: string;
  isHole: boolean;
  holeLabel: string | null;
  isActive: boolean;
  range: LspRange;
}

export interface HcomNetTarget {
  face: string;
  dim: string | null;
  val: number | null;
  term: string;
  names: ShownName[];
  unfilledHole?: { label: string; range: LspRange } | null;
}

export interface HcomNet {
  key: string;
  role: "cap" | "tube";
  activeFace: string | null;
  from: string;
  to: string;
  tubeVar: string | null;
  dims: string[];
  cap: HcomNetCap;
  tubes: HcomNetTube[];
  targets: HcomNetTarget[];
}

export interface GoalItem {
  index: number;
  id: string;
  name: string | null;
  range: LspRange;
  isActive: boolean;
  holeText: string;
  isProbe: boolean;
  splittableVars: string[];
  goal: GoalRaw;
  interactive: GoalInteractive;
  hcomNet?: HcomNet | null;
}

export interface CursorInfo {
  range: LspRange;
  declared: string;
  instantiated: string | null;
  computedType: string | null;
  context: string | null;
  declaredNames: ShownName[];
  instantiatedNames: ShownName[];
}

export interface DiagnosticItem {
  range: LspRange;
  severity: number;
  source?: string;
  code?: string;
  message: string;
}

export interface AnttStateResponse {
  uri: string;
  showImplicits: boolean;
  activeGoalIndex: number | null;
  goals: GoalItem[];
  cursorInfo: CursorInfo | null;
  diagnostics: DiagnosticItem[];
}

export interface EditResponse {
  ok: boolean;
  edit?: LspTextEdit;
  error?: string;
}

export interface EditsResponse {
  ok: boolean;
  edits?: LspTextEdit[];
  error?: string;
}

export interface HelperResponse {
  ok: boolean;
  signature?: string;
  call?: string;
  holeRange?: LspRange | null;
  insertPosition?: LspPosition;
  error?: string;
}

export interface NormalFormResponse {
  ok: boolean;
  text?: string;
  proofsLeft?: boolean;
  cut?: boolean;
  ofRange?: LspRange | null;
  error?: string;
}

export interface SliceFaceResult {
  idx: number;
  term: string;
  names: ShownName[];
  evaluated: boolean;
}

export interface SliceResponse {
  ok: boolean;
  results?: SliceFaceResult[];
  error?: string;
}

export interface ConstraintsResponse {
  ok: boolean;
  solved?: Array<{ range: LspRange; term: string }>;
  waiting?: Array<{
    range: LspRange;
    text: string;
    lhs: string;
    rhs: string;
    under: string | null;
  }>;
  blanks?: Array<{ range: LspRange; id: string }>;
  error?: string;
}
