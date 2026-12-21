import * as vscode from "vscode";
import * as fs from "fs";
import * as path from "path";
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
} from "vscode-languageclient/node";
import type { AnttStateResponse, LspRange, LspTextEdit } from "./types";
import { advancePosition, insideHolePosition, rewriteQuestionHoles } from "./holes";
import type { AnttInfoView } from "./infoview";

export function toVsRange(r: LspRange): vscode.Range {
  return new vscode.Range(r.start.line, r.start.character, r.end.line, r.end.character);
}

export function useAgdaHoles(): boolean {
  return vscode.workspace.getConfiguration("antt").get<string>("holes.style", "agda") === "agda";
}

export function shouldAutoOpenInfoView(): boolean {
  return vscode.workspace.getConfiguration("antt").get<boolean>("infoview.autoOpen", true);
}

export async function focusAtPosition(
  uri: vscode.Uri,
  pos: vscode.Position,
  revealRange?: vscode.Range
): Promise<void> {
  const existing = vscode.window.visibleTextEditors.find(
    (e) => e.document.uri.toString() === uri.toString()
  );
  const doc = existing?.document ?? (await vscode.workspace.openTextDocument(uri));
  const editor = await vscode.window.showTextDocument(doc, {
    viewColumn: existing?.viewColumn ?? vscode.ViewColumn.One,
    preserveFocus: false,
  });
  editor.selection = new vscode.Selection(pos, pos);
  editor.revealRange(
    revealRange ?? new vscode.Range(pos, pos),
    vscode.TextEditorRevealType.InCenterIfOutsideViewport
  );
}

export async function jumpToRange(uri: vscode.Uri, range: LspRange): Promise<void> {
  const doc = await vscode.workspace.openTextDocument(uri);
  const vsRange = toVsRange(range);
  const cursor = insideHolePosition(doc, vsRange);
  await focusAtPosition(uri, cursor, vsRange);
}

interface ResolvedServer {
  command: string;
  args: string[];
}

function resolveServerCommand(context: vscode.ExtensionContext): ResolvedServer {
  const configured = vscode.workspace.getConfiguration("antt").get<string>("serverPath", "").trim();
  if (configured) {
    return {
      command: configured,
      args: ["lsp"],
    };
  }
  let extRealPath = context.extensionPath;
  try {
    extRealPath = fs.realpathSync(context.extensionPath);
  } catch {
    // keep extensionPath
  }
  const binName = process.platform === "win32" ? "antt.exe" : "antt";
  const anttRoot = path.resolve(extRealPath, "..", "..", "..");
  const candidates = [
    path.join(extRealPath, "bin", binName),
    path.join(anttRoot, "target", "release", binName),
    path.join(anttRoot, "target", "debug", binName),
  ];
  for (const c of candidates) {
    if (fs.existsSync(c)) {
      return { command: c, args: ["lsp"] };
    }
  }
  return { command: binName, args: ["lsp"] };
}

/**
 * Encapsulates the AnTT LSP client, debounced/coalesced state refresh loop,
 * hole decorations, and status bar indicator.
 */
export class AnttSession implements vscode.Disposable {
  private client: LanguageClient | undefined;
  private supportsExtendedRpc = true;
  private refreshTimer: NodeJS.Timeout | undefined;
  private refreshInFlight = false;
  private refreshQueued = false;
  private refreshQueuedForce = false;
  private refreshSeq = 0;
  private lastEditAt = 0;
  private lastSelectionAt = 0;
  private lastEditorUri: string | undefined;

  private readonly statusBar: vscode.StatusBarItem;
  private readonly holeDecoration: vscode.TextEditorDecorationType;
  private readonly activeHoleDecoration: vscode.TextEditorDecorationType;
  private infoView: AnttInfoView | undefined;

  constructor(private readonly context: vscode.ExtensionContext) {
    this.statusBar = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 100);
    this.statusBar.command = "antt.toggleInfoView";
    this.statusBar.text = "$(beaker) AnTT";
    this.statusBar.tooltip = "Toggle AnTT InfoView";

    this.holeDecoration = vscode.window.createTextEditorDecorationType({
      backgroundColor: "rgba(220, 220, 170, 0.14)",
      border: "1px solid rgba(220, 220, 170, 0.45)",
      borderRadius: "3px",
    });

    this.activeHoleDecoration = vscode.window.createTextEditorDecorationType({
      backgroundColor: "rgba(78, 161, 255, 0.20)",
      border: "1px solid rgba(78, 161, 255, 0.85)",
      borderRadius: "3px",
    });
  }

  public attachInfoView(infoView: AnttInfoView): void {
    this.infoView = infoView;
  }

  public getInfoView(): AnttInfoView | undefined {
    return this.infoView;
  }

  public isExtendedSupported(): boolean {
    return Boolean(this.client && this.supportsExtendedRpc);
  }

  public async start(): Promise<void> {
    const resolved = resolveServerCommand(this.context);
    this.supportsExtendedRpc = true;

    const serverOptions: ServerOptions = {
      command: resolved.command,
      args: resolved.args,
    };
    const clientOptions: LanguageClientOptions = {
      documentSelector: [{ scheme: "file", language: "antt" }],
      outputChannelName: "AnTT Language Server",
    };

    this.client = new LanguageClient("antt", "AnTT Language Server", serverOptions, clientOptions);
    try {
      await this.client.start();
    } catch (err) {
      vscode.window.showErrorMessage(
        `Failed to start AnTT server (${resolved.command}): ${String(err)}. Build \`antt\` with \`cargo build -p antt\` or configure \`antt.serverPath\`.`
      );
      this.client = undefined;
    }
  }

  public async restart(): Promise<void> {
    await this.stop();
    await this.start();
    await this.refreshActiveEditor(true);
  }

  public async stop(): Promise<void> {
    if (this.refreshTimer) {
      clearTimeout(this.refreshTimer);
      this.refreshTimer = undefined;
    }
    await this.client?.stop();
    this.client = undefined;
  }

  public dispose(): void {
    if (this.refreshTimer) {
      clearTimeout(this.refreshTimer);
      this.refreshTimer = undefined;
    }
    this.statusBar.dispose();
    this.holeDecoration.dispose();
    this.activeHoleDecoration.dispose();
  }

  /**
   * Send a custom `$/antt/*` request, handling missing-method fallback and errors cleanly.
   */
  public async request<T>(
    method: string,
    params: unknown,
    opts?: { silent?: boolean }
  ): Promise<T | null> {
    if (!this.client || !this.supportsExtendedRpc) {
      return null;
    }
    try {
      return await this.client.sendRequest<T>(method, params);
    } catch (err) {
      const msg = String(err);
      if (msg.includes("-32601")) {
        this.supportsExtendedRpc = false;
      } else if (!opts?.silent) {
        vscode.window.showWarningMessage(`AnTT (${method}): ${msg}`);
      }
      return null;
    }
  }

  public async requestState(uri: vscode.Uri, pos: vscode.Position): Promise<AnttStateResponse | null> {
    return this.request<AnttStateResponse>(
      "$/antt/state",
      {
        textDocument: { uri: uri.toString() },
        position: { line: pos.line, character: pos.character },
      },
      { silent: true }
    );
  }

  public noteDocumentChanged(): void {
    this.lastEditAt = Date.now();
    this.scheduleRefresh(35);
  }

  public noteSelectionChanged(): void {
    const now = Date.now();
    // Skip duplicate selection event fired synchronously by a keystroke —
    // the document-change timer already covers it.
    if (now - this.lastEditAt < 45) {
      return;
    }
    const rapid = now - this.lastSelectionAt < 25;
    this.lastSelectionAt = now;
    this.scheduleRefresh(rapid ? 12 : 0);
  }

  public updateStatusBarVisibility(editor: vscode.TextEditor | undefined): void {
    if (editor && editor.document.languageId === "antt") {
      this.statusBar.show();
    } else {
      this.statusBar.hide();
    }
  }

  public scheduleRefresh(delayMs: number, force = false): void {
    if (this.refreshTimer) {
      clearTimeout(this.refreshTimer);
      this.refreshTimer = undefined;
    }
    if (delayMs <= 0) {
      void this.refreshActiveEditor(force);
      return;
    }
    this.refreshTimer = setTimeout(() => {
      this.refreshTimer = undefined;
      void this.refreshActiveEditor(force);
    }, delayMs);
  }

  private resolveAnttEditor(): vscode.TextEditor | undefined {
    const active = vscode.window.activeTextEditor;
    if (active && active.document.languageId === "antt") {
      this.lastEditorUri = active.document.uri.toString();
      return active;
    }
    if (this.lastEditorUri) {
      const match = vscode.window.visibleTextEditors.find(
        (e) => e.document.languageId === "antt" && e.document.uri.toString() === this.lastEditorUri
      );
      if (match) return match;
    }
    return vscode.window.visibleTextEditors.find((e) => e.document.languageId === "antt");
  }

  public async refreshActiveEditor(force: boolean): Promise<void> {
    const editor = this.resolveAnttEditor();
    if (!editor || !this.isExtendedSupported()) {
      return;
    }
    if (this.refreshInFlight) {
      this.refreshQueued = true;
      this.refreshQueuedForce = this.refreshQueuedForce || force;
      return;
    }
    this.refreshInFlight = true;
    const seq = ++this.refreshSeq;
    const uri = editor.document.uri;
    const pos = editor.selection.active;
    try {
      const state = await this.requestState(uri, pos);
      if (state && seq === this.refreshSeq) {
        const currentEditor = this.resolveAnttEditor();
        if (currentEditor && currentEditor.document.uri.toString() === uri.toString()) {
          this.updateDecorations(currentEditor, state);
        }
        this.updateStatusBar(state);
        this.infoView?.updateState(state, force);
      }
    } finally {
      this.refreshInFlight = false;
      if (this.refreshQueued) {
        const nextForce = this.refreshQueuedForce;
        this.refreshQueued = false;
        this.refreshQueuedForce = false;
        void this.refreshActiveEditor(nextForce);
      }
    }
  }

  public async applyHoleEdit(uri: vscode.Uri, edit: LspTextEdit): Promise<void> {
    let newText = edit.newText;
    let innerOffset: number | null = null;
    if (useAgdaHoles()) {
      const rewritten = rewriteQuestionHoles(edit.newText);
      newText = rewritten.text;
      innerOffset = rewritten.firstHoleInnerOffset;
    }
    const wsEdit = new vscode.WorkspaceEdit();
    wsEdit.replace(uri, toVsRange(edit.range), newText);
    await vscode.workspace.applyEdit(wsEdit);
    if (innerOffset !== null) {
      const start = new vscode.Position(edit.range.start.line, edit.range.start.character);
      await focusAtPosition(uri, advancePosition(start, newText.slice(0, innerOffset)));
    }
    this.scheduleRefresh(15);
  }

  public async applyTextEdits(uri: vscode.Uri, edits: LspTextEdit[]): Promise<void> {
    const wsEdit = new vscode.WorkspaceEdit();
    for (const e of edits) {
      wsEdit.replace(uri, toVsRange(e.range), e.newText);
    }
    await vscode.workspace.applyEdit(wsEdit);
    this.scheduleRefresh(15);
  }

  private updateDecorations(editor: vscode.TextEditor, state: AnttStateResponse): void {
    const inactive: vscode.Range[] = [];
    const active: vscode.Range[] = [];
    for (const g of state.goals) {
      const r = toVsRange(g.range);
      if (g.isActive) {
        active.push(r);
      } else {
        inactive.push(r);
      }
    }
    editor.setDecorations(this.holeDecoration, inactive);
    editor.setDecorations(this.activeHoleDecoration, active);
  }

  private updateStatusBar(state: AnttStateResponse): void {
    const n = state.goals.length;
    const errs = state.diagnostics.filter((d) => d.severity === 1).length;
    if (errs > 0) {
      this.statusBar.text = `$(error) AnTT: ${errs} err, ${n} goal${n === 1 ? "" : "s"}`;
    } else if (n === 0) {
      this.statusBar.text = "$(check) AnTT: 0 goals";
    } else {
      this.statusBar.text = `$(target) AnTT: ${n} goal${n === 1 ? "" : "s"}`;
    }
  }
}
