import * as crypto from "crypto";
import * as vscode from "vscode";
import * as path from "path";
import type { AnttStateResponse, SliceFaceResult } from "./types";
import type { HostToWebviewMessage, InfoViewAction, WebviewToHostMessage } from "./protocol";
import { jumpToRange } from "./client";

export interface InfoViewHandlers {
  onAction: (
    action: InfoViewAction,
    uri: string,
    line: number,
    character: number,
    variable?: string
  ) => Promise<void>;
  onNormalizeGoal: (
    uri: string,
    line: number,
    character: number,
    goalKey: string,
    expression: string,
    abstractDefinitions: boolean
  ) => Promise<void>;
  onSliceFaces: (
    uri: string,
    line: number,
    character: number,
    goalId: string | undefined,
    sliceKey: string,
    pins: Record<string, 0 | 1>
  ) => Promise<void>;
  onToggleImplicits: () => Promise<void>;
  onRequestRefresh: () => Promise<void>;
}

export class AnttInfoView {
  private panel: vscode.WebviewPanel | undefined;
  private ready = false;
  private pendingCycleGoalNormal = false;
  private pendingMessages: HostToWebviewMessage[] = [];
  private pinned = false;
  private lastState: AnttStateResponse | null = null;
  private lastStateJson: string | null = null;

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly handlers: InfoViewHandlers
  ) {}

  public isOpen(): boolean {
    return this.panel !== undefined;
  }

  public isPinned(): boolean {
    return this.pinned;
  }

  public getLastState(): AnttStateResponse | null {
    return this.lastState;
  }

  public toggle(): void {
    if (this.panel) {
      this.panel.dispose();
      this.panel = undefined;
      return;
    }
    this.open();
  }

  public open(preserveFocus = true): void {
    if (this.panel) {
      this.panel.reveal(vscode.ViewColumn.Beside, preserveFocus);
      return;
    }
    const mediaRoot = vscode.Uri.file(path.join(this.context.extensionPath, "media"));
    const outRoot = vscode.Uri.file(path.join(this.context.extensionPath, "out"));
    this.panel = vscode.window.createWebviewPanel(
      "anttInfoView",
      "AnTT InfoView",
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus },
      {
        enableScripts: true,
        retainContextWhenHidden: true,
        localResourceRoots: [mediaRoot, outRoot],
      }
    );
    this.panel.webview.html = this.getHtml(this.panel.webview, mediaRoot, outRoot);

    this.panel.onDidDispose(() => {
      this.panel = undefined;
      this.ready = false;
      this.pendingCycleGoalNormal = false;
      this.pendingMessages = [];
      this.lastStateJson = null;
    });

    this.panel.webview.onDidReceiveMessage(async (msg: WebviewToHostMessage) => {
      switch (msg.type) {
        case "ready":
          this.ready = true;
          if (this.lastState) {
            this.lastStateJson = JSON.stringify(this.lastState);
            this.post({ type: "state", state: this.lastState, force: true });
          } else {
            await this.handlers.onRequestRefresh();
          }
          if (this.pendingMessages.length > 0) {
            for (const queued of this.pendingMessages) {
              this.post(queued);
            }
            this.pendingMessages = [];
          }
          if (this.pendingCycleGoalNormal) {
            this.pendingCycleGoalNormal = false;
            this.post({ type: "cycleGoalNormal" });
          }
          break;
        case "setPinned":
          this.pinned = Boolean(msg.pinned);
          if (!this.pinned) {
            await this.handlers.onRequestRefresh();
          }
          break;
        case "toggleImplicits":
          await this.handlers.onToggleImplicits();
          break;
        case "jumpTo":
          if (msg.location?.uri) {
            await jumpToRange(vscode.Uri.parse(msg.location.uri), msg.location.range);
          }
          break;
        case "action":
          await this.handlers.onAction(
            msg.action,
            msg.uri,
            msg.position.line,
            msg.position.character,
            msg.variable
          );
          break;
        case "normalizeGoal":
          await this.handlers.onNormalizeGoal(
            msg.uri,
            msg.position.line,
            msg.position.character,
            msg.goalKey,
            msg.expression,
            Boolean(msg.abstractDefinitions)
          );
          break;
        case "sliceFaces":
          await this.handlers.onSliceFaces(
            msg.uri,
            msg.position.line,
            msg.position.character,
            msg.goalId,
            msg.sliceKey,
            msg.pins || {}
          );
          break;
      }
    });
  }

  public updateState(state: AnttStateResponse | null, force = false): void {
    this.lastState = state;
    if (!this.panel || !this.ready) {
      return;
    }
    if (this.pinned && !force) {
      return;
    }
    const serialized = JSON.stringify(state);
    if (!force && serialized === this.lastStateJson) {
      return;
    }
    this.lastStateJson = serialized;
    this.post({ type: "state", state, force });
  }

  public showExtra(title: string, body: string): void {
    const msg: HostToWebviewMessage = { type: "extra", title, body };
    if (!this.panel) {
      this.pendingMessages.push(msg);
      this.open(true);
      return;
    }
    if (!this.ready) {
      this.pendingMessages.push(msg);
      return;
    }
    this.post(msg);
  }

  public showGoalNormal(
    goalKey: string,
    text: string | null,
    abstractDefinitions: boolean,
    note?: string
  ): void {
    const msg: HostToWebviewMessage = {
      type: "goalNormalized",
      goalKey,
      text,
      abstractDefinitions,
      note: note ?? null,
    };
    if (!this.panel) {
      this.pendingMessages.push(msg);
      this.open(true);
      return;
    }
    if (!this.ready) {
      this.pendingMessages.push(msg);
      return;
    }
    this.post(msg);
  }

  public showSliceResult(sliceKey: string, results: SliceFaceResult[]): void {
    if (!this.panel || !this.ready) return;
    this.post({ type: "sliceResult", sliceKey, results });
  }

  public cycleGoalNormal(): void {
    if (!this.panel) {
      this.pendingCycleGoalNormal = true;
      this.open(true);
      return;
    }
    if (!this.ready) {
      this.pendingCycleGoalNormal = true;
      return;
    }
    this.post({ type: "cycleGoalNormal" });
  }

  private post(message: HostToWebviewMessage): void {
    this.panel?.webview.postMessage(message);
  }

  private getHtml(
    webview: vscode.Webview,
    mediaRoot: vscode.Uri,
    outRoot: vscode.Uri
  ): string {
    const cssUri = webview.asWebviewUri(vscode.Uri.joinPath(mediaRoot, "infoview.css"));
    const jsUri = webview.asWebviewUri(vscode.Uri.joinPath(outRoot, "infoview.js"));
    const nonce = getNonce();

    return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src ${webview.cspSource} 'unsafe-inline'; script-src 'nonce-${nonce}';" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <link rel="stylesheet" href="${cssUri}?v=${nonce}" />
  <title>AnTT InfoView</title>
</head>
<body>
  <div id="root"></div>
  <div id="tooltip"></div>
  <script nonce="${nonce}" src="${jsUri}?v=${nonce}"></script>
</body>
</html>`;
  }
}

function getNonce(): string {
  return crypto.randomBytes(16).toString("base64");
}
