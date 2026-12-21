import * as vscode from "vscode";
import { AnttSession, shouldAutoOpenInfoView } from "./client";
import { AnttInfoView } from "./infoview";
import {
  dispatchAction,
  registerCommands,
  runNormalizeGoal,
  runSliceFaces,
  runToggleImplicits,
} from "./commands";
import { registerUnicodeInput } from "./unicode";

let session: AnttSession | undefined;

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  registerUnicodeInput(context);

  const activeSession = new AnttSession(context);
  session = activeSession;
  context.subscriptions.push(activeSession);

  const infoView = new AnttInfoView(context, {
    onAction: async (action, uri, line, character, variable) => {
      await dispatchAction(
        activeSession,
        action,
        vscode.Uri.parse(uri),
        new vscode.Position(line, character),
        variable
      );
    },
    onNormalizeGoal: async (uri, line, character, goalKey, expression, abstractDefinitions) => {
      await runNormalizeGoal(
        activeSession,
        vscode.Uri.parse(uri),
        new vscode.Position(line, character),
        goalKey,
        expression,
        abstractDefinitions
      );
    },
    onSliceFaces: async (uri, line, character, goalId, sliceKey, pins) => {
      await runSliceFaces(
        activeSession,
        vscode.Uri.parse(uri),
        new vscode.Position(line, character),
        goalId,
        sliceKey,
        pins
      );
    },
    onToggleImplicits: () => runToggleImplicits(activeSession),
    onRequestRefresh: () => activeSession.refreshActiveEditor(true),
  });
  activeSession.attachInfoView(infoView);

  await activeSession.start();
  registerCommands(context, activeSession);

  context.subscriptions.push(
    vscode.window.onDidChangeActiveTextEditor((editor) => {
      activeSession.updateStatusBarVisibility(editor);
      if (editor && editor.document.languageId === "antt") {
        if (shouldAutoOpenInfoView() && !infoView.isOpen()) {
          infoView.open(true);
        }
        activeSession.scheduleRefresh(10);
      }
    }),
    vscode.window.onDidChangeTextEditorSelection((ev) => {
      if (ev.textEditor.document.languageId === "antt") {
        activeSession.noteSelectionChanged();
      }
    }),
    vscode.workspace.onDidChangeTextDocument((ev) => {
      if (ev.document.languageId === "antt" && ev.contentChanges.length > 0) {
        activeSession.noteDocumentChanged();
      }
    }),
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (doc.languageId === "antt") {
        activeSession.scheduleRefresh(10);
      }
    })
  );

  const active = vscode.window.activeTextEditor;
  activeSession.updateStatusBarVisibility(active);
  if (active && active.document.languageId === "antt") {
    if (shouldAutoOpenInfoView()) {
      infoView.open(true);
    }
    activeSession.scheduleRefresh(20);
  }
}

export async function deactivate(): Promise<void> {
  await session?.stop();
  session = undefined;
}
