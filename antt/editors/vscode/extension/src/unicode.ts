import * as vscode from "vscode";
import {
  UNICODE_ABBR_RE,
  UNICODE_MAP,
  UNICODE_PREFIX_RE,
  isInStringOrComment,
} from "./unicodeData";

export { UNICODE_ABBR_RE, UNICODE_MAP, UNICODE_PREFIX_RE, isInStringOrComment } from "./unicodeData";

const SORTED_ENTRIES = Object.entries(UNICODE_MAP).sort((a, b) => a[0].localeCompare(b[0]));

/**
 * Registers both:
 * 1. Backslash completion provider (`\to`, `\mapsto`, `\I`, `\equiv`, ...)
 * 2. Instant Agda-style space-triggered replacement when typing `\abbr ` (configurable)
 */
export function registerUnicodeInput(context: vscode.ExtensionContext): void {
  // 1. Completion provider triggered on `\`
  const completionProvider = vscode.languages.registerCompletionItemProvider(
    { language: "antt" },
    {
      provideCompletionItems(document, position) {
        const cfg = vscode.workspace.getConfiguration("antt");
        if (!cfg.get<boolean>("unicodeInput.enabled", true)) {
          return undefined;
        }
        const linePrefix = document.lineAt(position).text.slice(0, position.character);
        const match = linePrefix.match(UNICODE_PREFIX_RE);
        if (!match) {
          return undefined;
        }
        const typed = match[1];
        const startPos = position.translate(0, -(typed.length + 1));
        const replaceRange = new vscode.Range(startPos, position);

        const items: vscode.CompletionItem[] = [];
        for (const [abbr, sym] of SORTED_ENTRIES) {
          if (
            typed.length > 0 &&
            !abbr.startsWith(typed) &&
            !abbr.toLowerCase().startsWith(typed.toLowerCase())
          ) {
            continue;
          }
          const item = new vscode.CompletionItem(
            { label: `\\${abbr}`, description: sym },
            vscode.CompletionItemKind.Text
          );
          item.insertText = sym;
          item.filterText = `\\${abbr}`;
          item.sortText = abbr.startsWith(typed) ? `0_${abbr}` : `1_${abbr}`;
          item.range = replaceRange;
          item.detail = `AnTT Unicode: ${sym}`;
          items.push(item);
        }
        return items;
      },
    },
    "\\"
  );

  // 2. Instant replace on Space / closing delimiter when an exact `\abbr` sequence was just typed
  let applying = false;
  const changeListener = vscode.workspace.onDidChangeTextDocument(async (event) => {
    if (applying || event.document.languageId !== "antt") {
      return;
    }
    const cfg = vscode.workspace.getConfiguration("antt");
    if (!cfg.get<boolean>("unicodeInput.enabled", true)) {
      return;
    }
    if (event.contentChanges.length !== 1) {
      return;
    }
    const change = event.contentChanges[0];
    if (change.text !== " " && change.text !== ")" && change.text !== "]" && change.text !== "}") {
      return;
    }
    const editor = vscode.window.activeTextEditor;
    if (!editor || editor.document !== event.document) {
      return;
    }
    const line = event.document.lineAt(change.range.start.line).text;
    const endCol = change.range.start.character;
    const before = line.slice(0, endCol);
    const match = before.match(UNICODE_ABBR_RE);
    if (!match) {
      return;
    }
    const abbr = match[1];
    const sym = UNICODE_MAP[abbr];
    if (!sym) {
      return;
    }
    const startCol = endCol - abbr.length - 1;
    if (isInStringOrComment(line, startCol)) {
      return;
    }
    const replaceRange = new vscode.Range(
      change.range.start.line,
      startCol,
      change.range.start.line,
      endCol + (change.text === " " ? 1 : 0)
    );
    const replacement = change.text === " " ? `${sym} ` : sym;
    applying = true;
    try {
      await editor.edit(
        (eb) => {
          eb.replace(replaceRange, replacement);
        },
        { undoStopBefore: false, undoStopAfter: true }
      );
    } finally {
      applying = false;
    }
  });

  context.subscriptions.push(completionProvider, changeListener);
}
