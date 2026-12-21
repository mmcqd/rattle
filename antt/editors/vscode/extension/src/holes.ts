import * as vscode from "vscode";

const DELIM_RE = /[\s(),;{}\[\]«»⦃⦄]/;

/**
 * Advance a VS Code Position by inserting/traversing `text` (CRLF-safe).
 */
export function advancePosition(start: vscode.Position, text: string): vscode.Position {
  const lines = text.split("\n");
  if (lines.length === 1) {
    return new vscode.Position(start.line, start.character + lines[0].length);
  }
  return new vscode.Position(start.line + lines.length - 1, lines[lines.length - 1].length);
}

/**
 * Given a hole range (or any range), return the ideal cursor position:
 * - For `{!  !}` or `{! !}` (empty probe): inside `{! | !}` ready to type
 * - For `{! e !}` (non-empty probe): right after `e` inside `{! e| !}`
 * - For `?`, `?name`, or regular identifiers: `range.start`
 */
export function insideHolePosition(doc: vscode.TextDocument, range: vscode.Range): vscode.Position {
  const text = doc.getText(range);
  if (text.startsWith("{!") && text.endsWith("!}") && text.length >= 4) {
    const inner = text.slice(2, -2);
    if (inner.trim().length === 0) {
      const offset = inner.length >= 1 ? 3 : 2;
      return advancePosition(range.start, text.slice(0, offset));
    }
    const endTrim = inner.trimEnd().length;
    return advancePosition(range.start, text.slice(0, 2 + endTrim));
  }
  return range.start;
}

/**
 * Rewrite standalone bare `?` hole tokens in generated AnTT snippets (from Refine / Split)
 * into editable Agda-style `{!  !}` holes, skipping comments, strings, and existing probes.
 * Returns the rewritten text and the character offset of the cursor slot inside the first hole.
 */
export function rewriteQuestionHoles(text: string): {
  text: string;
  firstHoleInnerOffset: number | null;
} {
  let out = "";
  let firstHoleInnerOffset: number | null = null;
  let i = 0;
  let blockCommentDepth = 0;
  let probeDepth = 0;

  while (i < text.length) {
    const ch = text[i];
    const next = text[i + 1];

    if (blockCommentDepth > 0) {
      if (ch === "{" && next === "-") {
        blockCommentDepth++;
        out += "{-";
        i += 2;
      } else if (ch === "-" && next === "}") {
        blockCommentDepth--;
        out += "-}";
        i += 2;
      } else {
        out += ch;
        i++;
      }
      continue;
    }

    if (ch === "{" && next === "-") {
      blockCommentDepth = 1;
      out += "{-";
      i += 2;
      continue;
    }

    if (ch === "-" && next === "-") {
      const nl = text.indexOf("\n", i);
      if (nl === -1) {
        out += text.slice(i);
        break;
      }
      out += text.slice(i, nl + 1);
      i = nl + 1;
      continue;
    }

    if (ch === '"') {
      out += ch;
      i++;
      while (i < text.length) {
        out += text[i];
        if (text[i] === "\\" && i + 1 < text.length) {
          i++;
          out += text[i];
        } else if (text[i] === '"') {
          i++;
          break;
        }
        i++;
      }
      continue;
    }

    if (ch === "{" && next === "!") {
      if (probeDepth === 0 && firstHoleInnerOffset === null) {
        firstHoleInnerOffset = out.length + (text[i + 2] === " " ? 3 : 2);
      }
      probeDepth++;
      out += "{!";
      i += 2;
      continue;
    }
    if (probeDepth > 0 && ch === "!" && next === "}") {
      probeDepth--;
      out += "!}";
      i += 2;
      continue;
    }

    if (probeDepth === 0 && ch === "?") {
      const prevOk = i === 0 || DELIM_RE.test(text[i - 1]);
      const nextOk = i + 1 === text.length || DELIM_RE.test(text[i + 1]);
      if (prevOk && nextOk) {
        if (firstHoleInnerOffset === null) {
          firstHoleInnerOffset = out.length + 3; // `{! | !}`
        }
        out += "{!  !}";
        i++;
        continue;
      }
    }

    out += ch;
    i++;
  }

  return { text: out, firstHoleInnerOffset };
}
