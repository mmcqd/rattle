import assert from "node:assert/strict";
import {
  UNICODE_ABBR_RE,
  UNICODE_MAP,
  UNICODE_PREFIX_RE,
  isInStringOrComment,
} from "../extension/src/unicodeData.ts";

// 1. Every entry in UNICODE_MAP must be matched by both completion and instant-replace regexes.
for (const [abbr, sym] of Object.entries(UNICODE_MAP)) {
  const input = `foo \\${abbr}`;
  const mAbbr = input.match(UNICODE_ABBR_RE);
  assert.ok(mAbbr, `UNICODE_ABBR_RE failed to match \\${abbr} (${sym})`);
  assert.equal(mAbbr[1], abbr, `UNICODE_ABBR_RE captured "${mAbbr[1]}" instead of "${abbr}"`);
  const mPref = input.match(UNICODE_PREFIX_RE);
  assert.ok(mPref, `UNICODE_PREFIX_RE failed to match \\${abbr} (${sym})`);
  assert.equal(mPref[1], abbr, `UNICODE_PREFIX_RE captured "${mPref[1]}" instead of "${abbr}"`);
}

// 2. Specifically check the previously-broken punctuation shortcuts.
for (const abbr of ["{{", "}}", "::", ":=", "~=", "((", "))", "[[", "]]"]) {
  assert.ok(UNICODE_MAP[abbr], `expected ${abbr} in UNICODE_MAP`);
  assert.equal(`x \\${abbr}`.match(UNICODE_ABBR_RE)?.[1], abbr);
}

// 3. String literal and comment detection (including escaped backslashes and quotes).
assert.equal(isInStringOrComment('f "hello \\to', 9), true);
assert.equal(isInStringOrComment('f "hello\\" \\to', 11), true);
assert.equal(isInStringOrComment('f "hello\\\\" \\to', 12), false);
assert.equal(isInStringOrComment('f "a" \\to', 6), false);
assert.equal(isInStringOrComment("-- comment \\to", 11), true);
assert.equal(isInStringOrComment('x = "--" \\to', 9), false);
assert.equal(isInStringOrComment("f : A \\to B", 6), false);

console.log(`ALL UNICODE TESTS PASSED (${Object.keys(UNICODE_MAP).length} abbreviations verified)!`);
