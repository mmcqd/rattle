#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ANTT_ROOT="$(cd "$ROOT/../.." && pwd)"
BUILD_FLAG=""

if [[ "${1:-}" == "--release" ]]; then
  BUILD_FLAG="--release"
elif [[ -n "${1:-}" ]]; then
  echo "Usage: $0 [--release]" >&2
  exit 1
fi

echo "Building antt (with interactive antt lsp)..."
(cd "$ANTT_ROOT" && cargo build $BUILD_FLAG -p antt)

echo "Building VS Code extension..."
(cd "$ROOT/extension" && npm ci && npm run typecheck && npm run build)

echo "Done! Test the server with: node scripts/test-server.mjs"
