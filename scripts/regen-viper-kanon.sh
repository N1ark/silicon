#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SILICON_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
KANON_BIN="${KANON_BIN:-/home/opale/solver-paper/worktrees/kanon/_build/default/src/main.exe}"

exec "$KANON_BIN" scala \
  --group-map="$SILICON_DIR/kanon/groups.map" \
  --disable-group=NON_HOST_SAFE \
  "$@" \
  "$SILICON_DIR/src/main/scala/state/kanon" \
  "$SILICON_DIR/kanon/lang.knl"
