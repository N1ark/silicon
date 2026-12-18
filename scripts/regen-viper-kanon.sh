#!/usr/bin/env bash
set -euo pipefail

# Regenerates Silicon's Kanon-compiled Scala rules (from lang.knl: bool, int,
# viper_ext, seq) and, when --lean is passed, the Lean 4 verification files for
# seq.knl + seq.kn.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SILICON_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
KANON_BIN="${KANON_BIN:-/home/opale/solver-paper/worktrees/kanon/_build/default/src/main.exe}"

if [[ "${1:-}" == "--lean" ]]; then
  shift
  exec "$KANON_BIN" lean \
    "$@" \
    "$SILICON_DIR/kanon/lean" \
    "$SILICON_DIR/kanon/seq.knl" \
    "$SILICON_DIR/kanon/seq.kn"
fi

exec "$KANON_BIN" scala \
  --group-map="$SILICON_DIR/kanon/groups.map" \
  --disable-group=NON_HOST_SAFE \
  "$@" \
  "$SILICON_DIR/src/main/scala/state/kanon" \
  "$SILICON_DIR/kanon/lang.knl"
