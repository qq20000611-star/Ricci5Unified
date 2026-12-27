#!/bin/sh
# Compile the target with library imports only, then check it against the constructed solution.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build Ricci5.KummerClosure
lake env sh -eu -c '
  dir="$PWD/.lake/build/intrinsic-check"
  mkdir -p "$dir"
  lean -o "$dir/AuditStatement.olean" AuditStatement.lean
  export LEAN_PATH="$dir:$LEAN_PATH"
  lean -o "$dir/AuditIntrinsic.olean" AuditIntrinsic.lean
  leanchecker -v AuditStatement AuditIntrinsic
'
