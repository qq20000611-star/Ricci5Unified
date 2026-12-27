#!/bin/sh
# Verify the B2/B3 import closure and public statements.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build Ricci5.KummerB23
lake env lean AuditB23.lean
