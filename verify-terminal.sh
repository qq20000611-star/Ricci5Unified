#!/bin/sh
# Check both terminal heat sections, their import closure and all client proofs.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build Ricci5.KummerTerminalHeat
lake env lean AuditTerminal.lean
