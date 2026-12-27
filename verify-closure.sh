#!/bin/sh
# Verify the construction, expanded endpoint claims and their proof dependencies.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build Ricci5.KummerClosure
lake env lean AuditClosure.lean
