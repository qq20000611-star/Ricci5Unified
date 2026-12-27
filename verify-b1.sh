#!/bin/sh
# Verify the complete B1 import closure and report the public statement.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build Ricci5.KummerB1GluingExample
lake env lean AuditB1.lean
