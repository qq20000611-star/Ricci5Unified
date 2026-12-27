#!/bin/sh
# Verify the axial chapters, their import closure and seven client applications.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build Ricci5.KummerAxialHeat
lake env lean AuditAxial.lean
