#!/bin/sh
# Build the single public entry and fail on any missing module or untrusted axiom.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake build
lake env lean Audit.lean
