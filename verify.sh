#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
transcript="$(mktemp)"
trap 'rm -f "$transcript"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$transcript"
python3 checks/audit.py < "$transcript"
lake env leanchecker -v PentagonalContent DimerPaths DimerBoard DimerBlocks DiagonalMatchings DimerCoordinates DimerIncidence SquareGrid
