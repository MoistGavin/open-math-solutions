#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
transcript="$(mktemp)"
trap 'rm -f "$transcript"' EXIT
lake env lean -DwarningAsError=true Audit.lean | tee "$transcript"
python3 checks/audit.py < "$transcript"
# Replay one module at a time to avoid keeping many Mathlib environments in memory.
lake env bash -eu -c '
  for source in lean/*.lean; do
    module="${source##*/}"
    leanchecker -v "${module%.lean}"
  done
'
