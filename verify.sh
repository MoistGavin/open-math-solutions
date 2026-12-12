#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v PentagonalContent
