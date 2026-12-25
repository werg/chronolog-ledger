#!/bin/bash
# What a proof checker reads and what an app is made of, in one file each: out/<Module>.export
#   run/export.sh Board Board.app Board.from_gesture_to_log Board.in_order
set -euo pipefail
cd "$(dirname "$0")/.."; mkdir -p out
module=$1; shift
lake build --wfail "$module"
mapfile -t names < <(lake env lean --run run/Names.lean "$module")
lake env leanexport "$module" -- "$@" "${names[@]}" > "out/$module.export"
