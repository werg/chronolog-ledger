#!/bin/bash
# out/Ui.export: the functions that have versions of a browser's (`QUICK` in packages/ui/src/translate.ts), for the test that compares them
set -euo pipefail
exec "$(dirname "$0")/export.sh" Ui Ui.sorted Ui.holds Ui.upTo List.length List.map List.find? List.all List.any List.foldr List.foldl List.filter List.filterMap List.append List.flatten \
  List.reverse List.elem Nat.ble Nat.add Nat.decEq instBEqOfDecidableEq instDecidableEqNat Option Bool String
