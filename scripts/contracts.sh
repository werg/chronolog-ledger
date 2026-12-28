#!/usr/bin/env bash
# contracts.sh [build] [prove]: builds the contracts of crates/contracts and crates/examples as WebAssembly, and checks the proofs about them.
#
# A proof is about the Rust itself: Charon and Aeneas turn each base with a `proof/` into Lean, and that is what the theorems speak of. For this
#   AENEAS   is a folder with the programs `charon` and `aeneas`
#   AENEAS_LEAN   is its Lean library, built, with the packages that needs (backends/lean)
# Lean's hints on style are off. A hole, a function left out, an axiom beyond Lean's three, a warning or an error makes it fail. So does a missing tool.
set -euo pipefail
here=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)/crates
export PATH=$HOME/.cargo/bin:$PATH
prove() { # prove contracts/NAME or examples/NAME: writes what it finds to its own folder, and fails with the reason
  local at=$here/$1 name top; name=$(sed -nE 's/^name *= *"([^"]+)"/\1/p' "$at/Cargo.toml" | head -n 1); local dir=$here/target/proofs/$name; top=$(sed -E 's/(^|_)(.)/\U\2/g' <<< "$name")
  rm -rf "$dir"; mkdir -p "$dir"; cp -rL "$at/src" "$at/Cargo.toml" "$at"/proof/*.lean "$dir/"; echo '[workspace]' >> "$dir/Cargo.toml"
  cd "$dir"
  { CARGO_TARGET_DIR=$dir/target PATH=$AENEAS:$PATH charon cargo --preset=aeneas -- --target wasm32-unknown-unknown && "$AENEAS/aeneas" -backend lean ./*.llbc -dest .; } > translate.out 2>&1 || { tail -n 20 translate.out; return 1; }
  if grep -qi 'could not translate' translate.out || grep -qE 'sorry|^axiom' "$top.lean"; then echo "$name: not all of it was translated"; return 1; fi
  local lib=$AENEAS_LEAN/.lake lean; lean=$(ls -d "$HOME"/.elan/toolchains/*"$(sed 's/.*://' "$AENEAS_LEAN/lean-toolchain")")/bin/lean
  export LEAN_PATH; LEAN_PATH=$dir:$lib/build/lib/lean$(printf ':%s' "$lib"/packages/*/.lake/build/lib/lean)
  "$lean" -M 6000 -o "$top.olean" "$top.lean" > made.out 2>&1 || { cat made.out; return 1; }
  # Each after those it imports
  local left found f; left=$(cd "$at/proof" && ls -- *.lean | sed 's/\.lean$//')
  while [ -n "$left" ]; do found=
    for f in $left; do
      if grep -h '^import' "$f.lean" | sed 's/import //' | grep -qxF "$left"; then continue; fi
      found=$f; "$lean" -M 6000 -Dweak.linter.all=false -o "$f.olean" "$f.lean" > "$f.out" 2>&1 || { cat "$f.out"; return 1; }
      if grep -qE 'warning|sorry' "$f.out"; then cat "$f.out"; return 1; fi
      if grep 'depends on axioms' "$f.out" | sed 's/.*\[//; s/\]//; s/propext\|Classical.choice\|Quot.sound\|,\| //g' | grep -q .; then echo "$f: an axiom of its own"; return 1; fi
      left=$(grep -vxF "$f" <<< "$left" || true); break
    done
    [ -n "$found" ] || { echo "$name: its files import each other"; return 1; }
  done
  local n; n=$(cat -- *.out | grep -c 'depends on axioms\|does not depend' || true); [ "$n" -gt 0 ] || { echo "$name: names no theorem"; return 1; }
  echo "$name: $n theorems"
}
for what in "${@:-build}"; do case $what in
  build) "$here/build.sh" contracts ;;
  prove) : "${AENEAS:?the folder of charon and aeneas}" "${AENEAS_LEAN:?their Lean library}"; bad=0; n=0
    # Lean takes 1 to 3 GB for each, so there are no more at a time than there is free memory for
    lanes=$(awk '/^MemAvailable/ { print int($2 / 3000000) }' /proc/meminfo 2>/dev/null || echo 4); [ "${lanes:-0}" -ge 1 ] || lanes=1
    for p in "$here"/book/strike/proof "$here"/{contracts,examples}/*/proof; do
      [ -d "$p" ] || continue
      [ $n -lt "$lanes" ] || { wait -n || bad=1; n=$((n - 1)); }
      p=${p%/proof}; (prove "${p#"$here"/}") & n=$((n + 1))
    done
    while [ $n -gt 0 ]; do wait -n || bad=1; n=$((n - 1)); done; [ $bad = 0 ] ;;
  *) echo "contracts.sh: no $what"; exit 1 ;;
esac; done
