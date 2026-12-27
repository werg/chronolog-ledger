#!/usr/bin/env bash
# build.sh rules | contracts: builds the ledger's module (and the two of the suites), or the contracts, those of the examples and `obedient` of the suites among them, into target/wasm32-unknown-unknown/{release,contract}.
# A module's hash is its name in a log, so nothing of this machine may stand in it: what a panic says of its place starts at the package. Plain `cargo build` gives
# modules of other hashes.
set -euo pipefail
cd "$(dirname "$(readlink -f "$0")")"
export PATH=$HOME/.cargo/bin:$PATH
wasm=wasm32-unknown-unknown
# Cargo names each crate by what `rustc -vV` says, the kind of computer among it, and by those names the compiler puts functions in order. So it is told the same of each.
export RUSTC_WRAPPER=$PWD/one-host.sh
packages=$(cargo metadata --format-version 1 --locked --filter-platform $wasm | grep -o '"manifest_path":"[^"]*"' | sed 's/.*:"//; s/\/Cargo.toml"$//' | sort -u)
flags=$(while read -r dir; do printf "'--remap-path-prefix=%s=%s'," "$dir" "$(basename "$dir")"; done <<< "$packages")
case ${1:?rules or contracts} in
  # What Chronolog's sandbox admits: no SIMD, and a memory with a maximum
  rules) flags+="'-Ctarget-feature=-simd128','-Clink-arg=--max-memory=268435456'"; what=(--profile release -p ledger-module -p ledger-worlds -p ledger-writer) ;;
  contracts) what=(--profile contract $(printf -- '-p %s ' $(basename -a contracts/* examples/*) -p obedient)) ;;
  *) echo "build.sh: no $1" >&2; exit 1 ;;
esac
exec cargo build --quiet --locked --target $wasm --config "target.$wasm.rustflags=[$flags]" "${what[@]}"
