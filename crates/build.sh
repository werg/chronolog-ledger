#!/usr/bin/env bash
# build.sh rules | contracts: builds the ledger's rules, its money book and what the suites need,
# or all contracts, the examples' among them, and `obedient`, into target/wasm32-unknown-unknown/{release,contract}.
# A module's hash is its name in a log, so nothing of this machine may stand in it.
set -euo pipefail
cd "$(dirname "$(readlink -f "$0")")"
export PATH=$HOME/.cargo/bin:$PATH
wasm=wasm32-unknown-unknown
export RUSTC_WRAPPER=$PWD/one-host.sh
packages=$(cargo metadata --format-version 1 --filter-platform $wasm | grep -o '"manifest_path":"[^"]*"' | sed 's/.*:"//; s/\/Cargo.toml"$//' | sort -u)
flags=$(while read -r dir; do printf "'--remap-path-prefix=%s=%s'," "$dir" "$(basename "$dir")"; done <<< "$packages")
# Each call begins with a memory that is written anew (crates/door), so there is no more stack in it than is needed. Below it lies nothing: what needs more ends there
stack="'-Clink-arg=-zstack-size=131072'"
case ${1:?rules or contracts} in
  # What Chronolog's sandbox admits: no SIMD, and a memory with a maximum
  rules)
    flags+="'-Ctarget-feature=-simd128',$stack,'-Clink-arg=--max-memory=268435456'"
    what=(--profile release -p rules-module -p book-module -p rules-worlds -p rules-writer)
    ;;
  contracts)
    flags+="'-Ctarget-feature=-simd128',$stack,'-Clink-arg=--max-memory=16777216'"
    what=(--profile contract $(printf -- '-p %s ' $(basename -a contracts/* examples/*) -p obedient))
    ;;
  *) echo "build.sh: no $1" >&2; exit 1 ;;
esac
exec cargo build --quiet --target $wasm --config "target.$wasm.rustflags=[$flags]" "${what[@]}"
