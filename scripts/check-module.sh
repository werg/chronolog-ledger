#!/usr/bin/env bash
# check-module.sh [--pin]: builds the rules, the money book and the contracts twice, from clean copies at two places, and requires both times those that
# crates/modules.sha256 names. A log runs a program by the hash of its module, so whoever has this source can tell what it is.
# --pin: writes the hashes there, after a change.
set -euo pipefail
# (the list has the same order on every computer, whatever its language)
export LC_ALL=C
crates=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)/crates
pins=$crates/modules.sha256
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
# Ensure the pinned rust-toolchain.toml is installed before forking parallel builds (avoids rustup download races on fresh CI runners).
(cd "$crates" && PATH="$HOME/.cargo/bin:$PATH" rustc --version >/dev/null)
make() { # make PLACE: prints the hashes of the modules built there
  local at=$work/$1
  mkdir -p "$at"; (cd "$crates" && tar chf - --exclude=target .) | tar xf - -C "$at"
  export CARGO_TARGET_DIR=$at/target
  nice -n 10 "$at/build.sh" rules; nice -n 10 "$at/build.sh" contracts
  cd "$at/target/wasm32-unknown-unknown"; sha256sum release/{rules,book}_module.wasm contract/*.wasm
}
(make one > "$work/1") & first=$!
(make somewhere/deeper > "$work/2"); wait $first
diff "$work/1" "$work/2" || { echo "FAIL: a module depends on where it is built" >&2; exit 1; }
[ "${1:-}" != --pin ] || cp "$work/1" "$pins"
diff "$pins" "$work/1" || { echo "FAIL: other modules are pinned (--pin after a change of a program)" >&2; exit 1; }
echo "OK: reproducible and pinned: $(wc -l < "$pins") modules, the rules $(grep rules_module "$pins" | cut -c1-64), the book $(grep book_module "$pins" | cut -c1-64)"
