#!/usr/bin/env bash
# check-module.sh [--pin]: builds the ledger's module and the contracts twice, from clean copies at two places, and requires both times those that
# crates/modules.sha256 names. A log runs a program by the hash of its module, so whoever has this source can tell what it is.
# --pin: writes the hashes there, after a change.
set -euo pipefail
crates=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)/crates
pins=$crates/modules.sha256
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
# Until Chronolog 0.4.0 the state tree is taken by its path. Cargo names a package outside the workspace by its folder, so here it goes inside
tree=$(sed -n 's/^chronolog-tree = { path = "\(.*\)\/tree" }$/\1/p' "$crates/Cargo.toml")
make() { # make PLACE: prints the hashes of the modules built there
  local at=$work/$1
  mkdir -p "$at"; (cd "$crates" && tar cf - --exclude=target .) | tar xf - -C "$at"
  if [ -n "$tree" ]; then
    mkdir "$at/core"; cp -r "$crates/$tree"/{Cargo.toml,tree,tree-wasm} "$at/core/"
    sed -i "s|path = \"$tree/tree\"|path = \"core/tree\"|; s|^members = .*|&\nexclude = [\"core\"]|" "$at/Cargo.toml"
  fi
  export CARGO_TARGET_DIR=$at/target
  nice -n 10 "$at/build.sh" rules; nice -n 10 "$at/build.sh" contracts
  cd "$at/target/wasm32-unknown-unknown"; sha256sum release/ledger_module.wasm contract/*.wasm
}
(make one > "$work/1") & first=$!
(make somewhere/deeper > "$work/2"); wait $first
diff "$work/1" "$work/2" || { echo "FAIL: a module depends on where it is built" >&2; exit 1; }
[ "${1:-}" != --pin ] || cp "$work/1" "$pins"
diff "$pins" "$work/1" || { echo "FAIL: other modules are pinned (--pin after a change of a program)" >&2; exit 1; }
echo "OK: reproducible and pinned: $(wc -l < "$pins") modules, the ledger's $(cut -c1-64 "$pins" | sed -n 1p)"
