#!/usr/bin/env bash
# Reproducible-build check for crl_interpreter.wasm.
# Builds the crate twice from clean copies at two different paths, with the pinned toolchain and the
# locked dependency graph, and requires both builds and the in-tree artifact to equal the digest
# pinned in packages/runtime/src/wasm-interpreter.ts (CRL_INTERPRETER_SHA256).
# Usage: scripts/check-crl-wasm.sh [--update-artifact]
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
crate="$root/crates/crl-interpreter"
export PATH="$HOME/.cargo/bin:$PATH"   # rustup's cargo honours rust-toolchain.toml
pinned="$(sed -n "s/^export const CRL_INTERPRETER_SHA256 = '\([0-9a-f]\{64\}\)'.*/\1/p" "$root/packages/runtime/src/wasm-interpreter.ts")"
[ -n "$pinned" ] || { echo "CRL_INTERPRETER_SHA256 not found" >&2; exit 1; }
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
build() {
  local dir="$work/$1/crl-interpreter"
  mkdir -p "$dir"
  cp -r "$crate/Cargo.toml" "$crate/Cargo.lock" "$crate/rust-toolchain.toml" "$crate/.cargo" "$crate/src" "$crate/core" "$dir/"
  (cd "$dir" && nice -n 10 cargo build --quiet --locked --release --target wasm32-unknown-unknown)
  sha256sum "$dir/target/wasm32-unknown-unknown/release/crl_interpreter.wasm" | cut -d' ' -f1
}
a="$(build first)"
b="$(build second/deeper)"
echo "pinned  $pinned"
echo "build 1 $a"
echo "build 2 $b"
[ "$a" = "$b" ] || { echo "FAIL: builds at two paths differ" >&2; exit 1; }
[ "$a" = "$pinned" ] || { echo "FAIL: build differs from the pinned digest" >&2; exit 1; }
artifact="$crate/target/wasm32-unknown-unknown/release/crl_interpreter.wasm"
if [ "${1:-}" = "--update-artifact" ]; then
  mkdir -p "$(dirname "$artifact")"
  cp "$work/first/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm" "$artifact"
fi
[ -f "$artifact" ] || { echo "FAIL: missing $artifact (rerun with --update-artifact)" >&2; exit 1; }
c="$(sha256sum "$artifact" | cut -d' ' -f1)"
echo "in-tree $c"
[ "$c" = "$pinned" ] || { echo "FAIL: in-tree artifact differs from the pinned digest" >&2; exit 1; }
echo "OK: reproducible and pinned"
