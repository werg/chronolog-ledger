#!/usr/bin/env bash
# sync-core.sh [CHRONOLOG_DIR]: copies rust/core/tree from a Chronolog checkout into crates/core/tree and updates SOURCE.md.
set -euo pipefail
repo=$(cd "$(dirname "$(readlink -f "$0")")/.." && pwd)
src=${1:-"$repo/../chronolog"}
[ -d "$src/rust/core/tree" ] || { echo "sync-core.sh: missing $src/rust/core/tree" >&2; exit 1; }
rev=$(git -C "$src" log -n 1 --format=%H -- rust/core/tree)
rm -rf "$repo/crates/core/tree"
cp -a "$src/rust/core/tree" "$repo/crates/core/tree"
sed -i "s/- \*\*Upstream commit:\*\* \`[0-9a-f]*\`/- **Upstream commit:** \`$rev\`/" "$repo/crates/core/SOURCE.md"
echo "Synced crates/core/tree from $src ($rev). Run pnpm wasm:check (or scripts/check-module.sh --pin if intended)."
