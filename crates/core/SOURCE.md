# Vendored `chronolog-tree` (`crates/core/tree`)

Copied verbatim from `werg/chronolog` (`rust/core/tree`) so `chronolog-ledger` builds standalone without a sibling `../chronolog` checkout and produces bit-identical WASM module hashes on every machine.

- **Upstream repo:** `werg/chronolog`
- **Upstream path:** `rust/core/tree`
- **Upstream commit:** `84026cb5d94fcd292d815c041b471c9e9cd7e2ba`

To refresh from a local Chronolog checkout, run:

```sh
scripts/sync-core.sh ../chronolog
pnpm wasm:check
```
