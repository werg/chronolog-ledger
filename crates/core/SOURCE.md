# Vendored `chronolog-tree` (`crates/core/tree`)

Copied verbatim from `werg/chronolog` (`rust/core/tree`) so `chronolog-ledger` builds standalone without a sibling `../chronolog` checkout and produces bit-identical WASM module hashes on every machine.

- **Upstream repo:** `werg/chronolog`
- **Upstream path:** `rust/core/tree`
- **Upstream commit:** `f77530dc6b6b59a3d4d8cd70368a52dea85da946`

To refresh from a local Chronolog checkout, run:

```sh
scripts/sync-core.sh ../chronolog
pnpm wasm:check
```
