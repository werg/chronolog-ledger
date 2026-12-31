# Vendored `chronolog-tree` (`crates/core/tree`)

Copied verbatim from `werg/chronolog` (`rust/core/tree`) so `chronolog-ledger` builds standalone without a sibling `../chronolog` checkout and produces bit-identical WASM module hashes on every machine.

- **Upstream repo:** `werg/chronolog`
- **Upstream path:** `rust/core/tree`
- **Upstream commit:** `3beb684c5ecc6113d2beab1606f957a89eb795b0`

To refresh from a local Chronolog checkout, run:

```sh
scripts/sync-core.sh ../chronolog
pnpm wasm:check
```
