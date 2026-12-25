#!/usr/bin/env bash
# build.sh RATTLE LAW KEPT...: joins the fund's own part (crates/contracts/fund) with strategies, has the law's checker look at each, and leaves both for the suites here.
#   RATTLE  the folder of Chronolog Rattle
#   LAW     what its wasm/answers/law.sh made of chronolog/strategy, with this fund's part as the shell
#   KEPT    NAME.kept, as its wasm/answers/admit.sh leaves them: the module strategy.wasm with its proof, submission.a
# It fails if one of them doesn't pass.
set -euo pipefail
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd) answers=$1/wasm/answers law=$2; shift 2
crates=$here/../../../../crates work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
"$crates/build.sh" contracts
shell=$crates/target/wasm32-unknown-unknown/contract/fund.wasm
for kept in "$@"; do
  name=$(basename "$kept" .kept)
  node "$answers/link.mjs" "$kept/strategy.wasm" "$work/fund-$name.wasm" "$shell"
  node "$answers/claim.mjs" pack "$kept/strategy.wasm" "$kept/submission.a" "$work/$name.proof"
  node "$answers/claim.mjs" check "$law/spec.json" "$law/checker.wasm" "$work/fund-$name.wasm" "$work/$name.proof" "$shell" > "$work/$name.json" || { cat "$work/$name.json"; exit 1; }
done
node --input-type=module - "$shell" "$law/spec.json" "$work" > "$work/fund.json" << 'END'
import { createHash } from 'node:crypto'
import { readFileSync, readdirSync } from 'node:fs'
const [shell, spec, work] = process.argv.slice(2), json = file => JSON.parse(readFileSync(file, 'utf8'))
const names = readdirSync(work).filter(it => it.endsWith('.proof')).map(it => it.slice(0, -6)).sort()
console.log(JSON.stringify({ shell: createHash('sha256').update(readFileSync(shell)).digest('hex'), law: json(spec), verdicts: Object.fromEntries(names.map(it => [it, json(`${work}/${it}.json`)])) }, null, 1))
END
rm -f "$here"/fund-*.wasm
cp "$work"/fund-*.wasm "$work/fund.json" "$here/"
