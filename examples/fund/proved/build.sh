#!/usr/bin/env bash
# build.sh FOLDER KEPT...: pins the fund's law and joins what stands around a strategy (crates/examples/strategy) with each, has the law's checker look at each, and
# leaves for the suites here fund.law, NAME.proof, the contracts and the verdicts (fund.json).
# It pins, joins and checks with the installed @chronolog/proof-checker, which is what the suites and the members' devices read a law with.
#   FOLDER  what wasm/answers/law.sh of Chronolog Rattle made of chronolog/strategy
#   KEPT    NAME.kept, as its wasm/answers/admit.sh leaves them: the module strategy.wasm with its proof, submission.a
# It fails if one of them doesn't pass.
set -euo pipefail
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd) folder=$1; shift
cli=$here/../node_modules/@chronolog/proof-checker/wasm/answers/cli.mjs
crates=$here/../../../crates work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
"$crates/build.sh" contracts
shell=$crates/target/wasm32-unknown-unknown/contract/strategy.wasm
node "$cli" pin "$folder" "$work/fund.law" --shell "$shell" --checker "$work/checker" > "$work/spec"
for kept in "$@"; do
  name=$(basename "$kept" .kept)
  node "$cli" join "$work/fund.law" "$kept/strategy.wasm" "$kept/submission.a" "$work/$name"
  mv "$work/$name.wasm" "$work/strategy-$name.wasm"
  node "$cli" check "$work/fund.law" "$work/strategy-$name.wasm" "$work/$name.proof" --checker "$work/checker" > "$work/$name.json" || { cat "$work/$name.json"; exit 1; }
done
node --input-type=module - "$shell" "$work/spec" "$work" > "$work/fund.json" << 'END'
import { createHash } from 'node:crypto'
import { readFileSync, readdirSync } from 'node:fs'
const [shell, spec, work] = process.argv.slice(2), json = file => JSON.parse(readFileSync(file, 'utf8'))
const names = readdirSync(work).filter(it => it.endsWith('.proof')).map(it => it.slice(0, -6)).sort()
console.log(JSON.stringify({ shell: createHash('sha256').update(readFileSync(shell)).digest('hex'), law: json(spec), verdicts: Object.fromEntries(names.map(it => [it, json(`${work}/${it}.json`)])) }, null, 1))
END
rm -f "$here"/strategy-*.wasm "$here"/*.proof
cp "$work"/strategy-*.wasm "$work"/*.proof "$work"/fund.{json,law} "$here/"
