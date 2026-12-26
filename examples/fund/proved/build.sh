#!/usr/bin/env bash
# build.sh RATTLE FOLDER KEPT...: pins the fund's law and joins the fund's own part (crates/examples/fund) with strategies, has the law's checker look at each, and
# leaves for the suites here fund.law, NAME.proof, the contracts and the verdicts (fund.json).
#   RATTLE  the folder of Chronolog Rattle, with its general checker (antt/image/general.sh)
#   FOLDER  what its wasm/answers/law.sh made of chronolog/strategy
#   KEPT    NAME.kept, as its wasm/answers/admit.sh leaves them: the module strategy.wasm with its proof, submission.a
# It fails if one of them doesn't pass.
set -euo pipefail
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd) cli=$1/wasm/answers/cli.ts folder=$2; shift 2
crates=$here/../../../crates work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
"$crates/build.sh" contracts
contracts=$crates/target/wasm32-unknown-unknown/contract shell=$contracts/fund.wasm
node --import tsx "$cli" pin "$folder" "$work/fund.law" --shell "$shell" --exit "$contracts/fund_exit.wasm" --checker "$work/checker" > "$work/spec"
for kept in "$@"; do
  name=$(basename "$kept" .kept)
  node --import tsx "$cli" join "$work/fund.law" "$kept/strategy.wasm" "$kept/submission.a" "$work/$name"
  mv "$work/$name.wasm" "$work/fund-$name.wasm"
  node --import tsx "$cli" check "$work/fund.law" "$work/fund-$name.wasm" "$work/$name.proof" --checker "$work/checker" > "$work/$name.json" || { cat "$work/$name.json"; exit 1; }
done
node --input-type=module - "$shell" "$work/spec" "$work" > "$work/fund.json" << 'END'
import { createHash } from 'node:crypto'
import { readFileSync, readdirSync } from 'node:fs'
const [shell, spec, work] = process.argv.slice(2), json = file => JSON.parse(readFileSync(file, 'utf8'))
const names = readdirSync(work).filter(it => it.endsWith('.proof')).map(it => it.slice(0, -6)).sort()
console.log(JSON.stringify({ shell: createHash('sha256').update(readFileSync(shell)).digest('hex'), law: json(spec), verdicts: Object.fromEntries(names.map(it => [it, json(`${work}/${it}.json`)])) }, null, 1))
END
rm -f "$here"/fund-*.wasm "$here"/*.proof
cp "$work"/fund-*.wasm "$work"/*.proof "$work"/fund.{json,law} "$here/"
