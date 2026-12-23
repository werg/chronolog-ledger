import { appendFileSync, writeFileSync } from 'node:fs'
import { it } from 'vitest'
import { Scenario } from './ledger-fixtures.js'
import { groups } from './ledger-scenarios.js'
import { rowVectors } from './row-scenarios.js'
const out = process.env.ZZ!
it('all', () => {
  writeFileSync(out, '')
  const say = (s: string) => appendFileSync(out, s + '\n')
  const add = Scenario.prototype.add
  Scenario.prototype.add = function (name, intent, st, expected, o) {
    let r: ReturnType<typeof add> = []
    r = add.call(this, name, intent, st, null, o)
    if (expected !== null && this.last!.code !== expected) say(`${this.name} | ${name} | wanted ${expected} | got ${this.last!.code}`)
    return r
  }
  let n = 0
  for (const g of [...groups, rowVectors]) {
    try { for (const s of g()) n += s.steps.length } catch (e) { say(`${g.name} THROWS ${(e as Error).stack!.split('\n').slice(0, 6).join(' / ')}`) }
  }
  say('steps ' + n)
}, 600_000)
