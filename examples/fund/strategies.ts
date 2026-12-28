import { readFileSync } from 'node:fs'
import { contentRef, fromHex, sha256, toHex } from '@chronolog-ledger/core'
import { contract } from '@chronolog-ledger/ledger-program/rust'
import { lawId } from '@chronolog/peer-session'
import type { Checked } from './fund.js'

/** What `proved/build.sh` wrote down: the law as its checker has it, what stands around each strategy, and what the checker said of them. */
interface Proved {
  readonly shell: string
  readonly law: { readonly shell: string | null; readonly checker: string; readonly statement: string }
  readonly verdicts: Readonly<Record<string, { readonly verdict: string; readonly module: string; readonly proof: string; readonly marks: string | null }>>
}
export const proved = (file: 'fund.law' | 'fund.json' | `${string}.wasm` | `${string}.proof`): Uint8Array => new Uint8Array(readFileSync(new URL(`./proved/${file}`, import.meta.url)))
/** The name of a law in Chronolog, out of what Chronolog Rattle calls its spec. */
export function lawOf({ checker, shell, statement }: Proved['law']): Uint8Array {
  const [before, after, ...more] = statement.split('{file}')
  if (before === undefined || after === undefined || more.length) throw new Error('examples/fund: a law has one gap for the program')
  return fromHex(lawId({ checker, shell, asks: [before, after], of: 'answer' }))
}
/** A strategy that is proved to keep the fund's law. Chronolog Rattle made it, so it lies in `proved` as it is, with the verdict. `law-check.test.ts` comes to the
 * same one from the law's file and the proof. */
export function provedStrategy(name: string): Checked & { readonly bytes: Uint8Array; readonly law: Uint8Array } {
  const { shell, law, verdicts } = JSON.parse(new TextDecoder().decode(proved('fund.json'))) as Proved, bytes = proved(`strategy-${name}.wasm`), { verdict, module, proof, marks } = verdicts[name]!
  if (toHex(sha256(contract('strategy'))) !== shell || module !== toHex(contentRef(bytes))) throw new Error('examples/fund/proved is of another crates/examples/strategy: run its build.sh')
  if (verdict !== 'passed' || !marks) throw new Error(`examples/fund: ${name} isn't proved`)
  return { module: fromHex(module), proof: fromHex(proof), marks: fromHex(marks), bytes, law: lawOf(law) }
}
