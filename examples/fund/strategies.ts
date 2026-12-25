import { readFileSync } from 'node:fs'
import { contentRef, equalBytes, sha256, toHex } from '@chronolog-ledger/core'
import { readLawsSpec, readVerdict, type CheckerVerdict, type CheckerVerdictText, type LawsSpec, type LawsSpecText } from '@chronolog-ledger/kit'
import { contract } from '@chronolog-ledger/ledger-program/rust'

/** What `proved/build.sh` wrote down: how the ledger names the fund's law, the fund's own part, and what the law's checker said of each contract. */
interface Proved { readonly shell: string; readonly law: LawsSpecText; readonly verdicts: Readonly<Record<string, CheckerVerdictText>> }
export const proved = (file: 'fund.law' | 'fund.json' | `${string}.wasm` | `${string}.proof`): Uint8Array => new Uint8Array(readFileSync(new URL(`./proved/${file}`, import.meta.url)))
/** The fund with a strategy that is proved to keep its law. Chronolog Rattle made it, so it lies in `proved` as it is, with the verdict. `law-check.test.ts` comes to the
 * same one from the law's file and the proof. */
export function provedFund(name: string): { readonly id: Uint8Array; readonly bytes: Uint8Array; readonly law: LawsSpec; readonly verdict: CheckerVerdict } {
  const { shell, law, verdicts } = JSON.parse(new TextDecoder().decode(proved('fund.json'))) as Proved, bytes = proved(`fund-${name}.wasm`), id = contentRef(bytes), verdict = readVerdict(verdicts[name]!)
  if (toHex(sha256(contract('fund'))) !== shell || !equalBytes(verdict.module, id)) throw new Error('examples/fund/proved is of another crates/examples/fund: run its build.sh')
  return { id, bytes, law: readLawsSpec(law), verdict }
}
