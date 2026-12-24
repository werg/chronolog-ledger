import { amount, choice, domainId, id, raw, record, u64, type Of } from './codec.js'
import { Certified } from './committee.js'
import { prefixedHash } from './ids.js'
import type { Bytes32 } from './types.js'

/** What an import shows of another ledger's state. */
export const ImportedRow = choice({
  /** A row of a thing's state; under an empty key, which program it has. */
  state: { thing: id, rowKey: raw, value: raw },
  /** What an account holds; never zero, since an empty account has no row. */
  account: { principalId: id, resourceId: id, balance: amount },
  /** That the thing `actor` has not used `importId` there. */
  unused: { actor: id, importId: id },
})
export type ImportedRow = Of<typeof ImportedRow>

/**
 * Something of another ledger, with what convinces this one of it: the state a committee signed and the path from the root of all its topics to the row, or to the
 * gap where it would be. Anyone may carry an import; it needs no trust in who does. The committee comes with it and may be anyone's: whether to believe it is for
 * the thing that acts on it.
 */
export const LedgerImport = record({ row: ImportedRow, /** A witness of the state tree for that one row. */ proof: raw, certified: Certified }).part()
export type LedgerImport = Of<typeof LedgerImport>

const ImportName = record({ logId: id, domainId, row: choice({
  state: { thing: id, rowKey: raw, value: raw }, account: { principalId: id, resourceId: id, throughMs: u64 }, unused: { actor: id, importId: id, throughMs: u64 } }) })
/** What an import is called, whichever committee and signatures prove it. What an account holds, or that something is missing, is named as of a time, since it changes. */
export const importId = (logId: Bytes32, domainId: string, row: ImportedRow, throughMs: bigint): Bytes32 => prefixedHash('chronolog-ledger/import/v3',
  ImportName.encode({ logId, domainId, row: row.kind === 'account' ? { kind: row.kind, principalId: row.principalId, resourceId: row.resourceId, throughMs } : row.kind === 'unused' ? { ...row, throughMs } : row }))
export const importIdOf = ({ row, certified: { attestation: a } }: LedgerImport): Bytes32 => importId(a.logId, a.domainId, row, a.executedThroughMs)

