import { equalBytes, fixedBytes, prefixedHash, sha256, utf8 } from './ids.js'
import { amount, choice, domainId, id, list, nullable, oneOf, raw, record, signature, str, u32, u64, type Of } from './codec.js'
import { ShownPart } from './imports.js'
import { AdmissionPolicy, SignedStatement, TransitionIntent } from './transition.js'
import type { Bytes32 } from './types.js'

/**
 * What one ledger can establish itself about another by running its rules (Spec 07): that steps lead
 * from one state to another, or that a state refuses a transaction.
 */

/** What every member of the log may cause for nothing in each window. It counts for the person, whichever of their devices writes, and what is not used is gone. */
export const Share = record({
  units: u64,
  /** For how long the ledger goes by what the log said of a member. Whoever left the log has their share for no longer than that. */
  lastsMs: u64,
  /** Which of the log's audiences are its members (Chronolog's `docs/AUTHORITY_MODEL.md` §2.10). */
  audience: str,
  windowMs: u64,
})
export type Share = Of<typeof Share>
/** What work costs: `price` for each unit that is not of somebody's share. Whoever writes an entry pays for it, or somebody who signed for that (`AgreedFee`), to the account `to`. */
export const Fees = record({ to: id, asset: id, price: amount, share: nullable(Share) })
export type Fees = Of<typeof Fees>
/**
 * What it costs at most to enter something, beyond what is free. `by`: whose account pays it. `number`: where that isn't the one who writes the entry, under which number they
 * sign for it (`feePayload`). Null: the signature on the entry is for that too.
 */
export interface Cost { readonly asset: Uint8Array; readonly most: bigint; readonly by: Uint8Array; readonly number: bigint | null }
/** What somebody gave who pays for the entry that another key writes: their signature on just that transaction, that cost and that number. */
export interface SignedFee { readonly by: Uint8Array; readonly most: bigint; readonly number: bigint; readonly signature: Uint8Array }

/** Two slots of a seat, which the entry shows: that of the device, and that of the cohort which makes somebody a member. */
export const SeatOpens = record({ slots: raw, until: u32, cohort: u32 })
export type SeatOpens = Of<typeof SeatOpens>
/** That somebody else than who writes the entry pays for it. Each number is good for one payment. */
export const AgreedFee = record({ by: id, number: u64, signature: signature })
export type AgreedFee = Of<typeof AgreedFee>
/** How an entry pays. It lies beside the transaction, under the signature of the entry: nobody else who signs the transaction has to do with it, but for who agreed to pay. */
export const EntryPays = record({
  /** Who writes the entry. */
  by: id,
  /** More than this it never costs. */
  most: amount,
  /** Whose share it uses first, by the number of their seat in the log. `opens`: what shows that this device is theirs, not needed while the ledger still goes by what it was shown before. */
  seat: nullable(record({ opens: nullable(SeatOpens), number: u32 })),
  /** Who pays what is beyond the share. Null: whoever writes the entry. */
  agreed: nullable(AgreedFee),
})
export type EntryPays = Of<typeof EntryPays>

/** What a ledger's config says, as its binding has it. */
export const LedgerConfig = record({
  /** None: work costs nothing. Not for one whose steps others check. */
  fees: nullable(Fees),
  format: oneOf('chronolog-ledger/config/1'),
  /** The most a transaction may count. */
  maxFuel: u64,
  programs: oneOf('open', 'genesis'),
  /** Enrolled proof checkers and liar bound L for law-governed program admission (Spec 17 §5-6). */
  admission: nullable(AdmissionPolicy),
  /** For a ledger whose steps can be shown to others: the one with the vault. Only rows of state are shown from it, since that is all it can tell of its own past. */
  checkable: nullable(record({ home: record({ logId: id, domainId, source: nullable(str) }) })),
})
export type LedgerConfig = Of<typeof LedgerConfig>
export const ledgerConfig = (
  c: Omit<LedgerConfig, 'format' | 'admission' | 'fees'> & Partial<Pick<LedgerConfig, 'admission' | 'fees'>>,
): LedgerConfig => ({ format: 'chronolog-ledger/config/1', admission: null, fees: null, ...c })
/** The most fuel the rules of such a ledger may allow (`judge.rs`): home runs a step shown to it within one fact, next to what its own contracts take. */
export const CHECKABLE_FUEL = 4_000_000n
/** All that decides what a transaction does on a ledger, but for the transaction and the state. `config`: the bytes of its `LedgerConfig`. `module`: the content hash of its program. */
export const LedgerRules = record({ logId: id, domainId, config: raw, module: id })
export type LedgerRules = Of<typeof LedgerRules>
/** What a vault knows a ledger's rules by. */
export const rulesHash = (r: LedgerRules): Bytes32 => prefixedHash('chronolog-ledger/rules/v1', LedgerRules.encode(r))

/**
 * A transaction and all it brings, apart from when and in which fact it came. Its bytes are what it is known by, so a reader keeps them.
 * It names everybody by their id. Their keys are for the log to know, which keeps each of them once.
 */
export const Transaction = record({ intent: TransitionIntent, statements: list(SignedStatement) })
export type Transaction = Of<typeof Transaction>
/** What a fact brings: a transaction, whose bytes a step commits to, what shows the findings among its statements, and how it pays where work costs something. */
export const Payload = record({ pays: nullable(EntryPays), evidence: list(raw), transaction: raw })
export type Payload = Of<typeof Payload>
export const transactionHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/transaction/v1', encoded)

/** How a part of a log's entry leads to the entry's root (Chronolog's `docs/ENTRY_FORMAT.md`): its salt, its place, and the digests beside its way up. */
export const EntryWay = record({ salt: id, place: u64, beside: list(id) })
export type EntryWay = Of<typeof EntryWay>
/**
 * The entry that its author signed, as a step shows it: with its command, but for the input, which is the transaction, and with the approval, which has
 * to name that command and no other. Of one within a pseudonym's entry it is this one that programs go by, so the other needs no showing.
 */
export const ShownEntry = record({
  /** The date its author gave it. */
  at: u64,
  /** Who that is, and whose signature the seal has. */
  by: id,
  command: record({ topic: str, name: str, fuel: nullable(u64), way: EntryWay }),
  approval: EntryWay,
  /** The signature may be one for `count` entries, of which this is number `index`. `sealing`: in a private ledger, the digest of what the entry was sealed into. */
  seal: record({ signature: raw, count: u32, index: u32, path: list(id), sealing: nullable(id) }),
})
export type ShownEntry = Of<typeof ShownEntry>
/** One accepted transaction of a ledger's history, with the entry that brought it. `atMs`: the time that counted for it. */
export const StepInput = record({ /** The bytes of a `Transaction`. */ transaction: raw, atMs: u64, entry: ShownEntry, shown: list(ShownPart) })
export type StepInput = Of<typeof StepInput>

/** A step as a claim commits to it: the hash of its input, the root after it, its time, and in a private ledger the hash of its edit's keys (`stepKeysHash`). */
const LEAF = { input: id, after: id, clockMs: u64, keysHash: nullable(id) }
export const StepLeaf = record(LEAF)
export type StepLeaf = Of<typeof StepLeaf>
export const stepInputHash = (encoded: Uint8Array): Bytes32 => prefixedHash('chronolog-ledger/step-input/v1', encoded)
const NOTHING = new Uint8Array(32)
const leafHash = (l: StepLeaf) => prefixedHash('chronolog-ledger/step/v1', fixedBytes(l.input), fixedBytes(l.after), u64.encode(l.clockMs), nullable(id).encode(l.keysHash))
const nodeHash = (a: Bytes32, b: Bytes32) => prefixedHash('chronolog-ledger/steps/v1', a, b)
/** The levels of the steps tree, from the leaves to the root. Empty leaves fill it up to a power of two. */
function levels(leaves: readonly StepLeaf[]): Bytes32[][] {
  const all = [leaves.map(leafHash)]
  let empty: Bytes32 = NOTHING
  for (let row = all[0]!; row.length > 1; all.push(row)) {
    const below = row, filler = empty
    row = Array.from({ length: Math.ceil(below.length / 2) }, (_, i) => nodeHash(below[2 * i]!, below[2 * i + 1] ?? filler))
    empty = nodeHash(filler, filler)
  }
  return all
}
/** The root over the steps of a claim; zeros for none. */
export const stepsRoot = (leaves: readonly StepLeaf[]): Bytes32 => levels(leaves).at(-1)![0] ?? NOTHING
/** The siblings from leaf `index` up to the root. */
export function stepPath(leaves: readonly StepLeaf[], index: number): Bytes32[] {
  let empty: Bytes32 = NOTHING
  return levels(leaves).slice(0, -1).map((row, h) => {
    const sibling = row[(index >> h) ^ 1] ?? empty
    empty = nodeHash(empty, empty)
    return sibling
  })
}
/**
 * That `count` steps, committed to by `steps`, lead by `rules` from the state `from` to the state `to`,
 * which a committee signed as the one at `throughMs`. `fromMs` and `toMs` are the latest time any step
 * had by either, which is what the times of later steps go by: a committee can sign a state long after
 * its last step, and that must not shut out what people do meanwhile.
 */
export const Claim = record({ rules: id, from: id, fromMs: u64, to: id, toMs: u64, throughMs: u64, count: u64, steps: id })
export type Claim = Of<typeof Claim>
/**
 * What a ledger found itself (Spec 07 §3). As the payload of a statement of type `FINDING` with no
 * signers it stands on evidence the transaction carries, which the kernel checks, and not on anyone's word.
 */
export const Finding = choice({
  /** The transaction carries the one with this hash (`transactionHash`). */
  carried: { input: id },
  /** It carries every step of the claim. */
  data: { claim: Claim },
  /** By `rules`, the state `root` refuses that transaction at `clockMs`. */
  refused: { rules: id, root: id, clockMs: u64, input: id },
  /** Step `index` follows the rules, from where the step before it ended to where the claim says it does. */
  step: { claim: Claim, index: u64 },
})
export type Finding = Of<typeof Finding>
export const FINDING: Bytes32 = sha256(utf8('chronolog-ledger/finding/v1'))

/** What the signer of a step in a private state commits to: the keys of the edit in the tree of all topics, and those of the edits in them. */
export const stepKeysHash = (above: Bytes32 | null, topics: Bytes32 | null): Bytes32 | null =>
  above || topics ? prefixedHash('chronolog/step-keys/v1', above ?? NOTHING, topics ?? NOTHING) : null
/**
 * Where the topics of a step stand in the state before it: their roots in the order of their names, null where nothing is, and a `witness` for them in the tree
 * of all topics. `keys` are those of the edit that puts in the new ones, in a private state.
 */
export const Above = record({ topics: list(record({ name: str, root: nullable(id) })), witness: raw, keys: nullable(raw) })
export type Above = Of<typeof Above>
/** What convinces the kernel of a finding. A `witness` is what the ledger's own program takes as evidence for the step, and only that knows its form. */
export const Evidence = choice({
  carried: { transaction: raw },
  data: { steps: list(record({ input: raw, after: id, clockMs: u64, keysHash: nullable(id) })) },
  refused: { rules: raw, above: Above, transaction: raw, witness: raw },
  /** `before` is the step before, absent for the first. `committed` is what the step's signer committed to of `editKeys`, which only the ledger's own program can read. */
  step: { rules: raw, input: raw, after: id, clockMs: u64, path: list(id), before: nullable(record({ ...LEAF, path: list(id) })), above: Above, witness: raw,
    editKeys: nullable(raw), committed: nullable(id) },
}).part()
export type Evidence = Of<typeof Evidence>
