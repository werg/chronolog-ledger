import {
  assetPrincipal, canFreeze, codec, compareBytes, equalBytes, Evidence, Finding, FINDING, onceUntil, Payload, principalId, shownSize, sigPayload, signMLDSA65Sync, statementDigest, suppliedAsset, thingId, toHex, Transaction, txId,
  type AdmissionAct, type Ask, type Definition, type Freeze, type Gets, type Gives, type GivesCap, type Goes, type Instead, type IntentBody, type Laying, type Once, type Pays, type RowSource, type RowTerms, type ShownPart, type SignedStatement, type StandingSpec, type StatementCore, type SupplyOf, type TransitionIntent,
} from '@chronolog-ledger/core'

export interface LedgerId { readonly logId: Uint8Array; readonly domainId: string }
export interface LedgerTerms extends LedgerId {
  /** The most fuel one transition of it may count (`WalletLedger.bound`), by the binding in force. */
  readonly maxFuel: bigint
  /**
   * The principal who signs the entries of this device, where that signature counts for what an entry holds. Left out
   * where it does not: the entry goes in for somebody else.
   */
  readonly author?: Uint8Array | null
}

/** A thing by its account, with the program that its asker has agreed to: one that has another by then refuses. */
/** `instead`: its own program was convicted, and `program` is the way out that its laws name (`wayOut`). */
export interface Thing { readonly thing: Uint8Array; readonly program: Uint8Array; readonly instead?: Instead }
/** What a thing lets go and must get, as the plan it stands in has it. */
export interface Deal { readonly gives: readonly Gives[]; readonly wants: readonly Gets[] }
/** A thing that is asked in a plan. Every place that names the same one means one question. */
export interface Asking {
  /** Null: a new one, which begins here. */
  readonly thing: Uint8Array | null
  readonly program: Uint8Array
  /** Optional law bundle hash governing this thing; requires `admitted/<hash(laws, program)>` (Spec 17 §5). */
  readonly laws?: Uint8Array | null
  /** Laws that it may go over to here, by its own word (Spec 17 §8). */
  readonly nextLaws?: Uint8Array | null
  /** Its own program was convicted, and `program` is the way out that its laws name (`wayOut`). */
  readonly instead?: Instead | null
  /** What is wanted of it, in its program's words. For a program that is told what to let go, made of that. */
  readonly input: Uint8Array | ((deal: Deal) => Uint8Array)
  /** The rows of state that it is shown and may write: its own by their key, or somebody else's. */
  readonly reads?: readonly (Uint8Array | { readonly at: Uint8Array; readonly key: Uint8Array })[]
  /** Who signs for this. */
  readonly signers?: readonly Uint8Array[]
  /** Optional per-asset spend ceiling (Spec 18 §6): caps the total outgoing gives of this ask per asset. */
  readonly maxGives?: readonly GivesCap[] | null
  /** Optional explicit signer scope (Spec 18 §6): restrict `Question.signers` for this ask to these signers alone. */
  readonly forSigners?: readonly Uint8Array[] | null
  /** Other things that are asked before it, since it goes by their word. */
  readonly after?: readonly Asking[]
  /** Its program takes the mark of what the plan carries out (`once`), since those speak here who decide everything about it. */
  readonly decides?: boolean
  /** What has to move so that it says yes, such as the unit of a key. */
  readonly shows?: readonly Taking[]
  /** Where the program decides what it lets go: the rows that may come from, whom it may pay in what (null: itself), and how many rows it may lay. */
  readonly rows?: readonly RowFrom[]
  readonly pays?: readonly Pays[]
  readonly lays?: number
  readonly units?: number
}
/** Whose word something is on: that of a key, which signs, or of a thing, which is asked. */
export type Party = Uint8Array | Asking
const isKey = (p: Party): p is Uint8Array => p instanceof Uint8Array

/** What there is of an asset, or of one unit of a collection. */
export interface Supplied { readonly supply: Uint8Array; readonly unit?: Uint8Array }
/** What somebody has free of an asset, a row that was laid, or what there isn't yet of an asset. */
export type RowFrom = { readonly owner: Uint8Array; readonly resourceId: Uint8Array } | { readonly rowId: Uint8Array; /** What lies in it. */ readonly resourceId: Uint8Array; /** Whose it is. Needed where what lies in it can be frozen. */ readonly owner?: Uint8Array } | Supplied
/** To somebody, to a thing that begins in the plan, or back to the supply. */
export type RowTo = Uint8Array | Asking | Supplied
/** Laying terms for a take; `lanes` and `standing` default to `null` when omitted. */
export type LayingInput = Pick<Laying, 'terms' | 'form'> & { readonly lanes?: number | null; readonly standing?: StandingSpec | null }
/** So much goes there on the word of `by`. What is made of an asset, on that of its issuer. */
export interface Taking { readonly from: RowFrom; readonly amount: bigint; readonly to: RowTo; readonly by: Party; readonly laid?: LayingInput | null }
/** What `by` must get from others in all, beside what their rows say. */
export interface Wanting { readonly by: Party; readonly of: Uint8Array; readonly amount: bigint; readonly form?: RowTerms | null }
/** A finding and what convinces a ledger of it. */
export interface Shown { readonly finding: Finding; readonly evidence: Evidence }
export interface IntentPlan {
  /** All carried out or none. */
  readonly takes?: readonly Taking[]
  readonly wants?: readonly Wanting[]
  /** Things that are asked for something else than what `takes` and `wants` say. Row terms name one that begins here by its place in this list. */
  readonly asks?: readonly Asking[]
  /** Who signs beside those on whose word something is. */
  readonly signers?: readonly Uint8Array[]
  readonly statements?: readonly SignedStatement[]
  /** What the ledger is to find itself, with what shows it (Spec 07). */
  readonly findings?: readonly Shown[]
  /** What Chronolog checked of other logs for this entry (used by `TestLedger` and local plans; on a live log Chronolog supplies it from `shown/<n>`). */
  readonly shown?: readonly ShownPart[]
  /** How many bytes it shows at most, where `shown` doesn't say it: on a live log `showsOf` tells it of what `showRows` gave. */
  readonly shows?: number
  readonly programs?: readonly Uint8Array[]
  /** On-log law-governed program admission commits, reveals, and convictions (Spec 17 §5-6). */
  readonly admissions?: readonly AdmissionAct[]
  readonly definitions?: readonly Definition[]
  /** Whom it freezes in an asset or releases, on the word of the asset's freezer. */
  readonly freezes?: readonly Freeze[]
  /**
   * What this carries out at most once, and until when it can be tried (`onceId`). The wallet makes one up for a plan that has none. Its mark lies with
   * `at`: somebody who signs, or a thing whose program takes it. By default the first thing that does (`decides`), so that it happens once whoever of its members
   * enters it, or else the first who signs, or whoever enters it.
   */
  readonly once?: { readonly id?: Uint8Array; readonly at?: Uint8Array }
  readonly validFromMs?: bigint | null
  readonly validUntilMs?: bigint | null
  /** Good under these rules of the ledger alone, such as `rulesHash(ledger.rules)`, the ones in force. Otherwise a change of the rules leaves it good. */
  readonly rules?: Uint8Array | null
}
/** As much as most programs need. */
export const DEFAULT_ASK_UNITS = 4_000

/** The statements of a plan: those people signed, then its findings, which nobody signs. */
const allStatements = (ledger: LedgerId, plan: IntentPlan): readonly SignedStatement[] => [...plan.statements ?? [],
  ...(plan.findings ?? []).map(({ finding }) => ({ core: { logId: ledger.logId, domainId: ledger.domainId, typeId: FINDING, signers: [], payload: Finding.encode(finding) }, signatures: [] }))]
/** What a transition brings with it, besides keys. */
export interface Carried { readonly statements: readonly SignedStatement[]; readonly evidence: readonly Uint8Array[] }
export const carriedBy = (ledger: LedgerId, plan: IntentPlan): Carried => ({ statements: allStatements(ledger, plan),
  evidence: (plan.findings ?? []).map(x => Evidence.encode(x.evidence)) })

const supplyOf = ({ supply, unit }: Supplied): { kind: 'supply' } & SupplyOf => ({ kind: 'supply', resourceId: supply, unit: unit ?? null })
const sourceOf = (from: RowFrom): RowSource => 'supply' in from ? supplyOf(from) : 'rowId' in from ? { kind: 'row', rowId: from.rowId } : { kind: 'balance', owner: from.owner, resourceId: from.resourceId }
const nameOf = (from: RowFrom) => 'supply' in from ? 'supply' + toHex(from.supply) + toHex(from.unit ?? new Uint8Array()) : 'rowId' in from ? toHex(from.rowId) : toHex(from.owner) + toHex(from.resourceId)
const holderOf = ({ owner, resourceId }: { readonly owner?: Uint8Array; readonly resourceId: Uint8Array }) => {
  if (!owner) throw new TypeError('intent: say whose the row is, since what lies in it can be frozen')
  return { owner, resourceId }
}
const unique = <T>(all: readonly T[], name: (x: T) => string): T[] => [...new Map(all.map(x => [name(x), x])).values()]
/** The same question, however often a plan names it. A new thing is the very object that names it. */
const same = (a: Asking, b: Asking) => a === b || !!a.thing && !!b.thing && equalBytes(a.thing, b.thing)

/** The canonical intent of a plan: who signs, which things are asked what, and rows by their places. The kernel decides; this only arranges. `enters`: who signs what needs nobody's word. */
export function buildIntent(ledger: LedgerId & Pick<LedgerTerms, 'author'>, plan: IntentPlan, enters = ledger.author): IntentBody {
  const asked: Asking[] = []
  const ask = (a: Asking): void => {
    if (asked.some(b => same(a, b))) return
    for (const first of a.after ?? []) ask(first)
    asked.push(a)
  }
  const parties = [...plan.takes ?? [], ...plan.wants ?? []].map(x => x.by)
  for (const p of [...plan.asks ?? [], ...parties, ...(plan.takes ?? []).map(t => t.to)]) if (!(p instanceof Uint8Array) && !('supply' in p)) ask(p)
  const placeOf = (a: Asking) => asked.findIndex(b => same(a, b))
  const all = [...plan.takes ?? [], ...asked.flatMap(a => a.shows ?? [])], wants = plan.wants ?? []
  const signers = unique([...parties.filter(isKey), ...asked.flatMap(a => a.signers ?? []), ...all.map(t => t.by).filter(isKey), ...plan.signers ?? []], toHex)

  const from = [...all.map(t => t.from), ...asked.flatMap(a => a.rows ?? [])], names = [...new Set(from.map(nameOf))], place = (f: RowFrom) => names.indexOf(nameOf(f))
  const goesTo = (to: RowTo): Goes => to instanceof Uint8Array ? { kind: 'one', principalId: to } : 'supply' in to ? supplyOf(to) : { kind: 'ask', index: placeOf(to) }
  const normalizeLaid = (l: LayingInput | null | undefined): Laying | null =>
    l == null ? null : { terms: l.terms, form: l.form, lanes: l.lanes ?? null, standing: l.standing ?? null }
  const asks = asked.map((a): Ask => {
    const mine = all.filter(t => !isKey(t.by) && same(t.by, a)), laid = mine.filter(t => t.laid)
    const gives = mine.map(t => ({ row: place(t.from), amount: t.amount, to: goesTo(t.to), laid: normalizeLaid(t.laid) }))
    const gets = wants.filter(w => !isKey(w.by) && same(w.by, a)).map(w => ({ of: w.of, amount: w.amount, form: w.form ?? null }))
    if (a.input instanceof Uint8Array && mine.length + gets.length) throw new TypeError('intent: its program decides itself what it lets go')
    const pays = mine.flatMap((t): Pays[] => {
      if (t.laid || !(t.to instanceof Uint8Array)) return []
      const of = 'supply' in t.from ? suppliedAsset(supplyOf(t.from)) : t.from.resourceId
      return [{ of, to: a.thing && equalBytes(t.to, a.thing) ? null : t.to }]
    })
    const maxGives = a.maxGives == null ? null : [...a.maxGives].sort((x, y) => compareBytes(x.of, y.of))
    const forSigners = a.forSigners == null ? null : unique(a.forSigners, toHex).sort(compareBytes)
    return { thing: a.thing, program: a.program, laws: a.laws ?? null, nextLaws: a.nextLaws ?? null, instead: a.instead ?? null, input: a.input instanceof Uint8Array ? a.input : a.input({ gives, wants: gets }), reads: (a.reads ?? []).map(k => k instanceof Uint8Array ? { at: null, key: k } : k),
      pays: unique([...pays, ...a.pays ?? []], p => toHex(p.of) + (p.to ? toHex(p.to) : '')), lays: laid.length + (a.lays ?? 0), units: a.units ?? DEFAULT_ASK_UNITS, maxGives, forSigners }
  })
  const at = plan.once?.at ?? asked.find(a => a.decides)?.thing ?? signers[0] ?? enters
  if (!plan.once?.id || !at) throw new TypeError('intent: nothing says what it carries out once')
  if (!signers.length && enters && equalBytes(at, enters)) signers.push(enters)
  const once: Once = { at, id: plan.once.id }, until = onceUntil(once.id)
  return {
    asks, once, logId: ledger.logId, domainId: ledger.domainId, rules: plan.rules ?? null, validFromMs: plan.validFromMs ?? null, validUntilMs: plan.validUntilMs ?? (until === null ? null : BigInt(until) * 60_000n),
    signers: signers.sort(compareBytes), rows: unique(from, nameOf).map(sourceOf),
    takes: all.flatMap(t => isKey(t.by) ? [{ row: place(t.from), amount: t.amount, by: 'supply' in t.from ? assetPrincipal(t.from.supply) : t.by, to: goesTo(t.to), laid: normalizeLaid(t.laid) }] : []),
    wants: wants.flatMap(w => isKey(w.by) ? [{ to: w.by, of: w.of, amount: w.amount, form: w.form ?? null }] : []),
    freezes: [...plan.freezes ?? []], holders: unique(from.flatMap(f => 'rowId' in f && canFreeze(f.resourceId) ? [holderOf(f)] : []), h => toHex(h.owner) + toHex(h.resourceId)),
    shows: plan.shows ?? shownSize(plan.shown ?? []),
    statements: allStatements(ledger, plan).map(s => statementDigest(s.core)),
    programs: [...plan.programs ?? []], admissions: [...plan.admissions ?? []], definitions: [...plan.definitions ?? []],
  }
}
/** A plan as the intent it makes and what that brings: nothing but values, so another place can sign it, such as a page's Worker. */
export interface Drawn extends Carried { readonly body: IntentBody }
export const drawUp = (ledger: LedgerId & Pick<LedgerTerms, 'author'>, plan: IntentPlan, enters = ledger.author): Drawn => ({ body: buildIntent(ledger, plan, enters), ...carriedBy(ledger, plan) })
/** The things that begin with an intent, by the places of their asks; null for one that was there. */
export const begun = (body: IntentBody): (Uint8Array | null)[] => body.asks.map((a, i) => a.thing ? null : thingId(txId(body), i))

/** Who signs, by the key their principal id is the hash of. */
export interface Principal { readonly principalId: Uint8Array; readonly publicKey: Uint8Array }
/** Signs a 32-byte digest for one principal. */
export interface Signer extends Principal { sign(digest: Uint8Array): Uint8Array }
/** The signer of an ML-DSA-65 key pair, such as a page-log identity: one key signs facts and intents. */
export const keySigner = (key: { publicKey: Uint8Array; signingSeed: Uint8Array }): Signer => ({ publicKey: key.publicKey,
  principalId: principalId(key.publicKey), sign: digest => signMLDSA65Sync(key.signingSeed, digest) })
const signerFor = (signers: readonly Signer[], who: Uint8Array) => {
  const s = signers.find(x => equalBytes(x.principalId, who))
  if (!s) throw new TypeError('intent: missing signer')
  return s
}
const is = (a: Uint8Array | null | undefined, b: Uint8Array) => !!a && equalBytes(a, b)
/** `author` signs the entry, and with it the body: their place stays empty. */
export function signIntent(body: IntentBody, signers: readonly Signer[], author?: Uint8Array | null): TransitionIntent {
  const payload = sigPayload(body.logId, body.domainId, txId(body))
  return { body, signatures: body.signers.map(who => is(author, who) ? null : signerFor(signers, who).sign(payload)) }
}
/** A signed transition ready to submit: the intent and what it brings. `body`: the plan's, if it was made and looked at before. */
export const signTransition = (ledger: LedgerTerms, plan: IntentPlan, signers: readonly Signer[], body = buildIntent(ledger, plan)) => signDrawn(ledger, { body, ...carriedBy(ledger, plan) }, signers)
export function signDrawn(ledger: Pick<LedgerTerms, 'author'>, { body, ...carried }: Drawn, signers: readonly Signer[]) { return { intent: signIntent(body, signers, ledger.author), ...carried } }
/** The bytes of the entry that a plan makes, with room for everybody's signature: what is still missing then is as long as this. */
export function unsignedPayload(ledger: Pick<LedgerTerms, 'author'>, { body, evidence, ...carried }: Drawn): Uint8Array {
  const intent = { body, signatures: body.signers.map(who => is(ledger.author, who) ? null : new Uint8Array(3309)) }
  return Payload.encode({ pays: null, transaction: Transaction.encode({ intent, ...carried }), evidence })
}
/** `payload`: in the form that the type defines. */
export function signStatement<T>(ledger: LedgerId, typeId: Uint8Array, form: codec.Codec<T>, payload: T, signers: readonly Signer[]): SignedStatement {
  const core: StatementCore = { logId: ledger.logId, domainId: ledger.domainId, typeId, payload: form.encode(payload), signers: signers.map(s => s.principalId).sort(compareBytes) }
  const digest = statementDigest(core)
  return { core, signatures: core.signers.map(who => signerFor(signers, who).sign(digest)) }
}
