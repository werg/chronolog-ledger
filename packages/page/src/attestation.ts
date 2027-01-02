/**
 * What is proved of the parts between somebody's yes and the ledger, and what is left to trust (Spec 18 §4).
 *
 * Each part says what it guarantees and what it relies on. What is relied on and guaranteed by no part is left, and that is worked out here and not written down. **A part is here only if
 * it runs** where this is shown, and it says how it is known: a proof about the bytes, about the source, about a model beside which the code is tested, or no proof. `attestation.test.ts`
 * holds the theorems named here against the proofs in this repository, and the programs against the built modules.
 */
import { REVIEW_GUARD_WASM_SHA256 } from '@chronolog-ledger/kit'
import { GUARD_WASM_SHA256 } from '@chronolog/ui/guard-wasm'

/** What a proof is about. Each leaves something else to trust (`LEAVES`). */
export type Basis =
  /** The module's very bytes. */
  | 'bytes'
  /** The exported terms that run, looked at by two kernels that share no code. */
  | 'terms'
  /** The Rust that the module is built from, as Charon and Aeneas turn it into Lean. */
  | 'rust'
  /** The TypeScript that runs, as LemmaScript turns it into Dafny. */
  | 'typescript'
  /** A model in Lean. The code that runs is compared with it, on shared scenarios and random states. */
  | 'model'
  /** Nothing is proved. It is tested. */
  | 'tests'

export interface Guarantee { readonly id: string; readonly says: string; /** By which theorem, as its file calls it. Null: by tests. */ readonly theorem: string | null }
export interface Relied { readonly id: string; readonly says: string }
export interface Part {
  readonly name: string
  /** The SHA-256 or content id of what runs. Null: it is part of this page's or window's own script. */
  readonly hash: string | null
  readonly basis: Basis
  readonly gives: readonly Guarantee[]
  readonly relies: readonly Relied[]
}
export interface Summary {
  readonly parts: readonly Part[]
  /** What one part relies on and another proves. */
  readonly closed: readonly { readonly relied: Relied; readonly by: Part; readonly theorem: string }[]
  /** What nobody proves: each once, with the parts that rely on it. `tested`: another part is tested to do it. */
  readonly trusted: readonly { readonly relied: Relied; readonly parts: readonly string[]; readonly tested: boolean }[]
}

/** What is left to trust with each kind of proof, whoever made it. */
const LEAVES: Readonly<Record<Basis, readonly Relied[]>> = {
  bytes: [{ id: 'checker:antt', says: 'the checker of proofs about modules, and the engine that runs WebAssembly' }],
  terms: [{ id: 'checker:lean', says: 'two checkers of Lean\u2019s proofs, which would both have to be wrong' }, { id: 'translator:lean-js', says: 'what turns the checked terms into JavaScript' }],
  rust: [{ id: 'checker:lean-build', says: 'Lean, and the translation of Rust into it, as they ran when this was built' }, { id: 'compiler:rust', says: 'Rust\u2019s compiler. Builds can be repeated, and give the same bytes' }],
  typescript: [{ id: 'checker:dafny', says: 'Dafny, and the translation of TypeScript into it, as they ran when this was built' }],
  model: [{ id: 'checker:lean-build', says: 'Lean, and the translation of Rust into it, as they ran when this was built' }, { id: 'model:is-the-code', says: 'that the ledger\u2019s programs do as their model in Lean. They are compared, and it isn\u2019t proved' }, { id: 'compiler:rust', says: 'Rust\u2019s compiler. Builds can be repeated, and give the same bytes' }],
  tests: [],
}

export function summarize(parts: readonly Part[]): Summary {
  const closed: { relied: Relied; by: Part; theorem: string }[] = [], trusted = new Map<string, { relied: Relied; parts: string[]; tested: boolean }>()
  for (const part of parts) {
    for (const relied of [...part.relies, ...LEAVES[part.basis]]) {
      const all = parts.flatMap(by => by === part ? [] : by.gives.filter(g => g.id === relied.id).map(g => ({ by, g }))), proof = all.find(({ by, g }) => by.basis !== 'tests' && g.theorem !== null)
      if (proof) { closed.push({ relied, by: proof.by, theorem: proof.g.theorem! }); continue }
      const it = trusted.get(relied.id) ?? { relied, parts: [], tested: all.length > 0 }
      it.parts.push(part.name)
      trusted.set(relied.id, it)
    }
  }
  return { parts, closed, trusted: [...trusted.values()] }
}

/** The programs that the proofs of this repository are about, by the ids that a ledger knows them by. */
export const PROVED_PROGRAMS = {
  account: 'e5267f6b3d94b08b26009a216b55d4bc96ba80e3bd1586300786263d7683e686',
  terms: '1f4060ba6be66b7ee2f2cdd4d97958cb0c6a7025e522e8050bb666b721e5b765',
} as const

const DEVICE: Relied = { id: 'device', says: 'this device, its browser, the passkey, and the mathematics of ML-DSA and SHA-256' }
const DELIVERY: Relied = { id: 'delivery', says: 'that this host serves the files of its signed release. Nothing that the host sends can show that: `tendril verify` or the host\u2019s /verify/ page do, from outside' }

const book: Part = {
  name: 'The money book', hash: null, basis: 'model', relies: [],
  gives: [
    { id: 'book:no-more-leaves', says: 'no more leaves a key than what its window showed, each once', theorem: 'Window.never_more_than_shown' },
    { id: 'book:cap', says: 'no account gives more than the cap of what it was asked', theorem: 'Window.took_bounded_by_maxGives' },
  ],
}
/** The programs at accounts, where they are those that the proofs are about. Of any other nothing is said. */
function programs({ account, terms }: { readonly account: string; readonly terms: string | null }): readonly Part[] {
  const shell: Relied = { id: 'contract:shell', says: 'the part of these programs around what is proved, which reads and writes their state. It is tested' }
  return [
    account === PROVED_PROGRAMS.account
      ? { name: 'Accounts', hash: account, basis: 'rust', relies: [shell], gives: [
        { id: 'account:by-leave', says: 'an account gives only by the word of those who decide about it, or within a right', theorem: 'RightsProof.only_act_or_take_emits_gives' },
        { id: 'account:limits', says: 'nobody takes more by a right than it allows in a period', theorem: 'RightsProof.never_more_in_a_period' }] }
      : { name: 'Accounts', hash: account, basis: 'tests', relies: [{ id: 'account:unknown', says: 'a program for accounts that no proof here is about' }], gives: [] },
    ...terms === null ? [] : [terms === PROVED_PROGRAMS.terms
      ? { name: 'What is set aside', hash: terms, basis: 'rust', relies: [shell], gives: [{ id: 'terms:as-said', says: 'what is set aside leaves only as its terms say', theorem: 'ConditionsProof.yes_says' }] } satisfies Part
      : { name: 'What is set aside', hash: terms, basis: 'tests', relies: [{ id: 'terms:unknown', says: 'a program for what is set aside that no proof here is about' }], gives: [] } satisfies Part],
  ]
}

/** For the approval window: what stands between its words and the ledger. It runs no app and knows none, so it says nothing of the page that asks. */
export function windowAttestation(ids: { readonly account: string; readonly terms: string }): Summary {
  return summarize([
    { name: 'This window', hash: null, basis: 'tests', gives: [], relies: [
      { id: 'window:sums', says: 'the sums and lines are those of the transaction' },
      { id: 'window:gate', says: 'it refuses where something couldn\u2019t be shown' },
      { id: 'window:words', says: 'the words for each line, and the numbers that its last look goes by, are right' },
      { id: 'book:no-more-leaves', says: 'the ledger takes no more than what was shown' },
      { id: 'account:by-leave', says: 'an account does as it was asked' },
      DELIVERY, DEVICE,
    ] },
    { name: 'The sums', hash: null, basis: 'typescript', relies: [], gives: [{ id: 'window:sums', says: 'no line that leaves somebody is left out, and each sum is exact', theorem: 'filterOutgoingPays' }] },
    { name: 'The last look', hash: REVIEW_GUARD_WASM_SHA256, basis: 'bytes', relies: [], gives: [{ id: 'window:gate', says: 'one thing that isn\u2019t shown, or can\u2019t be read, and nobody is asked', theorem: 'Passes' }] },
    book, ...programs(ids),
  ])
}

/** What a page knows of the app that it runs. `release`: what came of checking it. */
export interface Running {
  readonly release: { readonly module: string; readonly releaseHash: string; /** What this release was held to. */ readonly theorems: readonly string[] }
  /** Each sentence and each signed byte is worked out a second time without shortcuts, and nothing goes out where the two differ. */
  readonly strict: boolean
  /** It is drawn without a library of components. */
  readonly plain: boolean
  /** The programs of its ledger, if it has one. */
  readonly ledger: { readonly account: string; readonly terms: string | null } | null
}
/** For a page with a proved app. */
export function pageAttestation({ release, strict, plain, ledger }: Running): Summary {
  return summarize([
    { name: `The app ${release.module}`, hash: release.releaseHash, basis: 'terms',
      gives: release.theorems.map(theorem => ({ id: `app:${theorem}`, says: 'what the log asks of every version of this app', theorem })),
      relies: [
        { id: 'guard', says: 'nothing goes out but what was read and pressed, once' },
        ...strict ? [] : [{ id: 'translator:shortcuts', says: 'the shortcuts for texts, lists and bytes that stand in for Lean\u2019s own' }],
        ...plain ? [] : [{ id: 'components', says: 'the library that draws buttons and fields' }],
        ...ledger ? [{ id: 'book:no-more-leaves', says: 'the ledger takes no more than what was shown' }, { id: 'account:by-leave', says: 'an account does as it was asked' }] : [],
        DELIVERY, DEVICE,
      ] },
    { name: 'The guard', hash: GUARD_WASM_SHA256, basis: 'bytes', gives: [{ id: 'guard', says: 'a command goes out only for a fresh press, as it was read, with nothing unread', theorem: 'Passes' }],
      relies: [{ id: 'guard:numbers', says: 'the numbers that the guard is given, which are worked out around it' }] },
    ...ledger ? [book, ...programs(ledger)] : [],
  ])
}

const ON: Readonly<Record<Basis, string>> = {
  bytes: 'proved of the very bytes that run', terms: 'proved of the very terms that run', rust: 'proved of its Rust source', typescript: 'proved of its TypeScript source', model: 'proved of a model that the code is compared with', tests: 'tested',
}
/** As lines to show: first what is proved and of what, then what is left. */
export function attestationLines({ parts, trusted }: Summary): { readonly proved: readonly string[]; readonly trusted: readonly string[] } {
  return {
    proved: parts.flatMap(p => p.basis === 'tests' ? [] : p.gives.map(g => `${p.name}: ${g.says} (${ON[p.basis]}, ${g.theorem})`)),
    trusted: trusted.map(t => `${t.relied.says[0]!.toUpperCase()}${t.relied.says.slice(1)}${t.tested ? ' (tested)' : ''}`),
  }
}
