import { readdirSync, readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { contentRef, fromHex, toHex } from '@chronolog-ledger/core'
import { program } from '@chronolog-ledger/kit/testing'
import { loadLedgerPrograms } from '@chronolog-ledger/runtime'
import { proofLines, summarize } from '@chronolog/ui/proofs'
import { ledgerParts, PROVED_PROGRAMS, windowAttestation } from './attestation.js'

const read = (path: string) => readFileSync(new URL('../../../' + path, import.meta.url), 'utf8')
const { book, account, terms, pool, agent } = PROVED_PROGRAMS, id = (of: { readonly id: string }) => fromHex(of.id)
const all = ledgerParts({ book: id(book), account: id(account), terms: id(terms), pool: id(pool), agent: id(agent) }), windows = { account: account.id, terms: terms.id }

describe('what is proved, and what is left to trust', () => {
  it('names only programs that are built here, and only theorems that are proved about what it says', async () => {
    const built = { book: contentRef((await loadLedgerPrograms()).book), account: program('account').id, terms: program('terms').id, pool: program('market').id, agent: program('agent').id }
    for (const [which, now] of Object.entries(built)) expect(toHex(now), `another ${which} is built now: see that its proofs hold, and put its id into PROVED_PROGRAMS`).toBe(PROVED_PROGRAMS[which as keyof typeof built].id)
    const lean = readdirSync(new URL('../../../formal/lean/ChronologLedger/', import.meta.url)).filter(f => f.endsWith('.lean')).map(f => [f.slice(0, -5), read(`formal/lean/ChronologLedger/${f}`)] as const)
    let looked = 0
    for (const part of [...windowAttestation(windows).parts, ...all]) for (const { theorem } of part.gives) {
      const [space, name] = theorem!.includes('.') ? theorem!.split('.') as [string, string] : ['', theorem!]
      // `check:all` proves these files, and fails where one of their theorems rests on another axiom than Lean's three
      if (part.basis === 'rust') {
        const proof = read(`crates/contracts/${space.replace('Proof', '').toLowerCase()}/proof/${space}.lean`)
        expect(proof).toMatch(new RegExp(`^theorem ${name}\\b`, 'mu')); expect(proof).toMatch(new RegExp(`^#print axioms (${space}\\.)?${name}$`, 'mu'))
      } else if (part.basis === 'model') expect(lean.find(([file]) => file === space)?.[1]).toMatch(new RegExp(`^theorem ${name}\\b`, 'mu'))
      else if (part.basis === 'typescript') expect(read('packages/kit/src/review-core.ts')).toMatch(new RegExp(`export function ${name}\\([^{]*\\{\\n\\s+//@ verify`, 'u'))
      else continue
      looked++
    }
    expect(looked).toBeGreaterThan(10)
  })
  it('leaves to trust what no proof here covers', () => {
    expect(windowAttestation(windows).trusted.map(t => t.relied.id)).toEqual(expect.arrayContaining(['window:words', 'window:maker', 'ledger:book', 'device', 'delivery', 'model:is-the-code', 'checker:dafny']))
    const { trusted, closed } = summarize(all)
    expect(trusted.map(t => t.relied.id)).toEqual(expect.arrayContaining(['ledger:told', 'contract:shell', 'compiler:rust', 'model:is-the-code']))
    expect(closed.map(c => c.relied.id)).toEqual(['book:no-more-leaves', 'account:by-leave'])
  })
  it('says nothing for a program that the proofs aren\'t about', () => {
    const other = summarize(ledgerParts({ book: new Uint8Array(32), account: new Uint8Array(32).fill(1) }))
    expect(other.trusted.map(t => t.relied.id)).toEqual(['ledger:told', 'book:no-more-leaves', 'account:by-leave', 'book:unknown', 'account:unknown'])
    expect(proofLines(other).proved).toEqual([])
    expect(proofLines(windowAttestation({ ...windows, account: 'f'.repeat(64) })).proved.join()).not.toContain('within a right')
  })
})
