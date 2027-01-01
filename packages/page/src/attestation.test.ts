import { readdirSync, readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { toHex } from '@chronolog-ledger/core'
import { program } from '@chronolog-ledger/kit/testing'
import { attestationLines, pageAttestation, PROVED_PROGRAMS, summarize, windowAttestation, type Part, type Running } from './attestation.js'

const read = (path: string) => readFileSync(new URL('../../../' + path, import.meta.url), 'utf8')
const running: Running = { release: { module: 'Pay', releaseHash: 'a'.repeat(64), theorems: ['Pay.keeps'] }, strict: true, plain: true, ledger: PROVED_PROGRAMS }, left = (r: Running) => pageAttestation(r).trusted.map(t => t.relied.id)

describe('what is proved, and what is left to trust', () => {
  it('names only programs that are built here, and only theorems that are proved about what it says', () => {
    for (const name of ['account', 'terms'] as const) expect(toHex(program(name).id), `another ${name}.wasm is built now: see that its proofs hold, and put its id into PROVED_PROGRAMS`).toBe(PROVED_PROGRAMS[name])
    const lean = readdirSync(new URL('../../../formal/lean/ChronologLedger/', import.meta.url)).filter(f => f.endsWith('.lean')).map(f => [f.slice(0, -5), read(`formal/lean/ChronologLedger/${f}`)] as const)
    let looked = 0
    for (const part of [...windowAttestation(PROVED_PROGRAMS).parts, ...pageAttestation(running).parts]) for (const { theorem } of part.gives) {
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
    expect(looked).toBeGreaterThan(5)
  })
  it('leaves the same to trust whoever reads it: no proof here covers the device, the delivery or what turns source into programs', () => {
    expect(left(running)).toEqual(expect.arrayContaining(['device', 'delivery', 'translator:lean-js', 'compiler:rust', 'model:is-the-code', 'contract:shell', 'guard:numbers']))
    expect(windowAttestation(PROVED_PROGRAMS).trusted.map(t => t.relied.id)).toEqual(expect.arrayContaining(['window:words', 'device', 'delivery', 'model:is-the-code', 'checker:dafny']))
  })
  it('says more is trusted where less is done', () => {
    expect(left(running)).not.toContain('translator:shortcuts')
    expect(left({ ...running, strict: false })).toContain('translator:shortcuts')
    expect(left({ ...running, plain: false })).toContain('components')
  })
  it('says nothing for a program that the proofs aren\'t about', () => {
    const other = windowAttestation({ account: 'f'.repeat(64), terms: PROVED_PROGRAMS.terms })
    expect(other.trusted.map(t => t.relied.id)).toEqual(expect.arrayContaining(['account:unknown', 'account:by-leave']))
    expect(attestationLines(other).proved.join()).not.toContain('within a right')
  })
  it('takes a test for no proof, and no part for its own witness', () => {
    const wants = { id: 'x', says: 'that' }, part = (name: string, more: Partial<Part>): Part => ({ name, hash: null, basis: 'bytes', gives: [], relies: [], ...more })
    const x = (theorem: string | null) => ({ id: 'x', says: 'that', theorem })
    const trusts = (...parts: Part[]) => summarize(parts).trusted.find(t => t.relied.id === 'x')
    expect(trusts(part('a', { relies: [wants] }), part('b', { basis: 'tests', gives: [x(null)] }))).toMatchObject({ parts: ['a'], tested: true })
    expect(trusts(part('a', { relies: [wants], gives: [x('t')] }))).toMatchObject({ parts: ['a'], tested: false })
    expect(trusts(part('a', { relies: [wants] }), part('b', { gives: [x('t')] }))).toBeUndefined()
  })
})
