import { describe, expect, it } from 'vitest'
import { equalBytes, sha256, statementDigest, utf8, verifyMLDSA65Sync } from '@chronolog-ledger/core'
import { TEST_LEDGER, testSigner } from './testing.js'
import {
  PROVED_RUN_STATEMENT_TYPE, ProvedRunStatement, provedRunAt, provedRunStatement,
  recordProvedRun, shardOutputsDigest, signProvedRun, zkRunPlace,
} from './zk.js'

describe('L2 ZK settlement primitives (packages/kit/src/zk.ts)', () => {
  const contract = new Uint8Array(32).fill(0x11)
  const run = new Uint8Array(32).fill(0x22)
  const program = new Uint8Array(32).fill(0x33)
  const [v1, v2] = [testSigner('verifier-1'), testSigner('verifier-2')]

  it('derives domain-separated replay-proof zkRunPlace commitments', () => {
    const q = utf8('question-1')
    const p1 = zkRunPlace(TEST_LEDGER, contract, 'eval/v1', q)
    const p2 = zkRunPlace(TEST_LEDGER, contract, 'eval/v1', q)
    const otherDomain = zkRunPlace({ ...TEST_LEDGER, domainId: 'other' }, contract, 'eval/v1', q)
    const otherContract = zkRunPlace(TEST_LEDGER, new Uint8Array(32).fill(0x99), 'eval/v1', q)
    const otherTag = zkRunPlace(TEST_LEDGER, contract, 'eval/v2', q)
    const otherQuestion = zkRunPlace(TEST_LEDGER, contract, 'eval/v1', utf8('question-2'))

    expect(p1).toHaveLength(32)
    expect(equalBytes(p1, p2)).toBe(true)
    expect(equalBytes(p1, otherDomain)).toBe(false)
    expect(equalBytes(p1, otherContract)).toBe(false)
    expect(equalBytes(p1, otherTag)).toBe(false)
    expect(equalBytes(p1, otherQuestion)).toBe(false)
  })

  it('encodes, signs, and verifies ProvedRunStatement with 1 or M-of-N ML-DSA-65 verifiers', () => {
    const place = zkRunPlace(TEST_LEDGER, contract, 'score', utf8('q'))
    const stmt = provedRunStatement({ run, program, place, output: '{"score":950000}', fuelUsed: 72_734n })
    expect(equalBytes(stmt.outputHash, sha256(utf8('{"score":950000}')))).toBe(true)

    const signed = signProvedRun(TEST_LEDGER, stmt, [v1, v2])
    expect(equalBytes(signed.core.typeId, PROVED_RUN_STATEMENT_TYPE)).toBe(true)
    expect(signed.signatures).toHaveLength(2)
    const digest = statementDigest(signed.core)
    const keys = new Map([v1, v2].map(s => [Buffer.from(s.principalId).toString('hex'), s.publicKey]))
    for (let i = 0; i < signed.core.signers.length; i++) {
      const pk = keys.get(Buffer.from(signed.core.signers[i]!).toString('hex'))!
      expect(verifyMLDSA65Sync(pk, digest, signed.signatures[i]!)).toBe(true)
    }
    expect(ProvedRunStatement.decode(signed.core.payload)).toEqual(stmt)
  })

  it('builds deterministic checker-account recording plans and shard output digests', () => {
    const checkers = { at: contract, program }
    const out = utf8('verified-output')
    const p1 = recordProvedRun(checkers, { signers: [v1.principalId] }, run, out)
    const p2 = recordProvedRun(checkers, { signers: [v1.principalId] }, run, out)
    expect(p1.once?.id).toEqual(p2.once?.id)
    expect(provedRunAt(checkers, run).at).toEqual(contract)

    const d1 = shardOutputsDigest([utf8('a'), utf8('b')])
    const d2 = shardOutputsDigest([utf8('ab')])
    expect(d1).toHaveLength(32)
    expect(equalBytes(d1, d2)).toBe(false)
  })
})
