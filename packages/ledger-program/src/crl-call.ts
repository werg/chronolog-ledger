import {
  asRecord, bytes, decodeLedgerCbor, encodeLedgerCbor, expectTag, fromHex, HostFaultError, record, toHex, U64_MAX, uint,
} from '@chronolog-ledger/core'
import {
  encodeProgram, encodeTransitionContext, type MeteredEvaluation, type Program, type runProgram, type TransitionContext,
} from '@chronolog-ledger/crl-ref'

/** The canonical `eval_crl` request: program, transition context, redeemer bytes and fuel limit. */
export function encodeCrlRequest(program: Program, ctx: TransitionContext, redeemerBytes: Uint8Array,
  fuelLimit = U64_MAX): Uint8Array {
  const fuel = uint(fuelLimit)
  const ast = decodeLedgerCbor(encodeProgram(program))
  const context = decodeLedgerCbor(encodeTransitionContext(ctx))
  return encodeLedgerCbor(record({ program: ast, context, redeemer: bytes(redeemerBytes), fuelLimit: fuel }))
}

/** Code for an invocation that exhausts the interpreter's fixed arena. Exhaustion is a pure function
 * of the request bytes under the pinned module, so it is a deterministic refusal charged the whole
 * fuel limit, never a host fault. */
export const CRL_ARENA_EXHAUSTED = 'resource:arena_exhausted'

function unsupported(): never { throw new HostFaultError('unexpected CRL interpreter response') }

/** Decode an `eval_crl` response whose request carried `fuelLimit`. */
export function decodeCrlResponse(out: Uint8Array, fuelLimit: bigint): MeteredEvaluation {
  const r = asRecord(decodeLedgerCbor(out, 256))
  const fuelUsed = expectTag(r.fuelUsed, 'uint').value
  if (Object.keys(r).length !== 4 || fuelUsed > fuelLimit) unsupported()
  if (expectTag(r.ok, 'bool').value) {
    expectTag(r.code, 'null')
    const value = asRecord(r.result!)
    if (Object.keys(value).length !== 1 || expectTag(value.tag, 'text').value !== 'accept') unsupported()
    return { ok: true, value: { tag: 'accept' }, fuelUsed }
  }
  expectTag(r.result, 'null')
  return { ok: false, code: expectTag(r.code, 'text').value, fuelUsed }
}

/** The kernel's step interface over an evaluation: done (accept/reject) or fuel exhausted. */
export function toRunResult(r: MeteredEvaluation, limit: bigint): ReturnType<typeof runProgram> {
  const steps = r.fuelUsed
  if (r.ok) return { result: { tag: 'done', outcome: r.value }, steps }
  if ((r.code === 'fuel:exhausted' || r.code === CRL_ARENA_EXHAUSTED) && steps === limit)
    return { result: { tag: 'fuelExhausted' }, steps }
  const match = /^predicate:rejected\((\d+)\)$/.exec(r.code)
  if (match && Number(match[1]) <= 0xffffffff)
    return { result: { tag: 'done', outcome: { tag: 'reject', code: Number(match[1]) } }, steps }
  throw new HostFaultError('unexpected interpreter result for checked invocation ' + r.code)
}

/** `chronolog:wasm`'s JSON call (`invokeJson`). */
export type InvokeJson = (wasmRef: string, exportName: string, input: unknown) => unknown

/**
 * The pinned interpreter through Chronolog's `chronolog:wasm` JSON call: request and response are
 * hex CBOR (`eval_crl_json`). The call is metered by Chronolog (wasm fuel charged to the fact).
 *
 * A trap is arena exhaustion: the pinned module traps only through its allocator (or its panic
 * handler, unreachable for a checked program within the static bounds), so it is a function of the
 * request bytes and every replica refuses alike. Chronolog's own fuel and stack exhaustion are not
 * traps: they end the whole fact (`vm:fuel_exhausted`, `vm:stack_exhausted`) and are rethrown.
 * TODO(upstream: a byte-ABI wasm invoke that reports traps by kind; then call `eval_crl` and read
 * `arena_status`).
 */
export function crlViaInvokeJson(invokeJson: InvokeJson, wasmRef: string) {
  return {
    evalRequest(request: Uint8Array, fuelLimit: bigint): MeteredEvaluation {
      let out: unknown
      try {
        out = invokeJson(wasmRef, 'eval_crl_json', toHex(request))
      } catch (error) {
        const message = String((error as { message?: unknown } | null)?.message ?? error)
        if (/unreachable/i.test(message)) return { ok: false, code: CRL_ARENA_EXHAUSTED, fuelUsed: fuelLimit }
        throw error
      }
      if (typeof out !== 'string' || !/^(?:[0-9a-f]{2})*$/.test(out)) unsupported()
      return decodeCrlResponse(fromHex(out), fuelLimit)
    },
    runProgram(program: Program, ctx: TransitionContext, redeemer: Uint8Array, limit: bigint) {
      return toRunResult(this.evalRequest(encodeCrlRequest(program, ctx, redeemer, limit), limit), limit)
    },
  }
}
