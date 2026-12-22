import { readFileSync } from 'node:fs'

/** The in-tree build of the CRL interpreter; suites pin it by constructing `CrlWasmInterpreter(binary, CRL_INTERPRETER_SHA256)`. */
export const binary = new Uint8Array(readFileSync(new URL('../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm', import.meta.url)))

/** `chronolog:wasm` invokeJson on a fresh instance, as Chronolog calls it (unmetered here). */
export function nodeInvokeJson(_ref: string, exportName: string, input: unknown): unknown {
  const abi = new WebAssembly.Instance(new WebAssembly.Module(binary)).exports as unknown as
    { memory: WebAssembly.Memory; alloc(n: number): number } & Record<string, (p: number, n: number) => bigint>
  const data = new TextEncoder().encode(JSON.stringify(input))
  const ptr = abi.alloc(data.length)
  new Uint8Array(abi.memory.buffer, ptr, data.length).set(data)
  const out = abi[exportName]!(ptr, data.length)
  return JSON.parse(new TextDecoder().decode(new Uint8Array(abi.memory.buffer, Number(out >> 32n), Number(out & 0xffffffffn))))
}
