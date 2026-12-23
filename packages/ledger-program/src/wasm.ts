/// <reference lib="dom" />
/** A module of ours that takes bytes at `alloc` and gives bytes back. */
export type Exports = { memory: WebAssembly.Memory; alloc(n: number): number } & Record<string, (...x: number[]) => bigint | number>
export function put(e: Exports, data: Uint8Array): number {
  const at = e.alloc(data.length) >>> 0
  // Memory that grew is another buffer
  new Uint8Array(e.memory.buffer, at, data.length).set(data)
  return at
}
export function taken(e: Exports, out: bigint | number): Uint8Array {
  const at = BigInt(out)
  return new Uint8Array(e.memory.buffer, Number(at >> 32n), Number(at & 0xffffffffn)).slice()
}
