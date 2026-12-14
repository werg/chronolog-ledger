declare module 'chronolog:wasm' {
  export function invokeJson(wasmRef: string, exportName: string, input: unknown): unknown
}
declare module 'chronolog:crypto' {
  export function verifyMLDSA65(publicKeyHex: string, message: string, signatureHex: string): boolean
}
