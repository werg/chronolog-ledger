export type Bytes32 = Uint8Array
export type U64 = bigint

export class HostFaultError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options)
    this.name = 'HostFaultError'
  }
}
