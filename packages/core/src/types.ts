import type { createLogIdentity } from '@chronolog/peer-session'

export type Bytes32 = Uint8Array
export type U64 = bigint
export type LogIdentity = ReturnType<typeof createLogIdentity>

export class HostFaultError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options)
    this.name = 'HostFaultError'
  }
}
