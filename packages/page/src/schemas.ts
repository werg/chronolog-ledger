/**
 * Strictly typed wire schemas matching the Lean `State` structs in `formal/pay/` (`Pay`, `Account`, `Pool`,
 * `AgentControl`, `Shared`, `Pocket`, `CrossLedger`). Uses `type` aliases so every schema is structurally
 * assignable to `@chronolog/ui`'s `Data` record type while keeping TypeScript `known()` adapters checked.
 */

export type WireNat = number | string
export type WireNameSource = readonly ['directory'] | readonly ['selfDeclared', string]

export type WireOwnAccount = {
  readonly program: string
  readonly work: number
  readonly begun: boolean
}

export type WirePerson = {
  readonly key: string
  readonly id: string
  readonly name: string
  readonly source: WireNameSource
  readonly has: WireNat
  readonly final: WireNat
}

export type WireCurrency = {
  readonly name: string
  readonly logId: string
  readonly domainId: string
  readonly asset: string
}

export type WireBanners = {
  readonly dispute: string | null
  readonly change: string | null
}

/** Mirrors `Pay.State` (`formal/pay/Pay.lean`). */
export type PayWireState = WireBanners & {
  readonly me: WirePerson
  readonly others: readonly WirePerson[]
  readonly currency: WireCurrency
  readonly own: WireOwnAccount
}

export type WireAsideUse = readonly ['offer', WireNat] | readonly ['allowance', string]

export type WireAside = {
  readonly id: string
  readonly account: string
  readonly much: WireNat
  readonly use: WireAsideUse
  readonly until_: string
}

/** Mirrors `Account.State` (`formal/pay/Account.lean`). */
export type AccountWireState = PayWireState & {
  readonly everyday: WireNat
  readonly quoteCurrency: WireCurrency
  readonly asides: readonly WireAside[]
  readonly termsProgram: string
  readonly work: number
  readonly today: number
}

export type WirePoolAsset = {
  readonly name: string
  readonly asset: string
  readonly poolHas: WireNat
  readonly myHas: WireNat
  readonly myFinal: WireNat
}

export type WirePoolWaiting = {
  readonly ticket: string
  readonly getsA: WireNat
  readonly getsB: WireNat
  readonly by_: string
  readonly ready: boolean
}

/** Mirrors `Pool.State` (`formal/pay/Pool.lean`). */
export type PoolWireState = WireBanners & {
  readonly logId: string
  readonly domainId: string
  readonly meKey: string
  readonly meName: string
  readonly waitDays: WireNat | null
  readonly waiting: WirePoolWaiting | null
  readonly poolId: string
  readonly poolProgram: string
  readonly work: number
  readonly own: WireOwnAccount
  readonly assetA: WirePoolAsset
  readonly assetB: WirePoolAsset
  readonly shareAsset: string
  readonly totalShares: WireNat
  readonly myShares: WireNat
  readonly myFinalShares: WireNat
}

export type WireAgentLimits = {
  readonly epochMs: WireNat
  readonly maxPerTx: WireNat
  readonly longestTaskMs: WireNat
  readonly maxEpochDrawdown: WireNat
  readonly minRunwayReserve: WireNat
  readonly maxComputePerEpoch: WireNat
}

/** Mirrors `AgentControl.State` (`formal/pay/AgentControl.lean`). */
export type AgentWireState = WireBanners & {
  readonly logId: string
  readonly domainId: string
  readonly meKey: string
  readonly owner: boolean
  readonly agentName: string
  readonly account: string
  readonly program: string
  readonly work: number
  readonly asset: string
  readonly unitName: string
  readonly frozen: boolean
  readonly has: WireNat
  readonly final: WireNat
  readonly promised: WireNat
  readonly spent: WireNat
  readonly limits: WireAgentLimits
  readonly myHas: WireNat
  readonly own: WireOwnAccount
}

export type WireSharedPerson = {
  readonly key: string
  readonly id: string
  readonly name: string
  readonly source: WireNameSource
}

export type WireSharedWaiting = {
  readonly id: string
  readonly word: string
  readonly once: string
  readonly fuel: number
  readonly to: string
  readonly much: WireNat
  readonly until_: string
  readonly said: string
  readonly mine: boolean
  readonly lacks: WireNat
  readonly over: boolean
}

/** Mirrors `Shared.State` (`formal/pay/Shared.lean`). */
export type SharedWireState = WireBanners & {
  readonly logId: string
  readonly domainId: string
  readonly meKey: string
  readonly accountName: string
  readonly account: string
  readonly program: string
  readonly work: number
  readonly asset: string
  readonly unitName: string
  readonly has: WireNat
  readonly final: WireNat
  readonly lacks: WireNat
  readonly waiting: readonly WireSharedWaiting[]
  readonly myHas: WireNat
  readonly own: WireOwnAccount
  readonly people: readonly WireSharedPerson[]
}

export type WirePocketRight = {
  readonly id: string
  readonly key: string
  readonly each: WireNat
  readonly left: WireNat
  readonly rest: WireNat
  readonly here: boolean
  readonly live: boolean
  readonly until_: string
}

/** Mirrors `Pocket.State` (`formal/pay/Pocket.lean`). */
export type PocketWireState = {
  readonly pay: PayWireState
  readonly device: string
  readonly today: number
  readonly rights: readonly WirePocketRight[]
}

export type WireCrossSide = {
  readonly label: string
  readonly currency: WireCurrency
  readonly own: WireOwnAccount
  readonly termsProgram: string
  readonly termsWork: number
  readonly has: WireNat
  readonly final: WireNat
  readonly dispute: string | null
  readonly change: string | null
}

export type WireCrossHold = {
  readonly id: string
  readonly account: string
  readonly much: WireNat
  readonly counterparty: string
  readonly until_: string
  readonly expired: boolean
  readonly mine: boolean
}

/** Mirrors `CrossLedger.State` (`formal/pay/CrossLedger.lean`). */
export type CrossLedgerWireState = {
  readonly meKey: string
  readonly meName: string
  readonly counterpartyKey: string
  readonly counterpartyName: string
  readonly counterpartySource: WireNameSource
  readonly giveSide: WireCrossSide
  readonly getSide: WireCrossSide
  readonly giveHold: WireCrossHold | null
  readonly getHold: WireCrossHold | null
  readonly today: number
}
