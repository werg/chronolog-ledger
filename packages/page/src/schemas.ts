/** Made by `pnpm ui all` from what Lean says of the apps in `formal/pay` (`scripts/wire.ts`). Don't change it here: a test compares the two. */

/** A whole number. As a text where it is too large for one of JavaScript's. */
export type Nat = number | string
/** Bytes, in hex. */
export type Hex = string
export type AccountAside = {
  readonly id: string
  readonly account: Hex
  readonly much: Nat
  readonly use: AccountUse
  readonly until_: string
}
export type AccountCommand = readonly ['pay', Hex, Nat] | readonly ['offer', Nat, Nat, Nat] | readonly ['allow', Hex, Nat, Nat] | readonly ['takeBack', string]
export type AccountState = {
  readonly me: PayPerson
  readonly others: readonly PayPerson[]
  readonly currency: PayCurrency
  readonly quoteCurrency: PayCurrency
  readonly everyday: Nat
  readonly asides: readonly AccountAside[]
  readonly dispute: string | null
  readonly change: string | null
  readonly termsProgram: Hex
  readonly work: Nat
  readonly own: PersonOwn
  readonly today: Nat
}
export type AccountUse = readonly ['offer', Nat] | readonly ['allowance', string]
export type AgentControlCommand = readonly ['fund', Nat] | readonly ['limits', Nat, Nat] | readonly ['pause'] | readonly ['resume'] | readonly ['stop']
export type AgentControlLimits = {
  readonly epochMs: Nat
  readonly maxPerTx: Nat
  readonly longestTaskMs: Nat
  readonly maxEpochDrawdown: Nat
  readonly minRunwayReserve: Nat
  readonly maxComputePerEpoch: Nat
}
export type AgentControlState = {
  readonly logId: Hex
  readonly domainId: string
  readonly meKey: Hex
  readonly owner: boolean
  readonly agentName: string
  readonly account: Hex
  readonly program: Hex
  readonly work: Nat
  readonly own: PersonOwn
  readonly asset: Hex
  readonly unitName: string
  readonly decimals: Nat
  readonly frozen: boolean
  readonly has: Nat
  readonly final: Nat
  readonly promised: Nat
  readonly spent: Nat
  readonly limits: AgentControlLimits
  readonly myHas: Nat
  readonly dispute: string | null
  readonly change: string | null
}
export type BeginCommand = {
  readonly to: string
  readonly much: Nat
  readonly currency: string
}
export type BeginState = {
  readonly owner: boolean
  readonly begun: boolean
  readonly mine: string
  readonly currency: string
  readonly decimals: Nat
}
export type CrossLedgerCommand = readonly ['lock', Nat, Nat, Nat] | readonly ['settle'] | readonly ['reclaim'] | readonly ['refund']
export type CrossLedgerHold = {
  readonly id: string
  readonly account: Hex
  readonly much: Nat
  readonly counterparty: Hex
  readonly until_: string
  readonly expired: boolean
  readonly mine: boolean
}
export type CrossLedgerSide = {
  readonly label: string
  readonly currency: PayCurrency
  readonly own: PersonOwn
  readonly termsProgram: Hex
  readonly termsWork: Nat
  readonly has: Nat
  readonly final: Nat
  readonly dispute: string | null
  readonly change: string | null
}
export type CrossLedgerState = {
  readonly meKey: Hex
  readonly meName: string
  readonly counterpartyKey: Hex
  readonly counterpartyName: string
  readonly counterpartySource: UiNameSource
  readonly giveSide: CrossLedgerSide
  readonly getSide: CrossLedgerSide
  readonly giveHold: CrossLedgerHold | null
  readonly getHold: CrossLedgerHold | null
  readonly today: Nat
}
export type InvitesCommand = readonly ['invite', MembersRole, InvitesUses, InvitesDays] | readonly ['withdraw', string]
export type InvitesDays = 'day' | 'week' | 'month'
export type InvitesInvitation = {
  readonly id: string
  readonly role: MembersRole
  readonly uses: Nat
  readonly used: Nat
  readonly days: Nat
}
export type InvitesState = {
  readonly admin: boolean
  readonly there: readonly InvitesInvitation[]
  readonly made: string | null
}
export type InvitesUses = 'one' | 'ten' | 'hundred'
export type KeeperCommand = readonly ['money', BeginCommand] | readonly ['page', OwnerCommand]
export type KeeperState = {
  readonly money: BeginState
  readonly page: OwnerState
}
export type MembersCommand = readonly ['remove', string] | readonly ['role', string, MembersRole]
export type MembersPerson = {
  readonly who: string
  readonly name: string
  readonly role: MembersRole
}
export type MembersRole = 'administrator' | 'writer' | 'reader'
export type MembersState = {
  readonly admin: boolean
  readonly people: readonly MembersPerson[]
}
export type OwnerCommand = readonly ['people', MembersCommand] | readonly ['invites', InvitesCommand] | readonly ['release', ReleasesCommand]
export type OwnerState = {
  readonly people: MembersState
  readonly invites: InvitesState
  readonly release: ReleasesState
}
export type PayCurrency = {
  readonly name: string
  readonly logId: Hex
  readonly domainId: string
  readonly asset: Hex
  readonly decimals: Nat
}
export type PayPayment = {
  readonly to: Hex
  readonly much: Nat
}
export type PayPerson = {
  readonly key: Hex
  readonly id: string
  readonly name: string
  readonly source: UiNameSource
  readonly has: Nat
  readonly final: Nat
}
export type PayState = {
  readonly me: PayPerson
  readonly others: readonly PayPerson[]
  readonly currency: PayCurrency
  readonly own: PersonOwn
  readonly dispute: string | null
  readonly change: string | null
}
export type PeopleCommand = {
  readonly key: string
  readonly name: string
}
export type PeoplePerson = {
  readonly who: string
  readonly key: string
  readonly name: string
}
export type PeopleState = {
  readonly people: readonly PeoplePerson[]
  readonly mine: string
}
export type PersonOwn = {
  readonly program: Hex
  readonly work: Nat
  readonly begun: boolean
}
export type PocketCommand = readonly ['pay', PayPayment] | readonly ['allow', Nat, Nat, Nat] | readonly ['stop', string]
export type PocketRight = {
  readonly id: string
  readonly key: Hex
  readonly each: Nat
  readonly left: Nat
  readonly rest: Nat
  readonly here: boolean
  readonly live: boolean
  readonly until_: string
}
export type PocketState = {
  readonly pay: PayState
  readonly device: Hex
  readonly today: Nat
  readonly rights: readonly PocketRight[]
}
export type PoolCommand = readonly ['swap', Nat, Nat, Nat] | readonly ['leave', Nat] | readonly ['collect']
export type PoolPoolAsset = {
  readonly name: string
  readonly asset: Hex
  readonly decimals: Nat
  readonly poolHas: Nat
  readonly myHas: Nat
  readonly myFinal: Nat
}
export type PoolState = {
  readonly logId: Hex
  readonly domainId: string
  readonly meKey: Hex
  readonly meName: string
  readonly poolId: Hex
  readonly poolProgram: Hex
  readonly work: Nat
  readonly own: PersonOwn
  readonly assetA: PoolPoolAsset
  readonly assetB: PoolPoolAsset
  readonly shareAsset: Hex
  readonly totalShares: Nat
  readonly myShares: Nat
  readonly myFinalShares: Nat
  readonly dispute: string | null
  readonly change: string | null
  readonly waitDays: Nat | null
  readonly waiting: PoolWaiting | null
}
export type PoolWaiting = {
  readonly ticket: Hex
  readonly getsA: Nat
  readonly getsB: Nat
  readonly by_: string
  readonly ready: boolean
}
export type ReleasesCommand = readonly ['take', string, string] | readonly ['leave', string]
export type ReleasesState = {
  readonly admin: boolean
  readonly now: string
  readonly waits: ReleasesWaiting | null
}
export type ReleasesWaiting = {
  readonly release: string
  readonly words: string
  readonly by_: string
  readonly name: string
  readonly changes: boolean
}
export type SharedCommand = readonly ['pay', Hex, Nat] | readonly ['agree', string] | readonly ['takeBack', string] | readonly ['putIn', Nat]
export type SharedPerson = {
  readonly key: Hex
  readonly id: string
  readonly name: string
  readonly source: UiNameSource
}
export type SharedState = {
  readonly logId: Hex
  readonly domainId: string
  readonly meKey: Hex
  readonly accountName: string
  readonly account: Hex
  readonly program: Hex
  readonly work: Nat
  readonly own: PersonOwn
  readonly asset: Hex
  readonly unitName: string
  readonly decimals: Nat
  readonly has: Nat
  readonly final: Nat
  readonly lacks: Nat
  readonly people: readonly SharedPerson[]
  readonly waiting: readonly SharedWaiting[]
  readonly myHas: Nat
  readonly dispute: string | null
  readonly change: string | null
}
export type SharedWaiting = {
  readonly id: string
  readonly word: Hex
  readonly once: Hex
  readonly fuel: Nat
  readonly to: Hex
  readonly much: Nat
  readonly until_: string
  readonly said: string
  readonly mine: boolean
  readonly lacks: Nat
  readonly over: boolean
}
export type UiNameSource = readonly ['contacts'] | readonly ['directory'] | readonly ['issuer'] | readonly ['app'] | readonly ['selfDeclared', string]
