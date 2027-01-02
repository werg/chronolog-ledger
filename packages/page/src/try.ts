/** A ledger for trying an app that pays (`buildTry`, `over`): the first of the two people has 50 points at the start. */
import { contentRef, fromHex, principalId, toHex } from '@chronolog-ledger/core'
import { acting, asset, draw, group, idOf, newAccount, newAgent, newOnce, newPool, openPool, pay, personOf, rules as accountRules, signDrawn, type IntentPlan } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, ledgerSettings, LedgerSession } from '@chronolog-ledger/runtime/page'
import { several } from '@chronolog/ui/device'
import type { TryWorld } from '@chronolog/ui/try'
import { ofAccount, ofAgent, ofCrossLedger, ofLedger, ofPool, ofShared, type About, type AgentAbout, type Passkey, type PoolAbout, type SharedAbout } from './app.js'
import type { WorkerContext } from './worker.js'

const SHOP = 'shop'
/** `rules` and `book`: the ledger's programs (`loadLedgerPrograms`). `accounts`: `account.wasm`, under which what somebody has lies in their account. `contract`: `market.wasm` when trying `Pool`, `agent.wasm` for `AgentControl`, `terms.wasm` for `Account` and `Wallet`. `passkey`: the first person's money is their passkey's, and their device hands it over once it knows the key. `module`: which app it is for. */
export const over = ({ rules, book, accounts, contract, passkey }: { readonly rules: Uint8Array; readonly book: Uint8Array; readonly accounts: Uint8Array; readonly contract?: Uint8Array; readonly passkey?: Uint8Array }, module: string): TryWorld => ({
  // `Wallet` and `CrossLedger` are tried over two ledgers of one log
  settings: order => ({ ...ledgerSettings(order), ...(module === 'Wallet' || module === 'CrossLedger') && ledgerSettings(order, { domain: SHOP }) }),
  async setUp(app, people) {
    const who = people.map(p => principalId(p.publicKey)), accountProgram = contentRef(accounts), ledger = LedgerSession.on(app, { accountProgram }), ref = { logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }
    const points = asset(ref, who[0]!, { name: 'points', decimals: 2, supply: 'fixed' })
    const gold = asset(ref, who[1]!, { name: 'gold', decimals: 2, supply: 'fixed' })
    const resources = [points, gold].map(({ definition: { issuerPrincipalId: issuer, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest } }) => ({ issuer, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest }))
    const isPool = module === 'Pool', isAgent = module === 'AgentControl', isShared = module === 'Shared', isCross = module === 'CrossLedger'
    const setsAside = module === 'Account' || module === 'Wallet' || isCross
    if ((isPool || isAgent || setsAside) && !contract) throw new Error(`Trying ${module} needs its contract`)
    const contracts = [accounts, ...contract ? [contract] : []], mine = (i: number) => personOf(accountProgram, who[i]!).at
    await ledger.bind({ rules, book, contracts }, {
      resources,
      accounts: isPool
        ? [
            { owner: mine(0), resourceId: points.resourceId, amount: 5000n },
            { owner: mine(0), resourceId: gold.resourceId, amount: 5000n },
            { owner: mine(1), resourceId: points.resourceId, amount: 2000n },
            { owner: mine(1), resourceId: gold.resourceId, amount: 2000n },
          ]
        : [{ owner: mine(0), resourceId: points.resourceId, amount: 5000n }, { owner: mine(1), resourceId: gold.resourceId, amount: 1000n }],
    })
    const stamps = asset({ ...ref, domainId: SHOP }, who[0]!, { name: 'stamps', decimals: 2, supply: 'fixed' })
    if (module === 'Wallet' || isCross) {
      const { issuerPrincipalId: issuer, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest } = stamps.definition
      await LedgerSession.on(app, { domain: SHOP }).bind({ rules, book, contracts }, { resources: [{ issuer, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest }], accounts: [{ owner: mine(0), resourceId: stamps.resourceId, amount: 900n }, { owner: mine(1), resourceId: stamps.resourceId, amount: 2500n }] })
    }
    /** Entered by the device whose key signs it. */
    const does = async (plan: IntentPlan, key: Uint8Array): Promise<void> => {
      const terms = { ...await ledger.terms(), author: principalId(key) }, drawn = await draw(terms, { ...plan, once: { id: newOnce() } }, below => ledger.needs(below))
      await ledger.submit(signDrawn(terms, drawn, []), { commandId: toHex(drawn.deal.once.id), keys: [key], approved: idOf(drawn) })
    }
    const device = people[0]!.publicKey
    /** Their account, on the word of the key: what the plan takes from there. */
    const from = async (key: Uint8Array) => acting(await ledger.personOf(key), { signers: [key] })
    let poolAbout: PoolAbout | null = null
    if (isPool && contract) {
      const marketId = contentRef(contract)
      const pool = newPool(marketId, who[0]!), poolId = pool.asks![0]!.at, share = asset(ref, poolId, { name: 'pool-share', decimals: 2 })
      await does(pool, device)
      await does(openPool({ at: poolId, program: marketId }, share, await from(who[0]!), [{ resourceId: points.resourceId, amount: 1000n }, { resourceId: gold.resourceId, amount: 1000n }]), device)
      poolAbout = {
        accountProgram, poolId, poolProgram: marketId,
        assetA: { name: 'points', asset: points.resourceId },
        assetB: { name: 'gold', asset: gold.resourceId },
        people: [{ key: who[0]!, name: 'Ada' }, { key: who[1]!, name: 'Bea' }],
      }
    }
    const about = async (): Promise<About> => ({ accountProgram, currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0]!, name: 'Ada' }, { key: who[1]!, name: 'Bea' }] })
    let agentAbout: AgentAbout | null = null
    if (isAgent && contract) {
      const program = contentRef(contract), limits = { minRunwayReserve: 200n, maxPerTx: 500n, maxEpochDrawdown: 1000n, maxComputePerEpoch: 500n, epochMs: 86_400_000n, longestTaskMs: 604_800_000n }
      const agent = newAgent(program, { owner: who[0]!, agent: who[1]!, asset: points.resourceId, computeProviders: [], verifiers: [], ...limits, initialFunding: { from: await from(who[0]!), amount: 1000n } })
      await does(agent, device)
      agentAbout = { ...await about(), agentId: agent.asks![0]!.at, agentProgram: program, name: 'Travel agent' }
    }
    let sharedAbout: SharedAbout | null = null
    if (isShared) {
      // Both of them have to agree
      const both = newAccount(accountProgram, accountRules(group(2, who[0]!, who[1]!)))
      await does(pay({ from: await from(who[0]!), to: both, resourceId: points.resourceId, amount: 1000n }), device)
      sharedAbout = { ...await about(), accountId: both.at, name: 'Household' }
    }
    const used = async (key: Uint8Array): Promise<void> => {
      who[0] = principalId(key)
      await does(pay({ from: await from(principalId(device)), to: mine(0), resourceId: points.resourceId, amount: 5000n }), device)
    }
    return (context, later) => {
      const theirs: Passkey | undefined = passkey && context.app === app ? { key: null, used } : undefined
      if (poolAbout) return ofPool(async () => poolAbout, theirs)(context, later)
      if (sharedAbout) return ofShared(async () => sharedAbout, theirs)(context, later)
      if (agentAbout) return ofAgent(async () => agentAbout, theirs)(context, later)
      if (isCross) {
        const termsProgram = contentRef(contract!)
        return ofCrossLedger(async () => ({
          counterparty: context.app === app ? { key: who[1]!, name: 'Bea' } : { key: who[0]!, name: 'Ada' },
          meName: context.app === app ? 'Ada' : 'Bea',
          giveSide: context.app === app
            ? { label: 'Club', domain: LEDGER_DOMAIN, accountProgram, termsProgram, currency: { name: 'points', asset: points.resourceId } }
            : { label: 'Shop', domain: SHOP, accountProgram, termsProgram, currency: { name: 'stamps', asset: stamps.resourceId } },
          getSide: context.app === app
            ? { label: 'Shop', domain: SHOP, accountProgram, termsProgram, currency: { name: 'stamps', asset: stamps.resourceId } }
            : { label: 'Club', domain: LEDGER_DOMAIN, accountProgram, termsProgram, currency: { name: 'points', asset: points.resourceId } },
        }), theirs)(context, later)
      }
      if (module === 'Wallet') {
        const over = (currency: About['currency']) => ofAccount(async () => ({ ...await about(), currency, quoteCurrency: currency, everyday: 2000n, termsProgram: contentRef(contract!) }), theirs)
        // The same each time that it is asked: for another context it would open that ledger anew, and forget what is on its way
        const those = [{ name: 'Club', context, world: over({ name: 'points', asset: points.resourceId }) }, { name: 'Shop', context: { ...context, domain: SHOP }, world: over({ name: 'stamps', asset: stamps.resourceId }) }]
        return several<WorkerContext>(async () => those)(context, later)
      }
      return module === 'Account' ? ofAccount(async () => ({ ...await about(), quoteCurrency: { name: 'gold', asset: gold.resourceId }, everyday: 2000n, termsProgram: contentRef(contract!) }), theirs)(context, later) : ofLedger(about, theirs)(context, later)
    }
  },
})
