/** A ledger for trying an app that pays (`buildTry`, `over`): the first of the two people has 50 points at the start. */
import { contentRef, fromHex, principalId, thingId, toHex, txId } from '@chronolog-ledger/core'
import { asset, drawUp, group, newAccount, newAgent, newOnce, newPool, openPool, pay, rules as accountRules } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerPageTopics, LedgerSession } from '@chronolog-ledger/runtime/page'
import type { TryWorld } from '@chronolog-ledger/ui/try'
import { ofAccount, ofAgent, ofLedger, ofPool, ofShared, type About, type AgentAbout, type Passkey, type PoolAbout, type SharedAbout } from './app.js'

/** `rules`: the ledger's program (`loadLedgerProgram`). `contract`: `market.wasm` when trying `Pool`, `agent.wasm` for `AgentControl`, `account.wasm` for `Shared`. `passkey`: the first person's money is their passkey's, and their device hands it over once it knows the key. `module`: which app it is for. */
export const over = ({ rules, contract, passkey }: { readonly rules: Uint8Array; readonly contract?: Uint8Array; readonly passkey?: Uint8Array }, module: string): TryWorld => ({
  domains: [{ domain: LEDGER_DOMAIN, topics: Object.keys(ledgerPageTopics()), factFuel: LEDGER_FACT_FUEL }],
  async setUp(app, people) {
    const who = people.map(p => principalId(p.publicKey)), ledger = LedgerSession.on(app), ref = { logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }
    const points = asset(ref, who[0]!, { name: 'points', decimals: 2, supply: 'fixed' })
    const gold = asset(ref, who[1]!, { name: 'gold', decimals: 2, supply: 'fixed' })
    const resources = [points, gold].map(({ definition: { issuerPrincipalId: issuer, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest } }) => ({ issuer, kind, salt, displayDecimals, freezer, mintedBy, maxSupply, metadataDigest }))
    const isPool = module === 'Pool', isAgent = module === 'AgentControl', isShared = module === 'Shared'
    if ((isPool || isAgent || isShared) && !contract) throw new Error(`Trying ${module} needs its contract`)
    await ledger.bind(rules, {
      programs: contract ? [contract] : [],
      resources,
      accounts: isPool
        ? [
            { owner: who[0]!, resourceId: points.resourceId, amount: 5000n },
            { owner: who[0]!, resourceId: gold.resourceId, amount: 5000n },
            { owner: who[1]!, resourceId: points.resourceId, amount: 2000n },
            { owner: who[1]!, resourceId: gold.resourceId, amount: 2000n },
          ]
        : [{ owner: who[0]!, resourceId: points.resourceId, amount: 5000n }, { owner: who[1]!, resourceId: gold.resourceId, amount: 1000n }],
    })
    let poolAbout: PoolAbout | null = null
    if (isPool && contract) {
      const marketId = contentRef(contract), terms = await ledger.terms()
      const begin = drawUp(terms, { ...newPool(marketId, who[0]!), once: { id: newOnce() } })
      await ledger.submit({ intent: { body: begin.body, signatures: [null] } }, { commandId: toHex(begin.body.once.id), keys: [people[0]!.publicKey], approved: txId(begin.body) })
      const poolId = thingId(txId(begin.body), 0), share = asset(ref, poolId, { name: 'pool-share', decimals: 2 })
      const opened = drawUp(terms, { ...openPool({ thing: poolId, program: marketId }, share, who[0]!, [{ resourceId: points.resourceId, amount: 1000n }, { resourceId: gold.resourceId, amount: 1000n }]), once: { id: newOnce() } })
      await ledger.submit({ intent: { body: opened.body, signatures: [null] } }, { commandId: toHex(opened.body.once.id), keys: [people[0]!.publicKey], approved: txId(opened.body) })
      poolAbout = {
        poolId, poolProgram: marketId,
        assetA: { name: 'points', asset: points.resourceId },
        assetB: { name: 'gold', asset: gold.resourceId },
        people: [{ key: who[0]!, name: 'Ada' }, { key: who[1]!, name: 'Bea' }],
      }
    }
    const about = async (): Promise<About> => ({ currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0]!, name: 'Ada' }, { key: who[1]!, name: 'Bea' }] })
    let agentAbout: AgentAbout | null = null
    if (isAgent && contract) {
      const program = contentRef(contract), limits = { minRunwayReserve: 200n, maxPerTx: 500n, maxEpochDrawdown: 1000n, maxComputePerEpoch: 500n, epochMs: 86_400_000n, longestTaskMs: 604_800_000n }
      const { body } = drawUp(await ledger.terms(), { ...newAgent(program, { owner: who[0]!, agent: who[1]!, asset: points.resourceId, computeProviders: [], verifiers: [], ...limits, initialFunding: { from: who[0]!, amount: 1000n } }), once: { id: newOnce() } })
      await ledger.submit({ intent: { body, signatures: [null] } }, { commandId: toHex(body.once.id), keys: [people[0]!.publicKey], approved: txId(body) })
      agentAbout = { ...await about(), agentId: thingId(txId(body), 0), agentProgram: program, name: 'Travel agent' }
    }
    let sharedAbout: SharedAbout | null = null
    if (isShared && contract) {
      // Both of them have to agree
      const program = contentRef(contract), both = newAccount(program, accountRules(group(2, who[0]!, who[1]!)))
      const { body } = drawUp(await ledger.terms(), { ...pay({ from: who[0]!, to: both, resourceId: points.resourceId, amount: 1000n }), once: { id: newOnce() } })
      await ledger.submit({ intent: { body, signatures: [null] } }, { commandId: toHex(body.once.id), keys: [people[0]!.publicKey], approved: txId(body) })
      sharedAbout = { ...await about(), accountId: thingId(txId(body), 0), accountProgram: program, name: 'Household' }
    }
    const device = people[0]!.publicKey, used = async (key: Uint8Array): Promise<void> => {
      who[0] = principalId(key)
      const { body } = drawUp(await ledger.terms(), { ...pay({ from: principalId(device), to: who[0], resourceId: points.resourceId, amount: 5000n }), once: { id: newOnce() } })
      await ledger.submit({ intent: { body, signatures: [null] } }, { commandId: toHex(body.once.id), keys: [device], approved: txId(body) })
    }
    return (context, later) => {
      const theirs: Passkey | undefined = passkey && context.app === app ? { key: null, used } : undefined
      if (poolAbout) return ofPool(async () => poolAbout, theirs)(context, later)
      if (sharedAbout) return ofShared(async () => sharedAbout, theirs)(context, later)
      if (agentAbout) return ofAgent(async () => agentAbout, theirs)(context, later)
      return module === 'Account' ? ofAccount(async () => ({ ...await about(), quoteCurrency: { name: 'gold', asset: gold.resourceId }, everyday: 2000n }), theirs)(context, later) : ofLedger(about, theirs)(context, later)
    }
  },
})
