/** A ledger for trying an app that pays (`buildTry`, `over`): the first of the two people has 50 points at the start. */
import { fromHex, principalId } from '@chronolog-ledger/core'
import { asset } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerPageTopics, LedgerSession } from '@chronolog-ledger/runtime/page'
import type { TryWorld } from '@chronolog-ledger/ui/try'
import { ofAccount, ofLedger, type About } from './app.js'

/** `rules`: the ledger's program (`loadLedgerProgram`). `module`: which app it is for. */
export const over = ({ rules }: { readonly rules: Uint8Array }, module: string): TryWorld => ({
  domains: [{ domain: LEDGER_DOMAIN, topics: Object.keys(ledgerPageTopics()), factFuel: LEDGER_FACT_FUEL }],
  async setUp(app, people) {
    const who = people.map(p => principalId(p.publicKey)), ledger = LedgerSession.on(app), points = asset({ logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }, who[0]!, { name: 'points', decimals: 2, supply: 'fixed' })
    const gold = asset({ logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }, who[1]!, { name: 'gold', decimals: 2, supply: 'fixed' })
    const resources = [points, gold].map(({ definition: { issuerPrincipalId: issuer, kind, salt, displayDecimals, mintedBy, maxSupply, metadataDigest } }) => ({ issuer, kind, salt, displayDecimals, mintedBy, maxSupply, metadataDigest }))
    await ledger.bind(rules, { programs: [], resources, accounts: [{ owner: who[0]!, resourceId: points.resourceId, amount: 5000n }, { owner: who[1]!, resourceId: gold.resourceId, amount: 1000n }] })
    const about: About = { currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0]!, name: 'Ada' }, { key: who[1]!, name: 'Bea' }] }
    return module === 'Account' ? ofAccount(async () => ({ ...about, quoteCurrency: { name: 'gold', asset: gold.resourceId }, everyday: 2000n })) : ofLedger(async () => about)
  },
})
