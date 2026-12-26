/** A ledger for trying an app that pays (`buildTry`, `over`): the first of the two people has 50 points at the start. */
import { fromHex, principalId, toHex, txId } from '@chronolog-ledger/core'
import { asset, drawUp, newOnce, pay } from '@chronolog-ledger/kit'
import { LEDGER_DOMAIN, LEDGER_FACT_FUEL, ledgerPageTopics, LedgerSession } from '@chronolog-ledger/runtime/page'
import type { TryWorld } from '@chronolog-ledger/ui/try'
import { ofAccount, ofLedger, type About, type Passkey } from './app.js'

/** `rules`: the ledger's program (`loadLedgerProgram`). `passkey`: the first person's money is their passkey's, and their device hands it over once it knows the key. `module`: which app it is for. */
export const over = ({ rules, passkey }: { readonly rules: Uint8Array; readonly passkey?: Uint8Array }, module: string): TryWorld => ({
  domains: [{ domain: LEDGER_DOMAIN, topics: Object.keys(ledgerPageTopics()), factFuel: LEDGER_FACT_FUEL }],
  async setUp(app, people) {
    const who = people.map(p => principalId(p.publicKey)), ledger = LedgerSession.on(app), points = asset({ logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }, who[0]!, { name: 'points', decimals: 2, supply: 'fixed' })
    const gold = asset({ logId: fromHex(app.session.logId), domainId: LEDGER_DOMAIN }, who[1]!, { name: 'gold', decimals: 2, supply: 'fixed' })
    const resources = [points, gold].map(({ definition: { issuerPrincipalId: issuer, kind, salt, displayDecimals, mintedBy, maxSupply, metadataDigest } }) => ({ issuer, kind, salt, displayDecimals, mintedBy, maxSupply, metadataDigest }))
    await ledger.bind(rules, { programs: [], resources, accounts: [{ owner: who[0]!, resourceId: points.resourceId, amount: 5000n }, { owner: who[1]!, resourceId: gold.resourceId, amount: 1000n }] })
    const about = async (): Promise<About> => ({ currency: { name: 'points', asset: points.resourceId }, people: [{ key: who[0]!, name: 'Ada' }, { key: who[1]!, name: 'Bea' }] })
    const device = people[0]!.publicKey, used = async (key: Uint8Array): Promise<void> => {
      who[0] = principalId(key)
      const { body } = drawUp(await ledger.terms(), { ...pay({ from: principalId(device), to: who[0], resourceId: points.resourceId, amount: 5000n }), once: { id: newOnce() } })
      await ledger.submit({ intent: { body, signatures: [null] } }, { commandId: toHex(body.once.id), keys: [device], approved: txId(body) })
    }
    return (context, later) => {
      const theirs: Passkey | undefined = passkey && context.app === app ? { key: null, used } : undefined
      return module === 'Account' ? ofAccount(async () => ({ ...await about(), quoteCurrency: { name: 'gold', asset: gold.resourceId }, everyday: 2000n }), theirs)(context, later) : ofLedger(about, theirs)(context, later)
    }
  },
})
