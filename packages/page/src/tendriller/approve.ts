/// <reference lib="dom" />
/** The approval window as Tendriller serves it, on the origin of the service (`/passkey/approve`): what a transaction does, read from its own bytes, and the signature of the passkey's key. */
import { serveApprovals } from '@chronolog/peer-session/approval-window'
import { fromHex } from '@chronolog-ledger/core'
import { transactionKind } from '../approval.js'
import { drawAttestation } from '../attestation-view.js'
import { windowAttestation } from '../attestation.js'

declare const ACCOUNT_ID: string, TERMS_ID: string

// The accounts out of which a device pays up to so much a day, which this window knows. What any other contract is told it shows by the words in its module
serveApprovals({ root: document.querySelector('main')!, passkey: { rpId: location.hostname, name: 'Your pages' }, kinds: [transactionKind({ accounts: [fromHex(ACCOUNT_ID)], terms: [fromHex(TERMS_ID)] })] })
// Beside what is asked and never in it: whoever wants to know what the window's word is worth opens it
document.body.append(drawAttestation(document, windowAttestation({ account: ACCOUNT_ID, terms: TERMS_ID })))
