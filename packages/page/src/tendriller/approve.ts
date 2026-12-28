/// <reference lib="dom" />
/** The approval window as Tendriller serves it, on the origin of the service (`/passkey/approve`): what a transaction does, read from its own bytes, and the signature of the passkey's key. */
import { serveApprovals } from '@chronolog/peer-session/approval-window'
import { fromHex } from '@chronolog-ledger/core'
import { transactionKind } from '../approval.js'

declare const ACCOUNT_ID: string, TERMS_ID: string

// The accounts out of which a device pays up to so much a day. What asks any other program is something that this window doesn't know, and nobody is asked about it
serveApprovals({ root: document.querySelector('main')!, passkey: { rpId: location.hostname, name: 'Your pages' }, kinds: [transactionKind({ accounts: [fromHex(ACCOUNT_ID)], terms: [fromHex(TERMS_ID)] })] })
