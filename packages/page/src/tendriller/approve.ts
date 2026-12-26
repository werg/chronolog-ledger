/// <reference lib="dom" />
/** The approval window as Tendriller serves it, on the origin of the service (`/passkey/approve`): what a transaction does, read from its own bytes, and the signature of the passkey's key. */
import { serveApprovals } from '@chronolog/peer-session/approval-window'
import { transactionKind } from '../approval.js'

// Accounts that several decide about come with rights that have a limit. Until then what asks one is something that this window doesn't know, and nobody is asked about it
serveApprovals({ root: document.querySelector('main')!, passkey: { rpId: location.hostname, name: 'Your pages' }, kinds: [transactionKind([])] })
