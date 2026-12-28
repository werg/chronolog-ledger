/** The approval window, as whoever serves one has it. */
import { serveApprovals } from '@chronolog/peer-session/approval-window'
import { transactionKind } from '../src/approval.js'

serveApprovals({ root: document.querySelector('main')!, passkey: { rpId: location.hostname, name: 'Approvals' }, kinds: [transactionKind({ accounts: [], terms: [] })] })
