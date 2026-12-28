/** The approval window, as whoever serves one has it. `ACCOUNT_ID`: the program of people's accounts, whose words it reads. */
import { serveApprovals } from '@chronolog/peer-session/approval-window'
import { fromHex } from '@chronolog-ledger/core'
import { transactionKind } from '../src/approval.js'

declare const ACCOUNT_ID: string

serveApprovals({ root: document.querySelector('main')!, passkey: { rpId: location.hostname, name: 'Approvals' }, kinds: [transactionKind({ accounts: [fromHex(ACCOUNT_ID)], terms: [] })] })
