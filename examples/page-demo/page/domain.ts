import { pinApplicationInterface } from '@tendriller/kit/helpers/pinned-interface'
import { defineApplication, defineCommand, defineQuery } from '@chronolog/peer-session/browser'

// The page's own topic holds names only: who is behind an account, and which asset is the group's
// money. What anyone owns is the ledger's to say.
const REDUCER = `
const EMPTY = { people: {}, money: null };
const applicationProgram = {
  reduce(state, tx, ctx) {
    const input = tx.payload.arguments, now = { ...EMPTY, ...state };
    if (tx.payload.command === 'introduce') {
      if (!ctx.can('writer')) return { ok: false, code: 'writer_required' };
      const name = String(input.name).trim();
      if (!name) return { ok: false, code: 'name_required' };
      return { ok: true, state: { ...now, people: { ...now.people, [tx.author]: name } } };
    }
    if (tx.payload.command === 'money') {
      if (!ctx.can('administrator')) return { ok: false, code: 'administrator_required' };
      return { ok: true, state: { ...now, money: { resourceId: input.resourceId, name: String(input.name).trim() } } };
    }
    return { ok: false, code: 'unknown_command' };
  },
  query(state) { return { ...EMPTY, ...state }; },
};
`

export const definition = defineApplication({
  id: 'group-money',
  version: '1',
  commands: {
    introduce: defineCommand({
      description: 'Set the name others see for your account.',
      input: { type: 'object', properties: { name: { type: 'string', minLength: 1, maxLength: 60 } }, required: ['name'], additionalProperties: false },
      topic: 'names', command: 'introduce',
    }),
    money: defineCommand({
      description: 'Say which asset of the ledger is the group\'s money.',
      input: { type: 'object', properties: { resourceId: { type: 'string', pattern: '^[0-9a-f]{64}$' }, name: { type: 'string', minLength: 1, maxLength: 40 } }, required: ['resourceId', 'name'], additionalProperties: false },
      topic: 'names', command: 'money',
    }),
  },
  queries: {
    names: defineQuery({
      description: 'The people of the page by public key, and the group\'s money.',
      input: { anyOf: [{ type: 'null' }, { type: 'object', properties: {}, additionalProperties: false }] },
      topic: 'names', query: 'names',
    }),
  },
})

export const imports: Record<string, string> = {
  'app/names': pinApplicationInterface(REDUCER, {
    topic: 'names', commands: definition.commands, queries: definition.queries,
  }),
}

interface TopicBinding {
  readonly module: string | null
  readonly domain?: string
}

// The ledger's own domain (`ledgerPageTopics()` in ledger.mjs), reserved here and bound by its owner once the log exists
export const topics: Record<string, TopicBinding> = {
  names: { module: 'app/names' },
  ...Object.fromEntries(['account/*', 'admitted/*', 'asset/*', 'member/*', 'program/*', 'row/*', 'supply/*'].map((topic): [string, TopicBinding] => [topic, { module: null, domain: 'ledger' }])),
}
