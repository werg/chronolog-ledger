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

export const topics: Readonly<Record<string, { readonly module: string }>> = { names: { module: 'app/names' } }

/** What the page's log sets for its ledger, `ledgerSettings(order)` in ledger.mjs: a history of its own, in the order the page's log has, and room for its work, which the root has to allow too. Its owner binds it once the log exists. */
export const settings = <Order>(order: Order) => ({ '/': { limits: { fuel: 858_993 } }, ledger: { order, limits: { fuel: 858_993 } } })
