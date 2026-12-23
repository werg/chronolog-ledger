import {
  LedgerSession
} from "./chunks/chunk-WDUZ5YVW.mjs";
import {
  Wallet,
  hold,
  motion,
  offer,
  office,
  order,
  person,
  treasury,
  vesting
} from "./chunks/chunk-FEVRQSOB.mjs";
import "./chunks/chunk-EO3KQU3G.mjs";
import "./chunks/chunk-HDNAO7TP.mjs";
import {
  buildIntent,
  escrow,
  keySigner
} from "./chunks/chunk-2ILXA7SN.mjs";
import {
  equalBytes,
  fromHex,
  principalId,
  toHex,
  txId
} from "./chunks/chunk-NFRWPEOV.mjs";

// packages/page/src/worker.ts
var KIT_PROGRAMS = [escrow, hold, vesting, treasury, office, person, motion, offer, order];
var PREFIX = "ledger.";
var ACCESS = {
  status: "read",
  assets: "read",
  balances: "read",
  objects: "read",
  allowances: "read",
  object: "read",
  fact: "read",
  dispute: "read",
  propose: "write",
  approve: "write",
  consider: "write",
  sign: "write",
  decline: "write",
  setUp: "admin"
};
var WAITING = 32;
var refused = (code, message) => Object.assign(new Error(message), { code });
function ledgerExtension(content, options = {}) {
  return async ({ app, identity }) => {
    const ledger = await LedgerSession.on(app, { content, ...options }), signer = keySigner(identity);
    const waiting = /* @__PURE__ */ new Map();
    const me = { principalId: signer.principalId, publicKey: signer.publicKey };
    const wallet = (id, accounts) => new Wallet(ledger, signer, (_, body) => toHex(txId(body)) === id, accounts);
    const wait = async (body, plan, accounts) => {
      const id = toHex(txId(body)), review = await wallet(id, accounts).review(body);
      waiting.set(id, { body, plan });
      for (const old of [...waiting.keys()].slice(0, -WAITING)) waiting.delete(old);
      return { id, body, review };
    };
    const take = (id) => {
      const p = waiting.get(id);
      if (!p) throw refused("LEDGER_PROPOSAL_UNKNOWN", "This proposal was answered already or is too old");
      waiting.delete(id);
      return p;
    };
    const calls = {
      async status() {
        const refusal = ledger.registrationRefusal();
        return { refusal, ref: refusal === null ? ledger.ref : null, me };
      },
      async setUp(genesis = {}) {
        if (ledger.registrationRefusal() === null) throw refused("LEDGER_EXISTS", "This page has a ledger already");
        await ledger.register();
        const { logId, domainId } = ledger.config();
        await ledger.bind({ programs: KIT_PROGRAMS, ...genesis, logId: fromHex(logId), domainId });
        return calls.status();
      },
      assets: () => ledger.assets(),
      balances: (who) => ledger.balances(toHex(who)),
      objects: (filter) => ledger.objects(filter),
      allowances: (grantor) => ledger.allowances(grantor),
      object: (id) => ledger.object(id),
      propose: async (plan, accounts) => wait(buildIntent(ledger.ref, plan), plan, accounts),
      consider: async (body, accounts) => wait(structuredClone(body), null, accounts),
      async approve(id, others = []) {
        const { plan, body } = take(id);
        if (!plan) throw refused("LEDGER_PROPOSAL_FOREIGN", "Whoever drew this intent up submits it");
        const cosigners = others.map((o) => ({ principalId: principalId(o.publicKey), publicKey: o.publicKey, sign: async () => o.signature }));
        try {
          const result = await wallet(id).send(plan, { commandId: id, cosigners });
          if (!result) throw refused("LEDGER_PROPOSAL_CHANGED", "The ledger changed since this was reviewed; propose it again");
          return result;
        } catch (error) {
          if (error.code !== "LEDGER_PROPOSAL_CHANGED") waiting.set(id, { plan, body });
          throw error;
        }
      },
      async sign(id) {
        const { body } = take(id);
        if (!body.requiredSigners.some((x) => equalBytes(x, me.principalId))) throw refused("LEDGER_NOT_A_SIGNER", "This intent does not need your signature");
        return { publicKey: me.publicKey, signature: await wallet(id).sign(body) };
      },
      async decline(id) {
        waiting.delete(id);
      },
      async fact(factId) {
        return { status: ledger.status(factId), outcome: ledger.outcome(factId)?.outcome ?? null };
      },
      async dispute() {
        return ledger.dispute();
      }
    };
    const named = (of) => Object.fromEntries(Object.entries(of).map(([name, x]) => [PREFIX + name, x]));
    return { methods: named({ ...calls }), access: named(ACCESS), close: () => waiting.clear() };
  };
}
export {
  KIT_PROGRAMS,
  PREFIX,
  ledgerExtension
};
