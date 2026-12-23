// packages/runtime/src/topics.ts
var LEDGER_DOMAIN = "ledger";
var ledgerPageTopics = (domain = LEDGER_DOMAIN) => ({ ledger: { module: null, domain }, effects: { module: null, domain } });

export {
  LEDGER_DOMAIN,
  ledgerPageTopics
};
