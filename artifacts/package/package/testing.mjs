import {
  History,
  LedgerState,
  accountKey,
  emptyState,
  executeTransition,
  findingHolds,
  genesisState,
  ledgerStateRoot,
  proveObject,
  proveRow
} from "./chunks/chunk-HDNAO7TP.mjs";
import {
  NO_DATUM,
  buildIntent,
  carriedBy,
  escrow,
  keySigner,
  lockEscrow,
  settleEscrow,
  signEscrowAgreement,
  signIntent,
  signTransition
} from "./chunks/chunk-2ILXA7SN.mjs";
import {
  KERNEL,
  committeeConfigHash,
  equalBytes,
  executionAttestationPreimage,
  mldsa65PublicKeyFromSeedSync,
  resourceId,
  runProgram,
  settlementQC,
  sha256,
  toHex,
  utf8,
  verifyMLDSA65Sync
} from "./chunks/chunk-NFRWPEOV.mjs";

// packages/kit/src/testing.ts
function testSigner(name) {
  const seed = sha256(utf8("chronolog-ledger/test-signer/" + name));
  return keySigner({ publicKey: mldsa65PublicKeyFromSeedSync(seed), signingSeed: seed });
}
var owned = (who) => ({ kind: "ownedByPrincipal", principalId: who.principalId });
function capability(spec, more = {}) {
  return {
    spec,
    limits: { total: null, perTx: null, period: null },
    temporalBound: { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null },
    minAuthorityCutMs: 0n,
    delegationDepth: 0,
    lineage: [],
    ...more
  };
}
var reference = { runProgram: (p, ctx, _redeemer, limit) => runProgram(p, ctx, limit) };
var TEST_HOST = { verifySignature: verifyMLDSA65Sync, interpreter: () => reference };
var TEST_LEDGER = { logId: sha256(utf8("test-log")), domainId: "ledger", authorityCutMs: 1n };
var TestLedger = class {
  constructor(signers, genesis = {}, ref = TEST_LEDGER) {
    this.signers = signers;
    this.ref = ref;
    this.state = new LedgerState(this.ref.logId, this.ref.domainId, { ...emptyState(), ...genesisState({ ...this.ref, ...genesis }) });
  }
  signers;
  ref;
  /** The ledgers and committees this one's authority configured. */
  sources = [];
  /** Who has which role on the log. */
  roles = [];
  now = 1000n;
  state;
  programs = "genesis";
  count = 0;
  descriptor(issuer, name, more = {}) {
    const salt = sha256(utf8(name));
    return {
      resourceId: resourceId(this.ref.logId, this.ref.domainId, issuer.principalId, salt),
      kind: "fungible",
      originLogId: this.ref.logId,
      originDomainId: this.ref.domainId,
      issuerPrincipalId: issuer.principalId,
      salt,
      displayDecimals: 0,
      supplyPolicy: "capability-controlled",
      maxSupply: null,
      policyPredicateRef: null,
      metadataDigest: sha256(utf8(name)),
      ...more
    };
  }
  /** The context of one more fact, authored now. */
  context(carried = {}, more = {}) {
    return {
      effectiveTimeMs: this.now,
      factId: sha256(utf8("fact-" + ++this.count)),
      remainingStatementFuel: 10000000n,
      authority: {
        authorityCutMs: this.ref.authorityCutMs,
        keys: this.signers.map((s) => s.publicKey),
        programs: this.programs,
        sources: this.sources,
        caps: this.roles.map(([who, role]) => [who, utf8(role)])
      },
      verifySignature: verifyMLDSA65Sync,
      effectId: (slot) => toHex(sha256(utf8(slot))),
      statements: carried.statements ?? [],
      imports: carried.imports ?? [],
      findings: { evidence: carried.evidence ?? [], holds: findingHolds(TEST_HOST) },
      ...more
    };
  }
  /** Its history, when others check it (`checkable`). */
  history = null;
  /** From now on this ledger follows rules others can check, and remembers its steps. `home` has the vault. */
  checkable(home, more = {}) {
    const rules = {
      kernel: KERNEL,
      ...this.ref,
      crl: new Uint8Array(32),
      maxFuel: 10000000n,
      programs: this.programs,
      revokedPrincipals: [],
      sources: this.sources,
      holders: this.roles.map(([principalId, role]) => ({ principalId, role })),
      home: home.ref,
      ...more
    };
    this.history = new History(rules, this.state, this.now, TEST_HOST, () => home.state);
    return rules;
  }
  /** A plan as the transaction it makes, with every key it needs. */
  transaction(plan) {
    const { evidence: _, ...t } = signTransition(this.ref, plan, this.signers);
    return t;
  }
  sign(plan) {
    return signIntent(buildIntent(this.ref, plan), this.signers);
  }
  /** Run a plan without keeping its result. */
  try(plan, more = {}) {
    return executeTransition(this.state, this.sign(plan), this.context(carriedBy(this.ref, plan), more));
  }
  /** Run a plan, keep its state and return its outputs; throws the refusal code. */
  apply(plan) {
    const result = this.history ? this.history.add(this.transaction(plan), { atMs: this.now, factId: sha256(utf8("fact-" + ++this.count)), author: "aa", commandId: "c" + this.count, partition: "public" }) : this.try(plan);
    if (!result.ok) throw new Error(result.code);
    this.state = result.state;
    return result.outputs;
  }
  /** What another ledger may import of this one: an object, or a row, of its state as attested by `committee` with the keys of `signers`. */
  async export(what, committee, signers, more = {}) {
    const none = new Uint8Array(32), attestation = {
      logId: this.ref.logId,
      domainId: this.ref.domainId,
      contractHash: none,
      committeeConfigHash: committeeConfigHash(committee),
      executedThroughMs: this.now,
      executedInputFrontierHash: none,
      executionFrontierHash: none,
      domainStateRoot: ledgerStateRoot(this.state),
      ...more
    };
    const certificate = settlementQC(committee, "execution", (m) => signers.find((s) => equalBytes(s.principalId, m.principalId))?.sign(executionAttestationPreimage(attestation)));
    const certified = { attestation, certificate, committee };
    return "kind" in what ? await proveRow(this.state, certified, what) : await proveObject(this.state, certified, what.objectId);
  }
  balance(who, resource) {
    return this.state.accounts.get(accountKey(who.principalId, resource.resourceId))?.balance ?? 0n;
  }
  /** The refusal code of a plan, or `accepted`. */
  outcome(plan) {
    const result = this.try(plan);
    return result.ok ? "accepted" : result.code;
  }
};
function purchase(ledger, buyer, seller, options = {}) {
  const amount = options.amount ?? 100n, salt = sha256(utf8("TEST_USD"));
  const usd = {
    resourceId: resourceId(ledger.logId, ledger.domainId, buyer.principalId, salt),
    kind: "fungible",
    originLogId: ledger.logId,
    originDomainId: ledger.domainId,
    issuerPrincipalId: buyer.principalId,
    salt,
    displayDecimals: 0,
    supplyPolicy: "fixed",
    maxSupply: null,
    policyPredicateRef: null,
    metadataDigest: sha256(utf8("Test dollars"))
  };
  const asset = { resourceId: usd.resourceId, amount };
  const coins = Array.from({ length: options.coins ?? 1 }, (_, i) => ({
    objectId: sha256(utf8("coin " + i)),
    version: 0n,
    domainId: ledger.domainId,
    ownership: owned(buyer),
    resources: [asset],
    datum: NO_DATUM,
    capability: null,
    provenance: { originLogId: ledger.logId, originDomainId: ledger.domainId, createdTxId: sha256(utf8("genesis")) }
  }));
  return {
    ledger,
    buyer,
    seller,
    usd,
    coins,
    genesis: { logId: ledger.logId, domainId: ledger.domainId, programs: [escrow], resources: [usd], objects: coins },
    /** The terms over `documentDigest`, signed by both. */
    agree(documentDigest) {
      const deal = {
        buyer: buyer.principalId,
        seller: seller.principalId,
        arbiter: options.arbiter?.principalId ?? null,
        asset,
        deadlineMs: options.deadlineMs ?? 500n,
        documentDigest
      };
      return { deal, statement: signEscrowAgreement(ledger, deal, buyer, seller) };
    },
    lock: (coin, { deal, statement }) => ({
      signers: [buyer.principalId],
      inputs: [{ object: coin }],
      statements: [statement],
      outputs: [lockEscrow(ledger, deal, statement)]
    }),
    settle(escrowed, { deal }, how, by = buyer) {
      const { input, output } = settleEscrow(escrowed, deal, how);
      return { signers: [by.principalId], inputs: [input], outputs: [output] };
    }
  };
}
export {
  TEST_HOST,
  TEST_LEDGER,
  TestLedger,
  capability,
  owned,
  purchase,
  reference,
  testSigner
};
