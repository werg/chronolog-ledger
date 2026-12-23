import {
  Bool,
  Bytes32Ty,
  FINDING,
  IMPORT,
  ImportNameTy,
  OBJECT_PRINCIPAL,
  OutcomeTy,
  ResourceEntryView,
  U256Ty,
  U64Ty,
  UnitTy,
  asRecord,
  bytesToU256,
  bytesTy,
  checkProgram,
  compareBytes,
  contextTypes,
  decodeLedgerCbor,
  encodeEvidence,
  encodeFinding,
  encodeLedgerCbor,
  encodeProgram,
  equalBytes,
  expectTag,
  fixedBytes,
  freshObjectId,
  importIdOf,
  isUnits,
  maxSerializedSize,
  option,
  principalId,
  programRef,
  quantity,
  recordTy,
  sigPayload,
  signMLDSA65Sync,
  statementDigest,
  statementType,
  toCbor,
  txId,
  u256ToBytes,
  utf8,
  variantTy
} from "./chunk-NFRWPEOV.mjs";

// packages/kit/src/dsl.ts
var Term = class _Term {
  /** `emit` receives the number of binders in scope where the term is placed. */
  constructor(ty, emit) {
    this.ty = ty;
    this.emit = emit;
  }
  ty;
  emit;
  get(name) {
    if (this.ty.tag !== "record") throw new TypeError("CRL: get on " + this.ty.tag);
    const fieldIdx = this.ty.fields.findIndex(([k]) => k === name);
    if (fieldIdx < 0) throw new TypeError("CRL: no field " + name);
    return new _Term(this.ty.fields[fieldIdx][1], (s) => ({ tag: "getField", recE: this.emit(s), fieldIdx }));
  }
  eq(other) {
    return binary("eq", Bool, this, other);
  }
  ne(other) {
    return not(this.eq(other));
  }
  lt(other) {
    return binary("lt", Bool, this, other);
  }
  le(other) {
    return binary("le", Bool, this, other);
  }
  /** Checked arithmetic: none on overflow, underflow or division by zero. */
  add(other) {
    return binary("addChecked", option(this.ty), this, other);
  }
  sub(other) {
    return binary("subChecked", option(this.ty), this, other);
  }
  mul(other) {
    return binary("mulChecked", option(this.ty), this, other);
  }
  div(other) {
    return binary("divFloor", option(this.ty), this, other);
  }
  /** `this * by / over`, rounded down, over the exact product: none when `over` is 0 or the result does not fit. */
  mulDiv(by, over) {
    if (!sameType(this.ty, by.ty) || !sameType(this.ty, over.ty)) throw new TypeError("CRL: mulDiv of " + this.ty.tag);
    return new _Term(option(this.ty), (s) => ({ tag: "mulDivFloor", a: this.emit(s), b: by.emit(s), denom: over.emit(s) }));
  }
  /** The value of an option, or `none`. */
  match(none2, some) {
    if (this.ty.tag !== "option") throw new TypeError("CRL: match on " + this.ty.tag);
    const inner = this.ty.inner;
    return new _Term(none2.ty, (s) => ({ tag: "matchOption", scrutinee: this.emit(s), noneE: none2.emit(s), someBody: some(bound(inner, s)).emit(s + 1) }));
  }
  is(value) {
    return this.match(no, (x) => x.eq(value));
  }
  isNone() {
    return this.match(yes, () => no);
  }
  /** Whether the option holds a value `test` accepts. */
  has(test) {
    return this.match(no, test);
  }
  /** One branch per case of a variant; `otherwise` covers the cases left out. */
  cases(branches, otherwise) {
    if (this.ty.tag !== "variant") throw new TypeError("CRL: cases on " + this.ty.tag);
    const all = this.ty.cases;
    for (const k of Object.keys(branches)) if (!all.some(([n]) => n === k)) throw new TypeError("CRL: no case " + k);
    const arm = (name, ty2, s) => {
      const branch = branches[name];
      if (!branch && !otherwise) throw new TypeError("CRL: missing case " + name);
      return (branch ? branch(bound(ty2, s)) : otherwise).emit(s + 1);
    };
    const first = Object.values(branches)[0];
    const ty = otherwise?.ty ?? first(new _Term(all.find(([n]) => n === Object.keys(branches)[0])[1], () => ({ tag: "litBool", b: false }))).ty;
    return new _Term(ty, (s) => ({ tag: "matchVariant", scrutinee: this.emit(s), branches: all.map(([name, t]) => arm(name, t, s)) }));
  }
  elem() {
    if (this.ty.tag !== "vec") throw new TypeError("CRL: vector expected, found " + this.ty.tag);
    return this.ty.elem;
  }
  length() {
    this.elem();
    return new _Term(U64Ty, (s) => ({ tag: "vecLen", vecE: this.emit(s) }));
  }
  at(index) {
    return new _Term(option(this.elem()), (s) => ({ tag: "vecGet", vecE: this.emit(s), idxE: index.emit(s) }));
  }
  fold(init, step) {
    const elem = this.elem();
    return new _Term(init.ty, (s) => ({
      tag: "fold",
      vecE: this.emit(s),
      initE: init.emit(s),
      stepBody: step(new _Term(elem, (d) => ({ tag: "var", idx: d - 1 - (s + 1) })), new _Term(init.ty, (d) => ({ tag: "var", idx: d - 1 - s }))).emit(s + 2)
    }));
  }
  any(test) {
    return this.fold(no, (x, found) => or(found, test(x)));
  }
  every(test) {
    return this.fold(yes, (x, held2) => and(held2, test(x)));
  }
  contains(value) {
    return this.any((x) => x.eq(value));
  }
  /** Decode canonical bytes as `ty`: none when they are not of it. */
  decode(ty) {
    return new _Term(option(ty), (s) => ({ tag: "decodeDatum", targetTy: ty, bytesE: this.emit(s) }));
  }
  sha256() {
    return new _Term(Bytes32Ty, (s) => ({ tag: "sha256", bytesE: this.emit(s) }));
  }
  /** A u64 as a u256. */
  wide() {
    return new _Term(U256Ty, (s) => ({ tag: "widenU64ToU256", e: this.emit(s) }));
  }
  /** Evaluate once and use the value under `body`. */
  let(body) {
    const probe = body(new _Term(this.ty, () => ({ tag: "litBool", b: false })));
    return new _Term(probe.ty, (s) => ({ tag: "letBind", e1: this.emit(s), body: body(bound(this.ty, s)).emit(s + 1) }));
  }
};
var bound = (ty, at) => new Term(ty, (s) => ({ tag: "var", idx: s - 1 - at }));
var sameType = (a, b) => equalBytes(encodeLedgerCbor(toCbor(a)), encodeLedgerCbor(toCbor(b)));
function binary(tag, ty, a, b) {
  if (!sameType(a.ty, b.ty)) throw new TypeError(`CRL: ${tag} of ${a.ty.tag} and ${b.ty.tag}`);
  return new Term(ty, (s) => ({ tag, a: a.emit(s), b: b.emit(s) }));
}
var yes = new Term(Bool, () => ({ tag: "litBool", b: true }));
var no = new Term(Bool, () => ({ tag: "litBool", b: false }));
var u64 = (n) => new Term(U64Ty, () => ({ tag: "litU64", n }));
var u256 = (n) => new Term(U256Ty, () => ({ tag: "litU256", n }));
var id = (b) => new Term(Bytes32Ty, () => ({ tag: "litBytes32", b }));
var label = (s, maxLen = 64) => new Term(bytesTy(maxLen), () => ({ tag: "litBytes", b: utf8(s), maxLen }));
var not = (a) => new Term(Bool, (s) => ({ tag: "not", a: a.emit(s) }));
var and = (...xs) => xs.reduceRight((b, a) => binary("and", Bool, a, b));
var or = (...xs) => xs.reduceRight((b, a) => binary("or", Bool, a, b));
var when = (cond, then, otherwise) => new Term(then.ty, (s) => ({ tag: "ite", cond: cond.emit(s), thenE: then.emit(s), elseE: otherwise.emit(s) }));
var accept = new Term(OutcomeTy, () => ({ tag: "accept" }));
var reject = (code) => new Term(OutcomeTy, () => ({ tag: "reject", code }));
var rules = (...checks) => checks.reduceRight((rest, [cond, code]) => when(cond, rest, reject(code)), accept);
var fromContext = (tag) => new Term(contextTypes[tag], () => ({ tag }));
var tx = {
  target: fromContext("ctxTarget"),
  inputs: fromContext("ctxInputs"),
  refs: fromContext("ctxRefInputs"),
  outputs: fromContext("ctxOutputs"),
  deltas: fromContext("ctxResourceDeltas"),
  signers: fromContext("ctxSigners"),
  now: fromContext("ctxEffectiveTimeMs"),
  authorityCut: fromContext("ctxAuthorityCutMs"),
  logId: fromContext("ctxLogId"),
  domain: fromContext("ctxDomainIdHash"),
  id: fromContext("ctxTxId"),
  plan: fromContext("ctxPlanId"),
  /** The digest of this very predicate. */
  self: fromContext("ctxProgramRef"),
  imports: fromContext("ctxImports"),
  statements: fromContext("ctxStatements"),
  acts: fromContext("ctxActs"),
  /** The accounts the transition touches; the first are those withdrawn from, so `Withdrawal: i` judges `tx.accounts.at(i)`. `Grant: i` judges the capability of `tx.outputs.at(i)`. */
  accounts: fromContext("ctxAccounts"),
  /** Whether `principal` signed the transition, or a statement it names, and has the role on the log now. False for a role the binding does not name. */
  hasRole: (principal, role) => new Term(Bool, (s) => ({ tag: "ctxHasCap", principalE: principal.emit(s), capTagE: (typeof role === "string" ? label(role) : role).emit(s) }))
};
var inItsName = (judged) => ({ Input: () => judged, Withdrawal: () => judged, Grant: () => judged, Revocation: () => judged });
var signedBy = (principal) => tx.signers.contains(principal);
var actsFor = (principal, scope, amount, bound2) => or(signedBy(principal), tx.acts.any((a) => and(
  a.get("grantor").eq(principal),
  a.get("scope").eq(label(scope)),
  a.get("target").eq(tx.target),
  a.get("amount").eq(amount),
  a.get("boundDigest").match(yes, (d) => d.eq(bound2))
)));
var settlesNothing = tx.outputs.every((o) => o.get("allocatedTo").isNone());
var paysTo = (output, owner) => and(not(output.get("hasCapability")), output.get("ownership").cases({ OwnedByPrincipal: (p) => p.eq(owner) }, no));
var holdsExactly = (object, asset) => and(object.get("resources").length().eq(u64(1n)), object.get("resources").at(u64(0n)).is(asset));
var allocated = (index, test) => and(
  tx.outputs.any((o) => o.get("allocatedTo").is(index)),
  tx.outputs.every((o) => or(not(o.get("allocatedTo").is(index)), test(o)))
);
var self = (index, test) => tx.inputs.at(index).has(test);
var continues = (output, index) => and(
  not(output.get("hasCapability")),
  output.get("resources").length().eq(u64(1n)),
  output.get("identity").cases({ Successor: (i) => i.eq(index) }, no),
  self(index, (o) => and(o.get("ownership").eq(output.get("ownership")), o.get("datumHash").eq(output.get("datumHash"))))
);
function recordOf(ty, fields) {
  if (ty.tag !== "record" || Object.keys(fields).length !== ty.fields.length) throw new TypeError("CRL: recordOf fields");
  const terms2 = ty.fields.map(([name, t]) => typed(fields[name], t, name));
  return new Term(ty, (s) => ({ tag: "mkRecord", ty, fields: terms2.map((x) => x.emit(s)) }));
}
function variantOf(ty, name, payload) {
  const tagIdx = ty.tag === "variant" ? ty.cases.findIndex(([k]) => k === name) : -1;
  if (ty.tag !== "variant" || tagIdx < 0) throw new TypeError("CRL: no case " + name);
  const value = typed(payload, ty.cases[tagIdx][1], name);
  return new Term(ty, (s) => ({ tag: "mkVariant", variantTy: ty, tagIdx, payloadE: value.emit(s) }));
}
function typed(x, ty, name) {
  if (!x || !sameType(x.ty, ty)) throw new TypeError("CRL: type of " + name);
  return x;
}
var someOf = (value) => new Term(option(value.ty), (s) => ({ tag: "someOf", e: value.emit(s) }));
var noneOf = (innerTy) => new Term(option(innerTy), () => ({ tag: "noneOf", innerTy }));
var digestOf = (value) => new Term(bytesTy(maxSerializedSize(value.ty)), (s) => ({ tag: "encodeCanonical", e: value.emit(s) })).sha256();
var ObjectPrincipalTy = recordTy({ [OBJECT_PRINCIPAL]: Bytes32Ty });
var principalOf = (objectId) => digestOf(recordOf(ObjectPrincipalTy, { [OBJECT_PRINCIPAL]: objectId }));
var ImportIdTy = recordTy({ [IMPORT]: ImportNameTy });
var objectImportId = (sourceLogId, sourceDomainIdHash, objectId) => {
  const rowTy = ImportNameTy.fields.find(([k]) => k === "row")[1];
  const nameTy = rowTy.cases.find(([k]) => k === "Object")[1];
  return digestOf(recordOf(ImportIdTy, { [IMPORT]: recordOf(ImportNameTy, {
    sourceLogId,
    sourceDomainIdHash,
    row: variantOf(rowTy, "Object", recordOf(nameTy, { objectId, version: u64(0n) }))
  }) }));
};
var total = (xs, of) => xs.fold(u256(0n), (x, n) => n.add(of(x)).match(n, (sum) => sum));
var held = (object, resource) => object.get("resources").fold(u256(0n), (r, n) => when(r.get("resourceId").eq(resource), r.get("amount"), n));
function predicate(datumTy, redeemerTy, body) {
  const program = { version: 1, datumTy, redeemerTy, body: body(bound(datumTy, 0), bound(redeemerTy, 1)).emit(2) };
  checkProgram(program);
  return { program, ref: programRef(program) };
}

// packages/kit/src/intent.ts
var NO_DATUM = Uint8Array.of(246);
var DEFAULT_PREDICATE_FUEL = 200000n;
var allStatements = (ledger, plan) => [
  ...plan.statements ?? [],
  ...(plan.findings ?? []).map(({ finding }) => ({ core: { ...ledger, typeId: FINDING, signers: [], payload: encodeFinding(finding) }, signatures: [] }))
];
var carriedBy = (ledger, plan) => ({
  statements: allStatements(ledger, plan),
  imports: (plan.imports ?? []).map((x) => x.from),
  evidence: (plan.findings ?? []).map((x) => encodeEvidence(x.evidence))
});
function buildIntent(ledger, plan) {
  const inputs = [...plan.inputs ?? []].sort((a, b) => compareBytes(a.object.objectId, b.object.objectId));
  const ref = (o) => ({ objectId: o.objectId, version: o.version });
  const inputIndex = (o) => {
    const i = inputs.findIndex((x) => equalBytes(x.object.objectId, o.objectId));
    if (i < 0) throw new TypeError("intent: not an input");
    return i;
  };
  const withdrawals = [...plan.withdrawals ?? []].sort((a, b) => compareBytes(a.principalId, b.principalId) || compareBytes(a.resourceId, b.resourceId));
  const withdrawalIndex = (f) => {
    const i = withdrawals.findIndex((w) => equalBytes(w.principalId, f.withdraw) && equalBytes(w.resourceId, f.resourceId));
    if (i < 0) throw new TypeError("intent: not withdrawn from");
    return i;
  };
  const target = (x) => "delta" in x ? { kind: "resourceDelta", index: x.delta } : "withdraw" in x ? { kind: "withdrawal", index: withdrawalIndex(x) } : { kind: "input", index: inputIndex(x) };
  const outputs = plan.outputs ?? [], deltas = plan.deltas ?? [];
  const redeemersByTarget = [];
  const redeem = (kind, index, x) => {
    if (x.redeemer) redeemersByTarget.push({ target: { kind, index }, redeemer: x.redeemer, fuelLimit: x.fuel ?? DEFAULT_PREDICATE_FUEL });
  };
  inputs.forEach((x, i) => redeem("input", i, x));
  outputs.forEach((x, i) => redeem("output", i, x));
  deltas.forEach((x, i) => redeem("resourceDelta", i, x));
  withdrawals.forEach((x, i) => redeem("withdrawal", i, x));
  outputs.forEach((x, i) => redeem("grant", i, x.grant ?? {}));
  const revoke = [...plan.revoke ?? []].sort((a, b) => compareBytes(a.objectId, b.objectId));
  revoke.forEach((x, i) => redeem("revocation", i, x));
  return {
    ...ledger,
    requiredSigners: [...plan.signers].sort(compareBytes),
    consumedInputs: inputs.map((x) => ref(x.object)),
    withdrawals: withdrawals.map(({ principalId: principalId2, resourceId, amount }) => ({ principalId: principalId2, resourceId, amount })),
    readOnlyRefs: [
      ...(plan.refs ?? []).map((r) => ({ kind: "object", objectRef: ref(r) })),
      ...allStatements(ledger, plan).map((s) => ({ kind: "statement", digest: statementDigest(s.core) })),
      ...(plan.imports ?? []).map((x) => ({ kind: "import", importId: importIdOf(x.from), target: target(x.to) }))
    ],
    capabilityUses: (plan.uses ?? []).map((u) => ({ capRef: ref(u.capability), use: "spend" in u ? { kind: "spend", inputIndex: inputIndex(u.spend), resourceId: u.resourceId } : "withdraw" in u ? { kind: "withdraw", withdrawalIndex: withdrawalIndex(u) } : { kind: "act", target: target(u.act), amount: u.amount } })),
    revocations: revoke.map((r) => r.objectId),
    programs: (plan.programs ?? []).map(encodeProgram),
    definitions: [...plan.definitions ?? []],
    proposedOutputs: outputs.map((o) => ({
      identity: o.successorOf ? { kind: "successor", inputIndex: inputIndex(o.successorOf) } : { kind: o.toAccount ? "account" : "fresh" },
      ownership: o.ownership,
      resources: [...o.resources ?? []].sort((a, b) => compareBytes(a.resourceId, b.resourceId)),
      datum: o.datum ?? NO_DATUM,
      capability: o.capability ?? null,
      allocatedTo: o.allocatedTo ? inputIndex(o.allocatedTo) : null
    })),
    resourceDeltas: deltas.map((d) => ({ entry: d.entry, direction: d.direction, authorizingCapRef: d.capability && ref(d.capability) })),
    redeemersByTarget,
    declaredBounds: {
      maxFuel: redeemersByTarget.reduce((n, r) => n + r.fuelLimit, 0n),
      maxOutputs: outputs.length,
      maxDatumBytes: 4096,
      validFromMs: plan.validFromMs ?? null,
      validUntilMs: plan.validUntilMs ?? null
    },
    commandId: plan.commandId ?? null
  };
}
var keySigner = (key) => ({
  publicKey: key.publicKey,
  principalId: principalId(key.publicKey),
  sign: (digest) => signMLDSA65Sync(key.signingSeed, digest)
});
var freshOutput = (body, index) => ({ objectId: freshObjectId(txId(body), index), version: 0n });
var signerFor = (signers, who) => {
  const s = signers.find((x) => equalBytes(x.principalId, who));
  if (!s) throw new TypeError("intent: missing signer");
  return s;
};
function signIntent(body, signers) {
  const payload = sigPayload(body.logId, body.domainId, txId(body));
  return { body, signatures: body.requiredSigners.map((who) => signerFor(signers, who).sign(payload)) };
}
function signTransition(ledger, plan, signers, others = []) {
  const intent = signIntent(buildIntent(ledger, plan), signers), carried = carriedBy(ledger, plan);
  const need = [...intent.body.requiredSigners, ...carried.statements.flatMap((s) => s.core.signers)].filter((x, i, all) => all.findIndex((y) => equalBytes(x, y)) === i);
  const keys = need.map((who) => {
    const p = [...signers, ...others].find((x) => equalBytes(x.principalId, who));
    if (!p) throw new TypeError("intent: missing key");
    return p.publicKey;
  });
  return { intent, keys, ...carried };
}
function signStatement(ledger, typeId, payload, signers) {
  const core = { ...ledger, typeId, payload, signers: signers.map((s) => s.principalId).sort(compareBytes) };
  const digest = statementDigest(core);
  return { core, signatures: core.signers.map((who) => signerFor(signers, who).sign(digest)) };
}

// packages/kit/src/codec.ts
var wire = (x) => encodeLedgerCbor(toCbor(x));
var action = (name) => wire([name, { _unit: true }]);
var none = new Uint8Array(32);
var guardedBy = (ref) => ({ kind: "ownedByPredicate", predicateRef: ref, paramsDigest: none, checkOnInit: false });
function readTerms(object, ref, read, write) {
  const g = object.ownership;
  if (g.kind !== "ownedByPredicate" && g.kind !== "sharedByPredicate" || !equalBytes(g.predicateRef[1], ref[1])) return null;
  try {
    const terms2 = read(asRecord(decodeLedgerCbor(object.datum)));
    return equalBytes(write(terms2), object.datum) ? terms2 : null;
  } catch {
    return null;
  }
}
var UNIT = wire({ _unit: true });
var judgedBy = (ref) => ({ kind: "ownedByPredicate", predicateRef: ref, paramsDigest: none, checkOnInit: true });
function readJudged(o, ref) {
  const g = o.ownership;
  if (g.kind !== "ownedByPredicate" || !g.checkOnInit || !equalBytes(g.predicateRef[1], ref[1])) return null;
  try {
    const [name, payload] = expectTag(decodeLedgerCbor(o.datum), "array").items;
    return { name: expectTag(name, "text").value, fields: asRecord(payload) };
  } catch {
    return null;
  }
}
var id32 = (f, k) => fixedBytes(expectTag(f[k], "bytes").value);
var int = (f, k) => expectTag(f[k], "uint").value;
var amountOf = (f, k) => bytesToU256(expectTag(f[k], "bytes").value);
var optionOf = (v, read) => v?.tag === "null" ? null : read(expectTag(v, "array").items[1]);
var optional = (x) => x === null ? null : [1, x];

// packages/kit/src/escrow.ts
var ESCROW_AGREEMENT = statementType("chronolog-ledger/kit/escrow/agreement/v1");
var ESCROW_RELEASE_SCOPE = "escrow.release";
var ESCROW_ERRORS = {
  1001: "escrow:wrong_action",
  1002: "escrow:invalid_terms",
  1003: "escrow:agreement_unverified",
  1004: "escrow:invalid_lock",
  1005: "escrow:expired",
  1006: "escrow:release_unauthorized",
  1007: "escrow:refund_unauthorized",
  1008: "escrow:wrong_payout"
};
var terms = { arbiter: option(Bytes32Ty), asset: ResourceEntryView, buyer: Bytes32Ty, deadlineMs: U64Ty, seller: Bytes32Ty };
var EscrowDatumTy = recordTy({ ...terms, agreement: Bytes32Ty });
var EscrowAgreementTy = recordTy({ ...terms, documentDigest: Bytes32Ty });
var EscrowRedeemerTy = variantTy({ Lock: UnitTy, Refund: UnitTy, Release: UnitTy });
var agreed = (d) => tx.statements.any((s) => and(
  s.get("digest").eq(d.get("agreement")),
  s.get("typeId").eq(id(ESCROW_AGREEMENT)),
  s.get("signers").contains(d.get("buyer")),
  s.get("signers").contains(d.get("seller")),
  s.get("payload").decode(EscrowAgreementTy).has((a) => and(...Object.keys(terms).map((k) => a.get(k).eq(d.get(k)))))
));
var pays = (d, index, who) => allocated(index, (o) => and(paysTo(o, d.get(who)), holdsExactly(o, d.get("asset"))));
var lock = (d, index) => rules(
  [and(not(d.get("asset").get("amount").eq(u256(0n))), d.get("buyer").ne(d.get("seller")), tx.now.lt(d.get("deadlineMs")), signedBy(d.get("buyer"))), 1002],
  [agreed(d), 1003],
  [tx.outputs.at(index).has((o) => and(
    not(o.get("hasCapability")),
    holdsExactly(o, d.get("asset")),
    o.get("ownership").cases({ SharedByPredicate: () => o.get("version").eq(u64(0n)) }, no)
  )), 1004]
);
var release = (d, index) => rules(
  [tx.now.lt(d.get("deadlineMs")), 1005],
  [or(signedBy(d.get("buyer")), d.get("arbiter").has((a) => actsFor(a, ESCROW_RELEASE_SCOPE, d.get("asset").get("amount"), d.get("agreement")))), 1006],
  [pays(d, index, "seller"), 1008]
);
var refund = (d, index) => rules(
  [or(d.get("deadlineMs").le(tx.now), signedBy(d.get("seller"))), 1007],
  [pays(d, index, "buyer"), 1008]
);
var { program: escrow, ref: ESCROW_REF } = predicate(EscrowDatumTy, EscrowRedeemerTy, (d, action3) => action3.cases({
  Lock: () => tx.target.cases({ OutputInit: (i) => lock(d, i) }, reject(1001)),
  Release: () => tx.target.cases({ Input: (i) => release(d, i) }, reject(1001)),
  Refund: () => tx.target.cases({ Input: (i) => refund(d, i) }, reject(1001))
}));
var wireAsset = (r) => ({ amount: u256ToBytes(quantity(r)), resourceId: r.resourceId, units: isUnits(r) ? r.units : [] });
var wireTerms = (t) => ({ arbiter: t.arbiter && [1, t.arbiter], asset: wireAsset(t.asset), buyer: t.buyer, deadlineMs: t.deadlineMs, seller: t.seller });
var action2 = (name) => encodeLedgerCbor(toCbor([name, { _unit: true }]));
var signEscrowAgreement = (ledger, a, buyer, seller) => signStatement(ledger, ESCROW_AGREEMENT, encodeLedgerCbor(toCbor({ ...wireTerms(a), documentDigest: a.documentDigest })), [buyer, seller]);
var escrowDatum = (t) => encodeLedgerCbor(toCbor({ ...wireTerms(t), agreement: t.agreement }));
var readEscrow = (object) => readTerms(object, ESCROW_REF, (d) => {
  const id2 = (k, from = d) => fixedBytes(expectTag(from[k], "bytes").value), a = asRecord(d.asset), arbiter = d.arbiter;
  const units = expectTag(a.units, "array").items.map((u) => fixedBytes(expectTag(u, "bytes").value)), resourceId = id2("resourceId", a);
  return {
    buyer: id2("buyer"),
    seller: id2("seller"),
    arbiter: arbiter.tag === "null" ? null : fixedBytes(expectTag(expectTag(arbiter, "array").items[1], "bytes").value),
    asset: units.length ? { resourceId, units } : { resourceId, amount: bytesToU256(id2("amount", a)) },
    deadlineMs: expectTag(d.deadlineMs, "uint").value,
    agreement: id2("agreement")
  };
}, escrowDatum);
var lockEscrow = (ledger, t, agreement) => ({
  ownership: { kind: "sharedByPredicate", domainId: ledger.domainId, predicateRef: ESCROW_REF, paramsDigest: ESCROW_AGREEMENT },
  resources: [t.asset],
  datum: escrowDatum({ ...t, agreement: statementDigest(agreement.core) }),
  redeemer: action2("Lock")
});
function settleEscrow(object, t, how) {
  return { input: { object, redeemer: action2(how) }, output: {
    resources: [t.asset],
    allocatedTo: object,
    ownership: { kind: "ownedByPrincipal", principalId: how === "Release" ? t.seller : t.buyer }
  } };
}

export {
  Term,
  yes,
  no,
  u64,
  u256,
  id,
  label,
  not,
  and,
  or,
  when,
  accept,
  reject,
  rules,
  tx,
  inItsName,
  signedBy,
  actsFor,
  settlesNothing,
  paysTo,
  holdsExactly,
  allocated,
  self,
  continues,
  recordOf,
  variantOf,
  someOf,
  noneOf,
  digestOf,
  principalOf,
  objectImportId,
  total,
  held,
  predicate,
  NO_DATUM,
  DEFAULT_PREDICATE_FUEL,
  carriedBy,
  buildIntent,
  keySigner,
  freshOutput,
  signIntent,
  signTransition,
  signStatement,
  wire,
  action,
  none,
  guardedBy,
  readTerms,
  UNIT,
  judgedBy,
  readJudged,
  id32,
  int,
  amountOf,
  optionOf,
  optional,
  ESCROW_AGREEMENT,
  ESCROW_RELEASE_SCOPE,
  ESCROW_ERRORS,
  EscrowDatumTy,
  EscrowAgreementTy,
  EscrowRedeemerTy,
  escrow,
  ESCROW_REF,
  signEscrowAgreement,
  readEscrow,
  lockEscrow,
  settleEscrow
};
