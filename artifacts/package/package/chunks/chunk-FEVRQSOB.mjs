import {
  UNIT,
  action,
  allocated,
  amountOf,
  and,
  buildIntent,
  continues,
  digestOf,
  guardedBy,
  held,
  holdsExactly,
  id,
  id32,
  inItsName,
  int,
  judgedBy,
  no,
  none,
  noneOf,
  not,
  objectImportId,
  optionOf,
  optional,
  or,
  paysTo,
  predicate,
  principalOf,
  readEscrow,
  readJudged,
  readTerms,
  recordOf,
  reject,
  rules,
  self,
  settlesNothing,
  signStatement,
  signTransition,
  signedBy,
  someOf,
  total,
  tx,
  u256,
  u64,
  when,
  wire,
  yes
} from "./chunk-2ILXA7SN.mjs";
import {
  Bool,
  Bytes32Ty,
  COMMITTEE,
  FINDING,
  MAX_COMMITTEE,
  ResourceEntryView,
  U256Ty,
  U64Ty,
  UnitTy,
  asRecord,
  bytesToU256,
  bytesTy,
  committeeConfigHash,
  compareBytes,
  decodeLedgerCbor,
  encodeTransaction,
  equalBytes,
  expectTag,
  fixedBytes,
  importId,
  isUnits,
  objectPrincipal,
  option,
  planId,
  prefixedHash,
  quantity,
  recordTy,
  resourceId,
  rulesHash,
  sha256,
  sigPayload,
  statementType,
  toHex,
  transactionHash,
  txId,
  u256ToBytes,
  utf8,
  variantTy,
  vec
} from "./chunk-NFRWPEOV.mjs";

// packages/kit/src/assets.ts
function asset(ledger, issuer, t) {
  const salt = sha256(utf8(t.name)), limit = typeof t.supply === "bigint" ? t.supply : null;
  return {
    resourceId: resourceId(ledger.logId, ledger.domainId, issuer, salt),
    kind: t.kind ?? "fungible",
    originLogId: ledger.logId,
    originDomainId: ledger.domainId,
    issuerPrincipalId: issuer,
    salt,
    displayDecimals: t.decimals ?? 0,
    maxSupply: limit,
    supplyPolicy: t.supply === "fixed" ? "fixed" : limit === null ? "capability-controlled" : "capped",
    policyPredicateRef: t.policy ?? null,
    metadataDigest: t.metadataDigest ?? salt
  };
}
function formatAmount(amount, decimals) {
  const digits = (amount < 0n ? -amount : amount).toString().padStart(decimals + 1, "0"), at = digits.length - decimals;
  const part = digits.slice(at).replace(/0+$/, "");
  return (amount < 0n ? "-" : "") + digits.slice(0, at) + (part && "." + part);
}
function parseAmount(text, decimals) {
  const m = /^(\d{1,60})(?:\.(\d+))?$/.exec(text.trim()), part = m?.[2] ?? "";
  if (!m || part.length > decimals) return null;
  const n = BigInt(m[1] + part.padEnd(decimals, "0"));
  return n > 0n ? n : null;
}
var NO_LIMITS = { total: null, perTx: null, period: null };
var FOREVER = { validFromMs: null, expiresAtMs: null, expiresAtAuthorityCutMs: null };
var rootCapability = (spec, more = {}) => ({ spec, limits: NO_LIMITS, temporalBound: FOREVER, minAuthorityCutMs: 0n, delegationDepth: 0, ...more, lineage: [] });
var owner = (principalId) => ({ kind: "ownedByPrincipal", principalId });
var receive = (x) => ({ ownership: owner(x.to), resources: [x.entry], ...x.toAccount ? { toAccount: true } : {} });
function total2(issues) {
  const [first] = issues;
  if (!first) throw new TypeError("asset: nothing to issue");
  const units = issues.flatMap((x) => isUnits(x.entry) ? x.entry.units : []);
  return units.length ? { resourceId: first.entry.resourceId, units: sortIds(units) } : { resourceId: first.entry.resourceId, amount: issues.reduce((n, x) => n + quantity(x.entry), 0n) };
}
var sortIds = (ids) => [...ids].sort(compareBytes);
function defineAsset(d, first, may = {}) {
  const capability = (kind, g) => g ? [{
    ownership: owner(g.to),
    capability: rootCapability({ kind, resourceIds: [d.resourceId] }, { limits: { ...NO_LIMITS, ...g.limits }, delegationDepth: g.delegationDepth ?? 0 })
  }] : [];
  return {
    signers: [d.issuerPrincipalId],
    definitions: [d],
    deltas: first.length ? [{ entry: total2(first), direction: "mint", capability: null }] : [],
    outputs: [...first.map(receive), ...capability("MintCap", may.mint), ...capability("BurnCap", may.burn)]
  };
}
var issue = (cap, by, to, commandId) => ({ signers: [by], refs: [cap], deltas: [{ entry: total2(to), direction: "mint", capability: cap }], outputs: to.map(receive), commandId: commandId ?? null });
function burn(cap, object, by) {
  const [entry2, ...others] = object.resources;
  if (!entry2 || others.length) throw new TypeError("asset: one resource expected");
  return { signers: [by], inputs: [{ object }], refs: [cap], deltas: [{ entry: entry2, direction: "burn", capability: cap }] };
}
function transfer(objects, from2, to, entry2) {
  const id3 = toHex(entry2.resourceId), all = objects.flatMap((o) => o.resources);
  if (all.some((r) => toHex(r.resourceId) !== id3 || isUnits(r) !== isUnits(entry2))) throw new TypeError("asset: another resource");
  let rest;
  if (isUnits(entry2)) {
    const given = new Set(entry2.units.map(toHex)), have = all.flatMap((r) => isUnits(r) ? r.units : []);
    if (!entry2.units.every((u) => have.some((h) => toHex(h) === toHex(u)))) throw new TypeError("asset: insufficient");
    const left = have.filter((u) => !given.has(toHex(u)));
    rest = left.length ? { resourceId: entry2.resourceId, units: sortIds(left) } : null;
  } else {
    const left = all.reduce((n, r) => n + quantity(r), 0n) - entry2.amount;
    if (left < 0n) throw new TypeError("asset: insufficient");
    rest = left ? { resourceId: entry2.resourceId, amount: left } : null;
  }
  return {
    signers: [from2],
    inputs: objects.map((object) => ({ object })),
    outputs: [{ ownership: owner(to), resources: [entry2] }, ...rest ? [{ ownership: owner(from2), resources: [rest] }] : []]
  };
}

// packages/kit/src/accounts.ts
var actFor = (p) => "object" in p ? { who: accountOf(p.object), signers: p.signers, refs: [p.object], judged: { redeemer: p.redeemer } } : { who: p, signers: [p], refs: [], judged: {} };
var newCommandId = () => globalThis.crypto.getRandomValues(new Uint8Array(32));
var entry = (p) => ({ resourceId: p.resourceId, amount: p.amount });
var owner2 = (principalId) => ({ kind: "ownedByPrincipal", principalId });
var credit = (to, ...resources) => ({ ownership: owner2(to), resources, toAccount: true });
var accountOf = (object) => objectPrincipal(object.objectId);
function take(p, output2) {
  const a = p.allowance, { who, signers, refs, judged } = actFor(p.from), from2 = { principalId: who, resourceId: p.resourceId, amount: p.amount };
  return { commandId: p.commandId ?? newCommandId(), outputs: [output2], ...a ? { signers: [a.by], refs: [a.capability], withdrawals: [from2], uses: [{ capability: a.capability, withdraw: who, resourceId: p.resourceId }] } : { signers, refs, withdrawals: [{ ...from2, ...judged }] } };
}
var pay = (p) => take(p, credit(p.to, entry(p)));
function payAll(from2, payments, commandId = newCommandId()) {
  const { who, signers, refs, judged } = actFor(from2), totals = /* @__PURE__ */ new Map();
  for (const { resourceId: resourceId2, amount } of payments) {
    const k = toHex(resourceId2);
    totals.set(k, { principalId: who, resourceId: resourceId2, amount: (totals.get(k)?.amount ?? 0n) + amount });
  }
  return {
    signers,
    commandId,
    refs,
    withdrawals: [...totals.values()].map((w) => ({ ...w, ...judged })),
    outputs: payments.map(({ to, resourceId: resourceId2, amount }) => credit(to, { resourceId: resourceId2, amount }))
  };
}
var payOut = (p) => take(p, { ownership: owner2(p.to), resources: [entry(p)] });
var deposit = (object, from2, to = from2) => ({ signers: [from2], inputs: [{ object }], outputs: [credit(to, ...object.resources)] });
var HOLD_ERRORS = { 1101: "hold:wrong_action", 1102: "hold:not_payee", 1103: "hold:expired_to_payer" };
var HoldDatumTy = recordTy({ expiresMs: U64Ty, payee: Bytes32Ty, payer: Bytes32Ty, reference: option(Bytes32Ty) });
var { program: hold, ref: HOLD_REF } = predicate(HoldDatumTy, UnitTy, (d) => tx.target.cases({
  Input: (i) => when(
    tx.now.lt(d.get("expiresMs")),
    rules([signedBy(d.get("payee")), 1102]),
    rules([tx.inputs.at(i).has((held2) => allocated(i, (o) => and(paysTo(o, d.get("payer")), o.get("resources").eq(held2.get("resources"))))), 1103])
  )
}, reject(1101)));
var datum = (t) => wire({ expiresMs: t.expiresMs, payee: t.payee, payer: t.payer, reference: t.reference && [1, t.reference] });
var UNIT2 = wire({ _unit: true });
function readHold(object) {
  return readTerms(object, HOLD_REF, (d) => {
    const id3 = (k) => fixedBytes(expectTag(d[k], "bytes").value), r = d.reference;
    return {
      payer: id3("payer"),
      payee: id3("payee"),
      expiresMs: expectTag(d.expiresMs, "uint").value,
      reference: r.tag === "null" ? null : fixedBytes(expectTag(expectTag(r, "array").items[1], "bytes").value)
    };
  }, datum);
}
var placeHold = (p) => take(p, {
  resources: [entry(p)],
  ownership: guardedBy(HOLD_REF),
  datum: datum({ payer: actFor(p.from).who, payee: p.to, expiresMs: p.expiresMs, reference: p.reference ? fixedBytes(p.reference) : null })
});
function capture(object, t, amount) {
  const [held2] = object.resources;
  if (!held2 || !("amount" in held2) || amount < 0n || amount > held2.amount) throw new TypeError("hold: amount");
  const parts = [[t.payee, amount], [t.payer, held2.amount - amount]];
  return { signers: [t.payee], inputs: [{ object, redeemer: UNIT2 }], outputs: parts.filter(([, n]) => n > 0n).map(([who, n]) => ({ ...credit(who, { resourceId: held2.resourceId, amount: n }), allocatedTo: object })) };
}
var releaseExpired = (object, t, by) => ({ signers: [by], inputs: [{ object, redeemer: UNIT2 }], outputs: [{ ...credit(t.payer, ...object.resources), allocatedTo: object }] });

// packages/kit/src/allowances.ts
var owner3 = (principalId) => ({ kind: "ownedByPrincipal", principalId });
function grant(t, spec) {
  const { who, signers, refs, judged } = actFor(t.from);
  return { signers, refs, commandId: t.commandId ?? null, outputs: [{
    ownership: owner3(t.to),
    grant: judged,
    capability: rootCapability(spec(who), {
      limits: { ...NO_LIMITS, ...t.limits },
      delegationDepth: t.delegationDepth ?? 0,
      temporalBound: { validFromMs: t.validFromMs ?? null, expiresAtMs: t.expiresAtMs ?? null, expiresAtAuthorityCutMs: null }
    })
  }] };
}
var allow = (t) => grant(t, (grantor) => ({
  kind: "SpendCap",
  grantor,
  resourceIds: sortIds(t.resourceIds),
  allowedRecipients: t.recipients ? sortIds(t.recipients) : null
}));
var empower = (t) => grant(t, (grantor) => ({ kind: "ActCap", grantor, scope: t.scope, targetObjectId: t.target ?? null, boundDigest: t.bound ?? null }));
function passOn(parent, holder, to, narrower = {}) {
  const c = parent.capability;
  if (!c) throw new TypeError("allowance: no capability");
  return { signers: [holder], refs: [parent], outputs: [{ ownership: owner3(to), capability: {
    ...c,
    spec: narrower.spec ?? c.spec,
    limits: { ...NO_LIMITS, ...narrower.limits },
    delegationDepth: narrower.delegationDepth ?? 0,
    lineage: [...c.lineage, parent.objectId],
    temporalBound: { ...c.temporalBound, expiresAtMs: narrower.expiresAtMs ?? c.temporalBound.expiresAtMs }
  } }] };
}
var revoke = (by, ...capabilities) => {
  const { signers, refs, judged } = actFor(by);
  return { signers, refs, revoke: capabilities.map(({ objectId, version }) => ({ objectId, version, ...judged })) };
};

// packages/kit/src/vesting.ts
var VESTING_ERRORS = {
  1201: "vesting:wrong_action",
  1202: "vesting:not_beneficiary",
  1203: "vesting:not_vested",
  1204: "vesting:not_canceller",
  1205: "vesting:wrong_payout"
};
var VestingDatumTy = recordTy({
  beneficiary: Bytes32Ty,
  canceller: option(Bytes32Ty),
  cliffMs: U64Ty,
  endMs: U64Ty,
  resourceId: Bytes32Ty,
  startMs: U64Ty,
  total: U256Ty
});
var VestingRedeemerTy = variantTy({ Cancel: UnitTy, Claim: UnitTy });
var zero = u256(0n);
var unvested = (d) => when(d.get("endMs").le(tx.now), zero, when(
  tx.now.lt(d.get("cliffMs")),
  d.get("total"),
  tx.now.sub(d.get("startMs")).match(d.get("total"), (gone) => d.get("endMs").sub(d.get("startMs")).match(d.get("total"), (span) => d.get("total").mulDiv(gone.wide(), span.wide()).match(d.get("total"), (vested) => d.get("total").sub(vested).match(zero, (rest) => rest))))
));
var claim = (d, i) => rules(
  [signedBy(d.get("beneficiary")), 1202],
  [unvested(d).let((rest) => or(rest.eq(zero), tx.outputs.any((o) => and(continues(o, i), rest.le(held(o, d.get("resourceId"))))))), 1203]
);
var cancel = (d, i) => rules(
  [d.get("canceller").has(signedBy), 1204],
  [self(i, (o) => held(o, d.get("resourceId")).sub(unvested(d)).match(yes, (due) => or(
    due.eq(zero),
    and(allocated(i, (out) => paysTo(out, d.get("beneficiary"))), tx.outputs.any((out) => and(out.get("allocatedTo").is(i), due.le(held(out, d.get("resourceId"))))))
  ))), 1205]
);
var { program: vesting, ref: VESTING_REF } = predicate(VestingDatumTy, VestingRedeemerTy, (d, act) => tx.target.cases({
  Input: (i) => act.cases({ Claim: () => claim(d, i), Cancel: () => cancel(d, i) })
}, reject(1201)));
var datum2 = (t) => wire({
  beneficiary: t.beneficiary,
  canceller: t.canceller && [1, t.canceller],
  cliffMs: t.cliffMs,
  endMs: t.endMs,
  resourceId: t.resourceId,
  startMs: t.startMs,
  total: u256ToBytes(t.total)
});
function vest(t) {
  if (!(t.total > 0n && t.startMs <= t.cliffMs && t.cliffMs <= t.endMs)) throw new TypeError("vesting: terms");
  return { ownership: guardedBy(VESTING_REF), datum: datum2(t), resources: [{ resourceId: t.resourceId, amount: t.total }] };
}
var readVesting = (object) => readTerms(object, VESTING_REF, (d) => {
  const id3 = (k) => fixedBytes(expectTag(d[k], "bytes").value), at = (k) => expectTag(d[k], "uint").value, c = d.canceller;
  return {
    beneficiary: id3("beneficiary"),
    canceller: c.tag === "null" ? null : fixedBytes(expectTag(expectTag(c, "array").items[1], "bytes").value),
    resourceId: id3("resourceId"),
    total: bytesToU256(id3("total")),
    startMs: at("startMs"),
    cliffMs: at("cliffMs"),
    endMs: at("endMs")
  };
}, datum2);
var vestedAt = (t, nowMs) => nowMs >= t.endMs ? t.total : nowMs < t.cliffMs ? 0n : t.total * (nowMs - t.startMs) / (t.endMs - t.startMs);
var amountIn = (object, t) => {
  const [r] = object.resources;
  if (!r || !("amount" in r) || object.resources.length !== 1) throw new TypeError("vesting: object");
  return { all: r.amount, entry: (amount) => ({ resourceId: t.resourceId, amount }) };
};
var beneficiary = (t) => ({ kind: "ownedByPrincipal", principalId: t.beneficiary });
function claimVested(object, t, nowMs) {
  const { all, entry: entry2 } = amountIn(object, t), stays = t.total - vestedAt(t, nowMs), due = all - stays;
  if (due <= 0n) throw new TypeError("vesting: nothing to claim");
  return {
    signers: [t.beneficiary],
    validFromMs: nowMs,
    inputs: [{ object, redeemer: action("Claim") }],
    outputs: [
      { ownership: beneficiary(t), resources: [entry2(due)] },
      ...stays ? [{ ownership: object.ownership, datum: object.datum, resources: [entry2(stays)], successorOf: object }] : []
    ]
  };
}
function cancelVesting(object, t, atMs) {
  if (!t.canceller) throw new TypeError("vesting: cannot be cancelled");
  const { all, entry: entry2 } = amountIn(object, t), rest = t.total - vestedAt(t, atMs), back = rest < all ? rest : all, due = all - back;
  return {
    signers: [t.canceller],
    validFromMs: atMs,
    validUntilMs: atMs,
    inputs: [{ object, redeemer: action("Cancel") }],
    outputs: [
      ...due ? [{ ownership: beneficiary(t), resources: [entry2(due)], allocatedTo: object }] : [],
      ...back ? [{ ownership: { kind: "ownedByPrincipal", principalId: t.canceller }, resources: [entry2(back)] }] : []
    ]
  };
}

// packages/kit/src/treasury.ts
var MAX_MEMBERS = 16;
var MembersTy = vec(recordTy({ weight: U64Ty, who: Bytes32Ty }), MAX_MEMBERS);
var weigh = (members, test) => members.fold(u64(0n), (m, sum2) => when(test(m.get("who")), sum2.add(m.get("weight")).match(sum2, (x) => x), sum2));
function checkGroup(g) {
  const members = [...g.members].sort((a, b) => compareBytes(a.who, b.who)), sum2 = members.reduce((n, m) => n + m.weight, 0n);
  if (!members.length || members.length > MAX_MEMBERS || members.some((m, i) => m.weight <= 0n || i > 0 && equalBytes(members[i - 1].who, m.who)) || g.threshold <= 0n || g.threshold > sum2 || sum2 >= 1n << 63n) throw new TypeError("group: members");
  return { members, threshold: g.threshold };
}
var wireMembers = (g) => g.members.map((m) => ({ weight: m.weight, who: m.who }));
var id322 = (d, k) => fixedBytes(expectTag(d[k], "bytes").value);
var int2 = (d, k) => expectTag(d[k], "uint").value;
var readGroup = (d) => checkGroup({
  threshold: int2(d, "threshold"),
  members: expectTag(d.members, "array").items.map((m) => ({ who: id322(asRecord(m), "who"), weight: int2(asRecord(m), "weight") }))
});
var TREASURY_ERRORS = { 1301: "treasury:wrong_action", 1302: "treasury:not_enough_signers" };
var TREASURY_APPROVAL = statementType("chronolog-ledger/kit/treasury/approval/v1");
var ApprovalTy = recordTy({ plan: Bytes32Ty });
var approvedBy = (who) => tx.statements.any((s) => and(
  s.get("typeId").eq(id(TREASURY_APPROVAL)),
  s.get("signers").contains(who),
  s.get("payload").decode(ApprovalTy).has((a) => a.get("plan").eq(tx.plan))
));
var TreasuryDatumTy = recordTy({ members: MembersTy, threshold: U64Ty });
var { program: treasury, ref: TREASURY_REF } = predicate(TreasuryDatumTy, UnitTy, (d) => {
  const agreed = rules([d.get("threshold").le(weigh(d.get("members"), (who) => or(signedBy(who), approvedBy(who)))), 1302]);
  return tx.target.cases(inItsName(agreed), reject(1301));
});
var treasuryDatum = (g) => wire({ members: wireMembers(g), threshold: g.threshold });
var treasuryOf = (g, holds) => ({ ...holds, ownership: guardedBy(TREASURY_REF), datum: treasuryDatum(checkGroup(g)) });
var readTreasury = (object) => readTerms(object, TREASURY_REF, readGroup, treasuryDatum);
var approve = (body, member) => signStatement(body, TREASURY_APPROVAL, wire({ plan: planId(body) }), [member]);
var spendTreasury = (object) => ({ object, redeemer: wire({ _unit: true }) });
var asTreasury = (object, signers) => ({ object, redeemer: wire({ _unit: true }), signers });
var MOTION_CONSENT = statementType("chronolog-ledger/kit/motion/consent/v1");
var MOTION_ERRORS = {
  1311: "motion:wrong_action",
  1312: "motion:closed",
  1313: "motion:not_carried",
  1314: "motion:wrong_payout",
  1315: "motion:still_open"
};
var MotionDatumTy = recordTy({ closesMs: U64Ty, members: MembersTy, payee: Bytes32Ty, returnTo: Bytes32Ty, threshold: U64Ty });
var MotionRedeemerTy = variantTy({ Carry: UnitTy, Return: UnitTy });
var ConsentTy = recordTy({ motion: Bytes32Ty, version: U64Ty });
var paysAll = (d, i, who) => self(i, (m) => allocated(i, (o) => and(paysTo(o, d.get(who)), o.get("resources").eq(m.get("resources")))));
var consents = (m) => (who) => tx.statements.any((s) => and(
  s.get("typeId").eq(id(MOTION_CONSENT)),
  s.get("signers").contains(who),
  s.get("payload").decode(ConsentTy).has((c) => and(c.get("motion").eq(m.get("objectId")), c.get("version").eq(m.get("version"))))
));
var carry = (d, i) => rules(
  [tx.now.lt(d.get("closesMs")), 1312],
  [self(i, (m) => d.get("threshold").le(weigh(d.get("members"), (who) => or(signedBy(who), consents(m)(who))))), 1313],
  [paysAll(d, i, "payee"), 1314]
);
var giveBack = (d, i) => rules([or(d.get("closesMs").le(tx.now), signedBy(d.get("payee"))), 1315], [paysAll(d, i, "returnTo"), 1314]);
var { program: motion, ref: MOTION_REF } = predicate(MotionDatumTy, MotionRedeemerTy, (d, act) => tx.target.cases({
  Input: (i) => act.cases({ Carry: () => carry(d, i), Return: () => giveBack(d, i) })
}, reject(1311)));
var motionDatum = (t) => wire({ closesMs: t.closesMs, members: wireMembers(t), payee: t.payee, returnTo: t.returnTo, threshold: t.threshold });
var moveThat = (t, resources) => ({ ownership: guardedBy(MOTION_REF), datum: motionDatum({ ...t, ...checkGroup(t) }), resources });
var readMotion = (object) => readTerms(object, MOTION_REF, (d) => ({ ...readGroup(d), closesMs: int2(d, "closesMs"), payee: id322(d, "payee"), returnTo: id322(d, "returnTo") }), motionDatum);
var consent = (ledger, object, member) => signStatement(ledger, MOTION_CONSENT, wire({ motion: object.objectId, version: object.version }), [member]);
var settle = (object, name, to, by) => ({
  signers: [by],
  inputs: [{ object, redeemer: action(name) }],
  outputs: [{ ownership: { kind: "ownedByPrincipal", principalId: to }, resources: object.resources, allocatedTo: object }]
});
var carryMotion = (object, t, consents2, by) => ({ ...settle(object, "Carry", t.payee, by), statements: consents2 });
var returnMotion = (object, t, by) => settle(object, "Return", t.returnTo, by);

// packages/kit/src/office.ts
var OFFICE_ERRORS = { 1321: "office:wrong_action", 1322: "office:approved_twice", 1323: "office:not_enough_holders" };
var OfficeDatumTy = recordTy({ role: bytesTy(64), threshold: U64Ty });
var approval = (s) => and(
  s.get("typeId").eq(id(TREASURY_APPROVAL)),
  s.get("signers").length().eq(u64(1n)),
  s.get("payload").decode(ApprovalTy).has((a) => a.get("plan").eq(tx.plan))
);
var signerOf = (s) => s.get("signers").at(u64(0n));
var count = (among, from2, test) => among.fold(from2, (x, n) => when(test(x), n.add(u64(1n)).match(n, (m) => m), n));
var { program: office, ref: OFFICE_REF } = predicate(OfficeDatumTy, UnitTy, (d) => {
  const holds = (who) => tx.hasRole(who, d.get("role"));
  const approved = (s) => and(approval(s), signerOf(s).has((who) => and(holds(who), not(signedBy(who)))));
  const agreed = rules(
    // Everyone counts once, so nobody may be named by two approvals
    [tx.statements.every((s) => or(not(approval(s)), count(tx.statements, u64(0n), (t) => and(approval(t), signerOf(t).eq(signerOf(s)))).eq(u64(1n)))), 1322],
    [d.get("threshold").le(count(tx.statements, count(tx.signers, u64(0n), holds), approved)), 1323]
  );
  return tx.target.cases(inItsName(agreed), reject(1321));
});
var officeDatum = (t) => wire({ role: utf8(t.role), threshold: t.threshold });
function checkOffice(t) {
  if (!t.role || utf8(t.role).length > 64 || t.threshold < 1n || t.threshold > 16n) throw new TypeError("office: terms");
  return t;
}
var officeOf = (t, holds) => ({ ...holds, ownership: guardedBy(OFFICE_REF), datum: officeDatum(checkOffice(t)) });
var readOffice = (object) => readTerms(object, OFFICE_REF, (d) => checkOffice({ role: new TextDecoder("utf-8", { fatal: true }).decode(expectTag(d.role, "bytes").value), threshold: expectTag(d.threshold, "uint").value }), officeDatum);

// packages/kit/src/person.ts
var MAX_DEVICES = 16;
var PERSON_ERRORS = {
  1331: "person:wrong_action",
  1332: "person:not_a_device",
  1333: "person:not_agreed",
  1334: "person:too_soon",
  1335: "person:wrong_successor"
};
var RulesTy = recordTy({ devices: vec(Bytes32Ty, MAX_DEVICES), members: MembersTy, threshold: U64Ty, waitMs: U64Ty });
var PersonDatumTy = recordTy({ pending: option(recordTy({ readyAtMs: U64Ty, rules: RulesTy })), rules: RulesTy });
var PersonRedeemerTy = variantTy({ Add: UnitTy, Change: UnitTy, Finish: UnitTy, Propose: UnitTy, Stop: UnitTy, Use: UnitTy });
var goesOn = (i, test, spends = no) => self(i, (m) => tx.outputs.any((o) => and(
  o.get("identity").cases({ Successor: (j) => j.eq(i) }, no),
  o.get("ownership").eq(m.get("ownership")),
  or(spends, o.get("resources").eq(m.get("resources"))),
  o.get("hasCapability").eq(m.get("hasCapability")),
  o.get("datumBytes").decode(PersonDatumTy).has(test)
)));
var agrees = (who) => or(signedBy(who), approvedBy(who));
var { program: person, ref: PERSON_REF } = predicate(PersonDatumTy, PersonRedeemerTy, (d, act) => {
  const now = d.get("rules"), wrong = reject(1331), device = now.get("devices").any(agrees);
  const chosen = now.get("threshold").le(weigh(now.get("members"), agrees));
  const kept = (n) => n.get("rules").eq(now), settled = (n) => n.get("pending").isNone(), someone = (r) => r.get("devices").any(() => yes);
  return tx.target.cases({ ...inItsName(act.cases({ Use: () => rules([device, 1332]) }, wrong)), Input: (i) => act.cases({
    Use: () => rules([device, 1332], [goesOn(i, (n) => n.eq(d), yes), 1335]),
    Add: () => rules([device, 1332], [goesOn(i, (n) => and(
      n.get("pending").eq(d.get("pending")),
      n.get("rules").get("members").eq(now.get("members")),
      n.get("rules").get("threshold").eq(now.get("threshold")),
      n.get("rules").get("waitMs").eq(now.get("waitMs")),
      now.get("devices").every((x) => n.get("rules").get("devices").contains(x))
    )), 1335]),
    Propose: () => rules(
      [or(device, chosen), 1333],
      [goesOn(i, (n) => and(kept(n), n.get("pending").has((p) => someone(p.get("rules"))))), 1335],
      [goesOn(i, (n) => n.get("pending").has((p) => tx.now.add(now.get("waitMs")).has((t) => t.le(p.get("readyAtMs"))))), 1334]
    ),
    Stop: () => rules([or(device, chosen), 1333], [goesOn(i, (n) => and(kept(n), settled(n))), 1335]),
    Change: () => rules([device, 1332], [chosen, 1333], [goesOn(i, (n) => and(settled(n), someone(n.get("rules")))), 1335]),
    Finish: () => rules(
      [d.get("pending").has((p) => p.get("readyAtMs").le(tx.now)), 1334],
      [goesOn(i, (n) => and(settled(n), d.get("pending").has((p) => p.get("rules").eq(n.get("rules"))))), 1335]
    )
  }) }, wrong);
});
var NOBODY = { members: [], threshold: 1n };
var wireRules = (r) => {
  const g = r.recovery ?? NOBODY;
  return { devices: r.devices, members: wireMembers(g), threshold: g.threshold, waitMs: r.waitMs };
};
var personDatum = (t) => wire({ pending: t.pending ? [1, { readyAtMs: t.pending.readyAtMs, rules: wireRules(t.pending) }] : null, rules: wireRules(t) });
function checkRules(r) {
  const devices = [...r.devices].sort(compareBytes);
  if (!devices.length || devices.length > MAX_DEVICES || devices.some((d, i) => i > 0 && equalBytes(devices[i - 1], d)) || r.waitMs <= 0n) throw new TypeError("person: rules");
  return { devices, recovery: r.recovery && checkGroup(r.recovery), waitMs: r.waitMs };
}
var output = (t, holds) => ({ ...holds, ownership: guardedBy(PERSON_REF), datum: personDatum(t) });
var personOf = (r, holds = {}) => output({ ...checkRules({ ...r, recovery: r.recovery ?? null }), pending: null }, holds);
var readPerson = (object) => readTerms(object, PERSON_REF, (d) => {
  const id3 = (v) => fixedBytes(expectTag(v, "bytes").value), int3 = (v) => expectTag(v, "uint").value, items = (v) => expectTag(v, "array").items;
  const rulesOf = (v) => {
    const r = asRecord(v), group = { threshold: int3(r.threshold), members: items(r.members).map((m) => ({ who: id3(asRecord(m).who), weight: int3(asRecord(m).weight) })) };
    return { devices: items(r.devices).map(id3), waitMs: int3(r.waitMs), recovery: !group.members.length && group.threshold === NOBODY.threshold ? null : group };
  };
  const p = d.pending?.tag === "null" ? null : asRecord(items(d.pending)[1]);
  return { ...rulesOf(d.rules), pending: p && { ...rulesOf(p.rules), readyAtMs: int3(p.readyAtMs) } };
}, personDatum);
var termsOf = (object) => {
  const t = readPerson(object);
  if (!t) throw new TypeError("person: not an account of a person");
  return t;
};
var asPerson = (object, device) => ({ object, redeemer: action("Use"), signers: [device] });
var usePerson = (object, resources = object.resources) => ({ input: { object, redeemer: action("Use") }, output: { ...output(termsOf(object), { resources, capability: object.capability }), successorOf: object } });
var go = (object, t, how, signers) => ({
  signers,
  inputs: [{ object, redeemer: action(how) }],
  outputs: [{ ...output(t, { resources: object.resources, capability: object.capability }), successorOf: object }]
});
var addDevices = (object, devices, device) => {
  const t = termsOf(object);
  return go(object, { ...checkRules({ ...t, devices: [...t.devices, ...devices] }), pending: t.pending }, "Add", [device]);
};
var changed = (t, change3) => checkRules({
  devices: change3.devices ?? t.devices,
  waitMs: change3.waitMs ?? t.waitMs,
  recovery: change3.recovery === void 0 ? t.recovery : change3.recovery
});
var proposeChange = (object, change3, readyAtMs, signers) => {
  const t = termsOf(object);
  return go(object, { ...t, pending: { ...changed(t, change3), readyAtMs } }, "Propose", signers);
};
var stopChange = (object, signers) => go(object, { ...termsOf(object), pending: null }, "Stop", signers);
var changeNow = (object, change3, signers) => go(object, { ...changed(termsOf(object), change3), pending: null }, "Change", signers);
var finishChange = (object, by) => {
  const { pending } = termsOf(object);
  if (!pending) throw new TypeError("person: no change under way");
  return go(object, { devices: pending.devices, recovery: pending.recovery, waitMs: pending.waitMs, pending: null }, "Finish", [by]);
};

// packages/kit/src/offers.ts
var OFFER_ERRORS = {
  1401: "offer:wrong_action",
  1402: "offer:expired",
  1403: "offer:not_paid",
  1404: "offer:not_maker",
  1405: "offer:nothing_taken"
};
var OfferRedeemerTy = variantTy({ Take: UnitTy, Withdraw: UnitTy });
var guard = (d, act, take2) => tx.target.cases({ Input: (i) => act.cases({
  Take: () => when(tx.now.lt(d.get("expiresMs")), take2(i), reject(1402)),
  Withdraw: () => rules([signedBy(d.get("maker")), 1404])
}) }, reject(1401));
var OfferDatumTy = recordTy({ expiresMs: U64Ty, maker: Bytes32Ty, price: ResourceEntryView });
var { program: offer, ref: OFFER_REF } = predicate(OfferDatumTy, OfferRedeemerTy, (d, act) => guard(d, act, (i) => rules([allocated(i, (o) => and(paysTo(o, d.get("maker")), holdsExactly(o, d.get("price")))), 1403])));
var OrderDatumTy = recordTy({ den: U256Ty, expiresMs: U64Ty, maker: Bytes32Ty, num: U256Ty, payIn: Bytes32Ty, sells: Bytes32Ty });
var zero2 = u256(0n);
var unsold = (d, i) => tx.outputs.fold(zero2, (o, n) => when(continues(o, i), held(o, d.get("sells")), n));
var covers = (d, i, sold) => tx.outputs.any((o) => and(
  o.get("allocatedTo").is(i),
  paysTo(o, d.get("maker")),
  held(o, d.get("payIn")).mulDiv(d.get("den"), d.get("num")).has((paidFor) => sold.le(paidFor))
));
var { program: order, ref: ORDER_REF } = predicate(OrderDatumTy, OfferRedeemerTy, (d, act) => guard(d, act, (i) => tx.inputs.at(i).match(reject(1401), (o) => held(o, d.get("sells")).sub(unsold(d, i)).match(reject(1405), (sold) => rules([zero2.lt(sold), 1405], [covers(d, i, sold), 1403])))));
var id2 = (d, k) => fixedBytes(expectTag(d[k], "bytes").value);
var wireEntry = (r) => ({ amount: u256ToBytes(quantity(r)), resourceId: r.resourceId, units: isUnits(r) ? r.units : [] });
var owner4 = (principalId) => ({ kind: "ownedByPrincipal", principalId });
var offerDatum = (t) => wire({ expiresMs: t.expiresMs, maker: t.maker, price: wireEntry(t.price) });
var makeOffer = (t, goods) => ({ ownership: guardedBy(OFFER_REF), datum: offerDatum(t), resources: goods });
var readOffer = (object) => readTerms(object, OFFER_REF, (d) => {
  const p = asRecord(d.price), units = expectTag(p.units, "array").items.map((u) => fixedBytes(expectTag(u, "bytes").value));
  return {
    maker: id2(d, "maker"),
    expiresMs: expectTag(d.expiresMs, "uint").value,
    price: units.length ? { resourceId: id2(p, "resourceId"), units } : { resourceId: id2(p, "resourceId"), amount: bytesToU256(id2(p, "amount")) }
  };
}, offerDatum);
var paying = (by, p) => ({ inputs: p.from.map((object) => ({ object })), change: (p.change ?? []).map((r) => ({ ownership: owner4(by), resources: [r] })) });
function takeOffer(object, t, by, payment) {
  const { inputs, change: change3 } = paying(by, payment);
  return { signers: [by], inputs: [{ object, redeemer: action("Take") }, ...inputs], outputs: [
    { ownership: owner4(t.maker), resources: [t.price], allocatedTo: object },
    { ownership: owner4(by), resources: object.resources },
    ...change3
  ] };
}
var orderDatum = (t) => wire({ den: u256ToBytes(t.den), expiresMs: t.expiresMs, maker: t.maker, num: u256ToBytes(t.num), payIn: t.payIn, sells: t.sells });
function makeOrder(t, amount) {
  if (t.num <= 0n || t.den <= 0n) throw new TypeError("order: rate");
  return { ownership: guardedBy(ORDER_REF), datum: orderDatum(t), resources: [{ resourceId: t.sells, amount }] };
}
var readOrder = (object) => readTerms(object, ORDER_REF, (d) => ({
  maker: id2(d, "maker"),
  sells: id2(d, "sells"),
  payIn: id2(d, "payIn"),
  num: bytesToU256(id2(d, "num")),
  den: bytesToU256(id2(d, "den")),
  expiresMs: expectTag(d.expiresMs, "uint").value
}), orderDatum);
var orderPrice = (t, amount) => (amount * t.num + t.den - 1n) / t.den;
function takeOrder(object, t, amount, by, payment) {
  const [r] = object.resources;
  if (!r || isUnits(r) || amount <= 0n || amount > r.amount) throw new TypeError("order: amount");
  const { inputs, change: change3 } = paying(by, payment), rest = r.amount - amount;
  return { signers: [by], inputs: [{ object, redeemer: action("Take") }, ...inputs], outputs: [
    { ownership: owner4(t.maker), resources: [{ resourceId: t.payIn, amount: orderPrice(t, amount) }], allocatedTo: object },
    { ownership: owner4(by), resources: [{ resourceId: t.sells, amount }] },
    ...rest ? [{ ownership: object.ownership, datum: object.datum, resources: [{ resourceId: t.sells, amount: rest }], successorOf: object }] : [],
    ...change3
  ] };
}
var withdrawOffer = (object, maker) => ({
  signers: [maker],
  inputs: [{ object, redeemer: action("Withdraw") }],
  outputs: [{ ownership: owner4(maker), resources: object.resources }]
});
var swap = (a, b) => ({
  signers: [a.who, b.who],
  inputs: [{ object: a.gives }, { object: b.gives }],
  outputs: [{ ownership: owner4(b.who), resources: a.gives.resources }, { ownership: owner4(a.who), resources: b.gives.resources }]
});

// packages/kit/src/handover.ts
var HANDOVER = statementType("chronolog-ledger/kit/bridge/handover/v1");
var StateTy = recordTy({ root: Bytes32Ty, throughMs: U64Ty });
var CommitteeTy = vec(recordTy({ id: Bytes32Ty, weight: U64Ty }), MAX_COMMITTEE);
var HandoverTy = recordTy({ contract: Bytes32Ty, era: U64Ty, from: CommitteeTy, last: StateTy, to: Bytes32Ty });
var NamedCommitteeTy = recordTy({ [COMMITTEE]: CommitteeTy });
var said = tx.statements.at(u64(0n)).match(noneOf(HandoverTy), (s) => when(
  tx.statements.every((x) => and(x.get("typeId").eq(id(HANDOVER)), x.get("payload").eq(s.get("payload")))),
  s.get("payload").decode(HandoverTy),
  noneOf(HandoverTy)
));
var weight = (m) => m.get("weight").wide();
var signedIt = (m) => tx.statements.any((s) => s.get("signers").contains(m.get("id")));
var quorum = (from2) => total(from2, weight).mul(u256(2n)).has((two) => total(from2, (m) => when(signedIt(m), weight(m), u256(0n))).mul(u256(3n)).has((three) => two.lt(three)));
var handover = (who, otherwise, then) => said.match(otherwise, (h) => when(
  and(h.get("contract").eq(who.contract), h.get("era").eq(who.era), h.get("last").get("throughMs").le(tx.now), digestOf(recordOf(NamedCommitteeTy, { [COMMITTEE]: h.get("from") })).eq(who.trust), quorum(h.get("from"))),
  then(h),
  reject(1512)
));
function signHandover(ledger, h, signers) {
  const payload = wire({ contract: h.contract, era: h.era, from: h.from.members.map((m) => ({ id: m.principalId, weight: m.weight })), last: h.last, to: committeeConfigHash(h.to) });
  return Array.from({ length: Math.ceil(signers.length / 16) }, (_, i) => signStatement(ledger, HANDOVER, payload, signers.slice(16 * i, 16 * i + 16)));
}
var HANDOVER_FUEL = 1500000n;
function readHandover(statements) {
  const [first] = statements;
  if (!first || !statements.every((s) => equalBytes(s.core.typeId, HANDOVER) && equalBytes(s.core.payload, first.core.payload))) throw new TypeError("handover: not one handover");
  const f = asRecord(decodeLedgerCbor(first.core.payload)), last = asRecord(expectTag(f.last, "map"));
  return { contract: id32(f, "contract"), era: int(f, "era"), last: { root: id32(last, "root"), throughMs: int(last, "throughMs") }, to: id32(f, "to") };
}

// packages/kit/src/bridge.ts
var BRIDGE_ERRORS = {
  1501: "bridge:wrong_action",
  1502: "bridge:wrong_ledger",
  1503: "bridge:malformed",
  1504: "bridge:one_message",
  1505: "bridge:unbacked",
  1506: "bridge:no_message",
  1507: "bridge:wrong_amount",
  1508: "bridge:wrong_payout",
  1509: "bridge:not_open",
  1510: "bridge:not_closed",
  1511: "bridge:bad_change",
  1512: "bridge:bad_handover"
};
var CLOSING_SLACK_MS = 600000n;
var DepositTy = recordTy({ amount: U256Ty, from: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty });
var ExitTy = recordTy({ amount: U256Ty, claim: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty });
var PeerTy = recordTy({ base: option(StateTy), domain: Bytes32Ty, era: U64Ty, log: Bytes32Ty, trust: Bytes32Ty });
var ClosingTy = recordTy({ sinceMs: U64Ty, state: option(StateTy) });
var VaultTy = recordTy({ asset: Bytes32Ty, away: PeerTy, claim: Bytes32Ty, closing: option(ClosingTy), limit: U256Ty, waitMs: U64Ty });
var BridgeDatumTy = variantTy({ Deposit: DepositTy, Exit: ExitTy, Peer: PeerTy, Vault: VaultTy });
var zero3 = u256(0n);
var none64 = u64(0n);
var one = u64(1n);
var guardedIn = (o, guard2) => o.get("ownership").cases({ OwnedByPredicate: (g) => and(g.get("predicateRef").eq(guard2), g.get("checkOnInit")) }, no);
var says = (o, kind, guard2, test) => and(guardedIn(o, guard2), o.get("datumBytes").decode(BridgeDatumTy).has((d) => d.cases({ [kind]: test }, no)));
var count2 = (xs, test) => xs.fold(none64, (x, n) => when(test(x), n.add(one).match(n, (m) => m), n));
var bare = (o) => and(o.get("resources").length().eq(none64), not(o.get("hasCapability")));
var change = (direction, resource) => total(tx.deltas, (d) => when(
  and(d.get("entry").get("resourceId").eq(resource), d.get("direction").cases({ [direction]: () => yes }, no)),
  d.get("entry").get("amount"),
  zero3
));
var paidTo = (to, resource) => total(tx.outputs, (o) => when(paysTo(o, to), held(o, resource), zero3));
var theImport = (test) => and(tx.imports.length().eq(one), tx.imports.at(none64).has((x) => and(x.get("target").eq(tx.target), test(x))));
var objectIn = (x, test) => x.get("row").cases({ Object: test }, no);
var stateOf = (x) => recordOf(StateTy, { root: x.get("stateRoot"), throughMs: x.get("throughMs") });
var source = (x, p) => and(x.get("sourceLogId").eq(p.get("log")), x.get("sourceDomainIdHash").eq(p.get("domain")));
var from = (x, p, s) => and(source(x, p), s.eq(stateOf(x)));
var known = (x, p) => and(source(x, p), or(p.get("base").is(stateOf(x)), and(
  x.get("committee").eq(p.get("trust")),
  p.get("base").match(yes, (s) => s.get("throughMs").lt(x.get("throughMs")))
)));
var isPast = (x) => x.get("throughMs").le(tx.now);
var later = (noted, s) => noted.match(yes, (n) => n.get("throughMs").lt(s.get("throughMs")));
var notEarlier = (noted, s) => or(noted.is(s), later(noted, s));
var handedOver = (h, p, q) => and(notEarlier(p.get("base"), h.get("last")), p.get("era").add(one).has((era) => q.eq(recordOf(
  PeerTy,
  { base: someOf(h.get("last")), domain: p.get("domain"), era, log: p.get("log"), trust: h.get("to") }
))));
var handed = (i, p, otherwise, then) => tx.inputs.at(i).match(reject(1501), (own) => handover({ contract: own.get("objectId"), trust: p.get("trust"), era: p.get("era") }, otherwise, then));
var deposited = (m) => rules(
  [tx.refs.any((r) => and(r.get("objectId").eq(m.get("vault")), says(r, "Vault", tx.self, (v) => v.get("closing").isNone()))), 1509],
  [and(settlesNothing, tx.refs.any((r) => and(r.get("objectId").eq(m.get("vault")), says(r, "Vault", tx.self, (v) => tx.accounts.any((a) => and(
    a.get("object").is(m.get("vault")),
    a.get("resourceId").eq(v.get("asset")),
    a.get("takenOut").eq(zero3),
    a.get("paidIn").eq(m.get("amount")),
    a.get("balance").add(m.get("amount")).has((n) => n.le(v.get("limit")))
  )))))), 1505]
);
var burned = (m) => rules([and(change("Mint", m.get("claim")).eq(zero3), change("Burn", m.get("claim")).eq(m.get("amount"))), 1505]);
var announced = (o, sound, truth) => when(
  not(and(bare(o), sound, o.get("identity").cases({ Fresh: () => yes }, no))),
  reject(1503),
  when(count2(tx.outputs, (x) => guardedIn(x, tx.self)).eq(one), truth, reject(1504))
);
var opened = (o, v) => rules([and(bare(o), zero3.lt(v.get("limit")), or(
  and(o.get("identity").cases({ Fresh: () => yes }, no), v.get("closing").isNone(), v.get("away").get("base").isNone()),
  goesOn2(o, "Vault")
)), 1503]);
var goesOn2 = (o, kind) => o.get("identity").cases({ Successor: (i) => tx.inputs.at(i).has((p) => says(p, kind, tx.self, () => yes)) }, no);
var before = (v, c) => c.get("sinceMs").add(v.get("waitMs")).match(yes, (end) => tx.now.lt(end));
var mayClose = (v, vault2, c) => or(
  and(
    tx.imports.length().eq(none64),
    c.get("state").eq(v.get("away").get("base")),
    tx.refs.any((r) => says(r, "Deposit", tx.self, (m) => and(m.get("vault").eq(vault2), signedBy(m.get("from")))))
  ),
  theImport((x) => and(
    known(x, v.get("away")),
    isPast(x),
    c.get("state").is(stateOf(x)),
    x.get("row").cases({ Account: (a) => and(a.get("resourceId").eq(v.get("claim")), signedBy(a.get("owner"))) }, no)
  ))
);
var near = (at) => and(at.add(u64(CLOSING_SLACK_MS)).has((t) => tx.now.le(t)), tx.now.add(u64(CLOSING_SLACK_MS)).has((t) => at.le(t)));
var afterShowing = (was, s) => when(
  and(later(was.get("state"), s), was.get("sinceMs").le(s.get("throughMs"))),
  noneOf(ClosingTy),
  someOf(recordOf(ClosingTy, { sinceMs: was.get("sinceMs"), state: someOf(s) }))
);
var shown = (v, was, becomes3) => and(before(v, was), theImport((x) => and(known(x, v.get("away")), isPast(x), later(was.get("state"), stateOf(x)), becomes3.eq(afterShowing(was, stateOf(x))))));
var follows = (h, v, w) => and(handedOver(h, v.get("away"), w.get("away")), v.get("closing").match(
  w.get("closing").isNone(),
  (was) => and(before(v, was), notEarlier(was.get("state"), h.get("last")), w.get("closing").eq(afterShowing(was, h.get("last"))))
));
var becomes = (i, test) => rules([tx.inputs.at(i).has((own) => tx.outputs.any((o) => and(
  o.get("identity").cases({ Successor: (j) => j.eq(i) }, no),
  o.get("ownership").eq(own.get("ownership")),
  o.get("datumBytes").decode(BridgeDatumTy).has((d) => test(own, d))
))), 1511]);
var sameTerms = (v, w) => and(...["asset", "claim", "limit", "waitMs"].map((k) => w.get(k).eq(v.get(k))));
var moves = (i, v) => handed(
  i,
  v.get("away"),
  becomes(i, (own, d) => d.cases({ Vault: (w) => and(
    sameTerms(v, w),
    w.get("away").eq(v.get("away")),
    v.get("closing").match(w.get("closing").has((c) => and(near(c.get("sinceMs")), mayClose(v, own.get("objectId"), c))), (was) => shown(v, was, w.get("closing")))
  ) }, no)),
  (h) => becomes(i, (_own, d) => d.cases({ Vault: (w) => and(sameTerms(v, w), follows(h, v, w)) }, no))
);
var pays = (v, vault2, a) => {
  const inputs = tx.inputs.length(), amount = a.get("takenOut"), noInputs = inputs.eq(none64);
  const exact = (m) => and(m.get("amount").eq(amount), amount.le(paidTo(m.get("to"), v.get("asset"))));
  const exit = (x) => objectIn(x, (o) => says(o, "Exit", tx.self, (m) => and(m.get("vault").eq(vault2), m.get("claim").eq(v.get("claim")), exact(m))));
  const claimed = (x) => x.get("row").cases({
    Account: (r) => and(r.get("resourceId").eq(v.get("claim")), r.get("balance").eq(amount), signedBy(r.get("owner"))),
    Object: (o) => o.get("ownership").cases({ OwnedByPrincipal: (who) => and(signedBy(who), held(o, v.get("claim")).eq(amount)) }, no)
  }, no);
  const returned = (state) => and(inputs.eq(one), tx.inputs.at(none64).has((o) => says(o, "Deposit", tx.self, (m) => and(
    m.get("vault").eq(vault2),
    m.get("amount").eq(amount),
    amount.le(paidTo(m.get("from"), v.get("asset"))),
    state.match(tx.imports.length().eq(none64), (s) => theImport((x) => and(from(x, v.get("away"), s), x.get("row").cases({ Unused: (u) => and(
      u.get("actor").eq(v.get("claim")),
      u.get("importId").eq(objectImportId(tx.logId, tx.domain, o.get("objectId")))
    ) }, no))))
  ))));
  return rules(
    [and(
      a.get("resourceId").eq(v.get("asset")),
      tx.deltas.length().eq(none64),
      tx.accounts.every((x) => or(x.get("takenOut").eq(zero3), and(x.get("owner").eq(a.get("owner")), x.get("resourceId").eq(a.get("resourceId")))))
    ), 1501],
    [v.get("closing").match(yes, (c) => not(before(v, c))), 1510],
    [v.get("closing").match(and(noInputs, theImport((x) => and(known(x, v.get("away")), exit(x)))), (c) => when(
      noInputs,
      c.get("state").has((s) => theImport((x) => and(from(x, v.get("away"), s), or(exit(x), claimed(x))))),
      returned(c.get("state"))
    )), 1508]
  );
};
var { program: vault, ref: VAULT_REF } = predicate(BridgeDatumTy, UnitTy, (d) => tx.target.cases({
  Input: (i) => d.cases({
    Vault: (v) => moves(i, v),
    Peer: (p) => handed(i, p, reject(1511), (h) => becomes(i, (_own, e) => e.cases({ Peer: (q) => handedOver(h, p, q) }, no))),
    Deposit: (m) => rules([tx.accounts.any((a) => and(a.get("object").is(m.get("vault")), zero3.lt(a.get("takenOut")))), 1501])
  }, reject(1501)),
  // Nobody makes a peer: genesis holds it, or anyone could make one that still believes a committee that handed over
  OutputInit: (i) => tx.outputs.at(i).match(reject(1501), (o) => d.cases({
    Deposit: (m) => announced(o, zero3.lt(m.get("amount")), deposited(m)),
    Exit: (m) => announced(o, zero3.lt(m.get("amount")), burned(m)),
    Peer: () => rules([and(bare(o), goesOn2(o, "Peer")), 1503]),
    Vault: (v) => opened(o, v)
  })),
  Withdrawal: (i) => tx.accounts.at(i).match(reject(1501), (a) => a.get("object").match(reject(1501), (own) => d.cases({ Vault: (v) => pays(v, own, a) }, reject(1501))))
}, reject(1501)));
function claimPolicy(home, away, claim2, peer2, messages) {
  const guard2 = id(VAULT_REF[1]), vaultId = id(home.vault);
  const isMessage = (o, kind, test) => and(guardedIn(o, id(messages.ref[1])), o.get("datumBytes").decode(messages.datumTy).has((d) => d.cases({ [kind]: test }, no)));
  return predicate(UnitTy, UnitTy, () => tx.target.cases({ ResourceDelta: (i) => tx.deltas.at(i).match(reject(1501), (d) => {
    const amount = d.get("entry").get("amount");
    const deposit2 = (test) => theImport((x) => and(tx.refs.any((r) => and(r.get("objectId").eq(id(peer2)), says(r, "Peer", guard2, (p) => known(x, p)))), objectIn(x, (o) => isMessage(o, "Deposit", (m) => and(m.get("vault").eq(vaultId), test(m))))));
    return when(not(and(tx.logId.eq(id(away.logId)), tx.domain.eq(id(sha256(utf8(away.domainId)))), tx.deltas.length().eq(one))), reject(1502), d.get("direction").cases({
      Mint: () => rules(
        [deposit2(() => yes), 1506],
        [deposit2((m) => m.get("amount").eq(amount)), 1507],
        [and(tx.inputs.length().eq(none64), tx.accounts.every((a) => a.get("takenOut").eq(zero3)), deposit2((m) => amount.le(paidTo(m.get("to"), id(claim2))))), 1508]
      ),
      Burn: () => rules([and(tx.imports.length().eq(none64), tx.outputs.any((o) => isMessage(o, "Exit", (m) => and(m.get("vault").eq(vaultId), m.get("claim").eq(id(claim2)), m.get("amount").eq(amount))))), 1506])
    }));
  }) }, reject(1501)));
}
var guarded = judgedBy(VAULT_REF);
var wirePeer = (p) => ({ base: optional(p.base), domain: p.domainIdHash, era: p.era, log: p.logId, trust: p.trust });
var peerDatum = (p) => wire(["Peer", wirePeer(p)]);
var vaultDatum = (v) => wire(["Vault", {
  asset: v.resourceId,
  away: wirePeer(v.away),
  claim: v.claim,
  closing: optional(v.closing && { sinceMs: v.closing.sinceMs, state: optional(v.closing.state) }),
  limit: u256ToBytes(v.limit),
  waitMs: v.waitMs
}]);
var messageDatum = ({ kind, ...m }) => wire([{ deposit: "Deposit", exit: "Exit" }[kind], { ...m, amount: u256ToBytes(m.amount) }]);
var message = (m) => ({ ownership: guarded, datum: messageDatum(m), redeemer: UNIT });
var readDatum = (o) => readJudged(o, VAULT_REF);
var readState = (x) => ({ root: id32(asRecord(x), "root"), throughMs: int(asRecord(x), "throughMs") });
var peerOf = (f) => ({
  logId: id32(f, "log"),
  domainIdHash: id32(f, "domain"),
  era: int(f, "era"),
  trust: id32(f, "trust"),
  base: optionOf(f.base, readState)
});
function readPeer(o) {
  const d = readDatum(o);
  return d?.name === "Peer" ? peerOf(d.fields) : null;
}
function readVault(o) {
  const d = readDatum(o);
  if (d?.name !== "Vault") return null;
  const f = d.fields;
  return {
    resourceId: id32(f, "asset"),
    claim: id32(f, "claim"),
    away: peerOf(asRecord(f.away)),
    limit: amountOf(f, "limit"),
    waitMs: int(f, "waitMs"),
    closing: optionOf(f.closing, (x) => ({ sinceMs: int(asRecord(x), "sinceMs"), state: optionOf(asRecord(x).state, readState) }))
  };
}
function readMessage(o) {
  const d = readDatum(o);
  if (!d || d.name === "Vault" || d.name === "Peer") return null;
  const f = d.fields;
  const base = { vault: id32(f, "vault"), to: id32(f, "to"), amount: amountOf(f, "amount") };
  return d.name === "Deposit" ? { kind: "deposit", ...base, from: id32(f, "from") } : { kind: "exit", ...base, claim: id32(f, "claim") };
}
var claimAsset = (away) => asset({ ...away, authorityCutMs: 0n }, away.issuer, { name: away.name, ...away.decimals === void 0 ? {} : { decimals: away.decimals } });
var peer = (side, trust, era = 0n) => ({ logId: side.logId, domainIdHash: sha256(utf8(side.domainId)), trust, era, base: null });
function openVault(t, by, commandId = newCommandId()) {
  const terms = {
    resourceId: t.resourceId,
    claim: claimAsset(t.away).resourceId,
    away: peer(t.away, t.trust, t.era),
    limit: t.limit,
    waitMs: t.waitMs,
    closing: null
  };
  return { signers: [by], commandId, outputs: [{ ownership: guarded, datum: vaultDatum(terms), redeemer: UNIT }] };
}
var termsOf2 = (o) => {
  const terms = readVault(o);
  if (!terms) throw new TypeError("bridge: not a vault");
  return terms;
};
var draw = (object, terms, amount) => ({ principalId: accountOf(object), resourceId: terms.resourceId, amount, redeemer: UNIT });
var forAccount = (object, terms) => ({ withdraw: accountOf(object), resourceId: terms.resourceId });
var next = (object, terms, more, signers, fuel) => ({
  signers,
  ...more,
  inputs: [{ object, redeemer: UNIT, ...fuel && { fuel } }],
  outputs: [{ ownership: object.ownership, datum: "era" in terms ? peerDatum(terms) : vaultDatum(terms), successorOf: object, redeemer: UNIT }]
});
function payExit(object, x, by) {
  const terms = termsOf2(object), m = x.row.kind === "object" ? readMessage(x.row.object) : null;
  if (m?.kind !== "exit") throw new TypeError("bridge: not an exit");
  return {
    signers: [by],
    refs: [object],
    withdrawals: [draw(object, terms, m.amount)],
    imports: [{ from: x, to: forAccount(object, terms) }],
    outputs: [credit(m.to, { resourceId: terms.resourceId, amount: m.amount })]
  };
}
function startClosing(object, shows, by, nowMs) {
  const terms = termsOf2(object), closing = (state) => ({ ...terms, closing: { sinceMs: nowMs, state } });
  return "deposit" in shows ? next(object, closing(terms.away.base), { refs: [shows.deposit] }, [by]) : next(object, closing(shownBy(shows)), { imports: [{ from: shows, to: object }] }, [by]);
}
function followHandover(object, statements, by) {
  const { to, last } = readHandover(statements), after = (p) => ({ ...p, trust: to, era: p.era + 1n, base: last }), known2 = readPeer(object);
  if (known2) return next(object, after(known2), { statements }, [by], HANDOVER_FUEL);
  const terms = termsOf2(object);
  return next(object, { ...terms, away: after(terms.away), closing: terms.closing && closingAfter(terms.closing, last) }, { statements }, [by], HANDOVER_FUEL);
}
var shownBy = ({ attestation: a }) => ({ root: a.domainStateRoot, throughMs: a.executedThroughMs });
var closingAfter = (was, state) => state.throughMs >= was.sinceMs && (!was.state || state.throughMs > was.state.throughMs) ? null : { ...was, state };
function showState(object, x, by) {
  const terms = termsOf2(object), state = shownBy(x);
  if (!terms.closing) throw new TypeError("bridge: not closing");
  return next(object, { ...terms, closing: closingAfter(terms.closing, state) }, { imports: [{ from: x, to: object }] }, [by]);
}
function takeClaim(object, x, owner5) {
  const terms = termsOf2(object), { row } = x;
  const amount = row.kind === "account" ? row.balance : row.kind === "object" ? claims(row.object.resources, terms.claim) : 0n;
  return {
    signers: [owner5],
    refs: [object],
    withdrawals: [draw(object, terms, amount)],
    imports: [{ from: x, to: forAccount(object, terms) }],
    outputs: [credit(owner5, { resourceId: terms.resourceId, amount })]
  };
}
var claims = (resources, claim2) => resources.reduce((n, r) => n + (equalBytes(r.resourceId, claim2) && !isUnits(r) ? r.amount : 0n), 0n);
function returnDeposit(object, deposit2, proof, by) {
  const terms = termsOf2(object), m = readMessage(deposit2);
  if (m?.kind !== "deposit") throw new TypeError("bridge: not a deposit");
  return {
    signers: [by],
    refs: [object],
    inputs: [{ object: deposit2, redeemer: UNIT }],
    withdrawals: [draw(object, terms, m.amount)],
    imports: proof ? [{ from: proof, to: forAccount(object, terms) }] : [],
    outputs: [credit(m.from, { resourceId: terms.resourceId, amount: m.amount })]
  };
}
var SIGNED = {
  ref: VAULT_REF,
  datumTy: BridgeDatumTy,
  deposit: (m) => message({ kind: "deposit", ...m }),
  readDeposit: (o) => {
    const m = readMessage(o);
    return m?.kind === "deposit" ? m : null;
  },
  exit({ to, ...m }) {
    if ("ticket" in to) throw new TypeError("bridge: this vault knows no tickets");
    return message({ kind: "exit", to, ...m });
  }
};
var Bridge = class {
  constructor(terms, messages = SIGNED) {
    this.terms = terms;
    this.messages = messages;
    const { home, away, trust, era } = terms;
    if (equalBytes(home.logId, away.logId) && home.domainId === away.domainId) throw new TypeError("bridge: one ledger");
    const base = claimAsset(away);
    const datum3 = peerDatum(peer(home, trust, era)), objectId = prefixedHash("chronolog-ledger/kit/bridge/peer/v1", wire([base.resourceId, home.vault, datum3]));
    this.peer = {
      objectId,
      version: 0n,
      domainId: away.domainId,
      ownership: guarded,
      resources: [],
      datum: datum3,
      capability: null,
      provenance: { originLogId: away.logId, originDomainId: away.domainId, createdTxId: none }
    };
    this.policy = claimPolicy(home, away, base.resourceId, objectId, messages);
    this.claim = { ...base, supplyPolicy: "predicate-controlled", policyPredicateRef: this.policy.ref };
  }
  terms;
  messages;
  /** Decides the claim's supply; the away ledger must know it, and `vault`. */
  policy;
  /** The claim, to define on the away ledger. */
  claim;
  /** What the away ledger knows of home, to put in its genesis. It is one object, so it changes for everyone at once, and no other can take its place. */
  peer;
  /** Whether a vault is this bridge's: its object, what it keeps, and whose claims it answers for. */
  matches(object) {
    const v = readVault(object), { home, away } = this.terms;
    return v !== null && equalBytes(object.objectId, home.vault) && equalBytes(v.resourceId, home.resourceId) && equalBytes(v.claim, this.claim.resourceId) && equalBytes(v.away.logId, away.logId) && equalBytes(v.away.domainIdHash, sha256(utf8(away.domainId)));
  }
  /** At home: pay from an account into the vault, for `to` on the other ledger. Output 0 is the message to import there. */
  deposit(object, p, commandId = newCommandId()) {
    if (!this.matches(object)) throw new TypeError("bridge: another vault");
    const { resourceId: resourceId2 } = this.terms.home;
    return {
      signers: [p.from],
      commandId,
      refs: [object],
      withdrawals: [{ principalId: p.from, resourceId: resourceId2, amount: p.amount }],
      outputs: [this.messages.deposit({ vault: object.objectId, ...p }), credit(accountOf(object), { resourceId: resourceId2, amount: p.amount })]
    };
  }
  /** Away: mint what a deposit announces, into the account of whom it names. `known` is the peer as it is now; `by` only carries the message. */
  receive(known2, x, by) {
    if (!equalBytes(known2.objectId, this.peer.objectId)) throw new TypeError("bridge: another peer");
    const m = x.row.kind === "object" ? this.messages.readDeposit(x.row.object) : null;
    if (!m) throw new TypeError("bridge: not a deposit");
    const entry2 = { resourceId: this.claim.resourceId, amount: m.amount };
    return { signers: [by], refs: [known2], imports: [{ from: x, to: { delta: 0 } }], deltas: [{ entry: entry2, direction: "mint", capability: null, redeemer: UNIT }], outputs: [credit(m.to, entry2)] };
  }
  /** Away: burn claims from an account, for `to` to be paid at home. Output 0 is the message to import there (`payExit`). */
  exit(p, commandId = newCommandId()) {
    const claim2 = this.claim.resourceId;
    return {
      signers: [p.from],
      commandId,
      withdrawals: [{ principalId: p.from, resourceId: claim2, amount: p.amount }],
      deltas: [{ entry: { resourceId: claim2, amount: p.amount }, direction: "burn", capability: null, redeemer: UNIT }],
      outputs: [this.messages.exit({ vault: this.terms.home.vault, claim: claim2, to: p.to, amount: p.amount })]
    };
  }
  /** The row that is missing from the away ledger's state while a deposit is not minted there. Prove it with `proveRow` for `returnDeposit`. */
  unminted(deposit2) {
    const { home } = this.terms;
    return { kind: "unused", actor: this.claim.resourceId, importId: importId(home.logId, home.domainId, { kind: "object", object: deposit2 }, 0n) };
  }
};

// packages/kit/src/notes.ts
var ClaimTy = recordTy({ count: U64Ty, from: Bytes32Ty, fromMs: U64Ty, rules: Bytes32Ty, steps: Bytes32Ty, throughMs: U64Ty, to: Bytes32Ty, toMs: U64Ty });
var FindingTy = variantTy({
  Carried: Bytes32Ty,
  Data: ClaimTy,
  Refused: recordTy({ atMs: U64Ty, input: Bytes32Ty, root: Bytes32Ty, rules: Bytes32Ty }),
  Signed: recordTy({ committee: Bytes32Ty, domain: Bytes32Ty, log: Bytes32Ty, root: Bytes32Ty, throughMs: U64Ty }),
  Step: recordTy({ claim: ClaimTy, index: U64Ty })
});
var found = (kind, test) => tx.statements.any((s) => and(s.get("typeId").eq(id(FINDING)), s.get("signers").length().eq(u64(0n)), s.get("payload").decode(FindingTy).has((f) => f.cases({ [kind]: test }, no))));
var NEAR_MS = 600000n;
var SLACK = u64(NEAR_MS);
var near2 = (at) => and(at.add(SLACK).has((t) => tx.now.le(t)), tx.now.add(SLACK).has((t) => at.le(t)));
var passed = (at, ms) => at.add(ms).has((t) => t.le(tx.now));
var guardedIn2 = (o, guard2) => o.get("ownership").cases({ OwnedByPredicate: (g) => and(g.get("predicateRef").eq(guard2), g.get("checkOnInit")) }, no);
var isFresh = (o) => o.get("identity").cases({ Fresh: () => yes }, no);
var bare2 = (o) => and(o.get("resources").length().eq(u64(0n)), not(o.get("hasCapability")));
var RequestTy = recordTy({ atMs: U64Ty, input: Bytes32Ty, vault: Bytes32Ty });
var TicketTy = recordTy({ holder: Bytes32Ty, vault: Bytes32Ty });
var NotesDatumTy = variantTy({ Request: RequestTy, Ticket: TicketTy });
var isTicket = (o, test) => and(guardedIn2(o, tx.self), o.get("datumBytes").decode(NotesDatumTy).has((d) => d.cases({ Ticket: test }, no)));
var passedOn = (i, k) => rules([and(
  or(signedBy(k.get("holder")), tx.accounts.any((a) => and(a.get("object").is(k.get("vault")), u256(0n).lt(a.get("takenOut"))))),
  tx.outputs.any((o) => and(o.get("identity").cases({ Successor: (j) => j.eq(i) }, no), isTicket(o, (n) => and(n.get("vault").eq(k.get("vault")), or(n.get("holder").eq(k.get("holder")), signedBy(k.get("holder")))))))
), 1607]);
var { program: notes, ref: NOTES_REF } = predicate(NotesDatumTy, UnitTy, (d) => tx.target.cases({
  Input: (i) => d.cases({ Ticket: (k) => passedOn(i, k) }, reject(1600)),
  OutputInit: (i) => tx.outputs.at(i).match(reject(1600), (o) => rules([and(bare2(o), d.cases({
    Request: (m) => and(isFresh(o), near2(m.get("atMs")), found("Carried", (x) => x.eq(m.get("input")))),
    Ticket: () => or(isFresh(o), o.get("identity").cases({ Successor: (j) => tx.inputs.at(j).has((b) => isTicket(b, () => yes)) }, no))
  })), 1604]))
}, reject(1600)));
var isRequest = (o, test) => and(guardedIn2(o, id(NOTES_REF[1])), o.get("datumBytes").decode(NotesDatumTy).has((d) => d.cases({ Request: test }, no)));
var guarded2 = judgedBy(NOTES_REF);
function readNote(o) {
  const d = readJudged(o, NOTES_REF), f = d?.fields;
  return !f ? null : d.name === "Request" ? { kind: "request", vault: id32(f, "vault"), input: id32(f, "input"), atMs: int(f, "atMs") } : { kind: "ticket", vault: id32(f, "vault"), holder: id32(f, "holder") };
}
var ticketDatum = (vault2, holder) => wire(["Ticket", { holder: fixedBytes(holder), vault: vault2 }]);
function request(vaultId, t, by, nowMs) {
  const transaction = encodeTransaction(t), input = transactionHash(transaction);
  return {
    signers: [by],
    findings: [{ finding: { kind: "carried", input }, evidence: { kind: "carried", transaction } }],
    outputs: [{ ownership: guarded2, datum: wire(["Request", { atMs: nowMs, input, vault: vaultId }]), redeemer: UNIT }]
  };
}
var openTicket = (vaultId, holder, by) => ({ signers: [by], outputs: [{ ownership: guarded2, datum: ticketDatum(vaultId, holder), redeemer: UNIT }] });
function ticketTo(ticket, holder) {
  const now = readNote(ticket);
  if (now?.kind !== "ticket") throw new TypeError("notes: not a ticket");
  return { input: { object: ticket, redeemer: UNIT }, holder: now.holder, output: { ownership: guarded2, datum: ticketDatum(now.vault, holder ?? now.holder), successorOf: ticket, redeemer: UNIT } };
}
function sellTicket(ticket, to, price) {
  const { input, output: output2, holder } = ticketTo(ticket, to);
  return { signers: [holder, to], inputs: [input], withdrawals: [{ principalId: to, ...price }], outputs: [output2, credit(holder, price)] };
}

// packages/kit/src/posts.ts
var TermsTy = recordTy({ answerMs: U64Ty, askMs: U64Ty, asset: Bytes32Ty, bond: U256Ty, closeMs: U64Ty, fee: U256Ty, finalMs: U64Ty, gate: option(Bytes32Ty), includeMs: U64Ty });
var AwayTy = recordTy({ domain: Bytes32Ty, era: U64Ty, log: Bytes32Ty, rules: Bytes32Ty, trust: Bytes32Ty });
var TipTy = recordTy({ clockMs: U64Ty, post: Bytes32Ty, root: Bytes32Ty, throughMs: U64Ty });
var DepositTy2 = recordTy({ amount: U256Ty, from: Bytes32Ty, to: Bytes32Ty, vault: Bytes32Ty });
var PayeeTy = variantTy({ Account: Bytes32Ty, Ticket: Bytes32Ty });
var ExitTy2 = recordTy({ amount: U256Ty, claim: Bytes32Ty, to: PayeeTy, vault: Bytes32Ty });
var CheckedVaultTy = recordTy({ away: AwayTy, claim: Bytes32Ty, closing: option(U64Ty), founder: Bytes32Ty, limit: U256Ty, terms: TermsTy, tip: option(TipTy) });
var CheckedDatumTy = variantTy({ Deposit: DepositTy2, Exit: ExitTy2, Vault: CheckedVaultTy });
var PostTy = recordTy({ atMs: U64Ty, away: AwayTy, base: Bytes32Ty, by: Bytes32Ty, claim: ClaimTy, madeMs: U64Ty, shown: Bool, terms: TermsTy, vault: Bytes32Ty });
var AsksTy = variantTy({ Data: UnitTy, Omitted: Bytes32Ty, Step: U64Ty });
var QuestionTy = recordTy({ asks: AsksTy, atMs: U64Ty, backMs: U64Ty, by: Bytes32Ty, post: Bytes32Ty });
var PostsDatumTy = variantTy({ Post: PostTy, Question: QuestionTy });
var zero4 = u256(0n);
var says2 = (o, kind, test) => and(guardedIn2(o, tx.self), o.get("datumBytes").decode(PostsDatumTy).has((d) => d.cases({ [kind]: test }, no)));
var named = (list, who, test) => list.any((o) => and(o.get("objectId").eq(who), test(o)));
var isRecord = (x, fields) => {
  if (x.ty.tag !== "record" || x.ty.fields.length !== Object.keys(fields).length) throw new TypeError("posts: fields");
  return and(...Object.entries(fields).map(([k, v]) => x.get(k).eq(v)));
};
var vaultIn = (r, test) => r.get("datumBytes").decode(CheckedDatumTy).has((d) => d.cases({ Vault: test }, no));
var twice = (amount, test) => amount.add(amount).has(test);
var bonded = (o, t, amount) => and(not(o.get("hasCapability")), twice(amount, (n) => held(o, t.get("asset")).eq(n)));
var leaves = (i, who, t, amount) => amount.le(tx.outputs.fold(zero4, (o, n) => when(and(o.get("allocatedTo").is(i), paysTo(o, who)), n.add(held(o, t.get("asset"))).match(n, (sum2) => sum2), n)));
var halves = (i, who, p, amount) => and(leaves(i, who, p.get("terms"), amount), leaves(i, principalOf(p.get("vault")), p.get("terms"), amount));
var whole = (i, who, t, amount) => twice(amount, (n) => leaves(i, who, t, n));
var posted = (o, p) => {
  const c = p.get("claim"), t = p.get("terms");
  return rules(
    [and(
      bonded(o, t, t.get("bond")),
      near2(p.get("atMs")),
      p.get("madeMs").eq(p.get("atMs")),
      not(p.get("shown")),
      c.get("throughMs").le(p.get("atMs")),
      // As of not long ago: what is asked about a request is asked of that time
      c.get("throughMs").add(t.get("includeMs")).has((until) => p.get("atMs").le(until)),
      or(u64(0n).lt(c.get("count")), and(c.get("from").eq(c.get("to")), c.get("fromMs").eq(c.get("toMs"))))
    ), 1601],
    [named(tx.refs, p.get("vault"), (r) => vaultIn(r, (v) => {
      const a = v.get("away");
      return and(
        v.get("terms").eq(t),
        a.eq(p.get("away")),
        a.get("rules").eq(c.get("rules")),
        found("Signed", (x) => isRecord(x, { committee: a.get("trust"), domain: a.get("domain"), log: a.get("log"), root: c.get("to"), throughMs: c.get("throughMs") })),
        // From the last state that stood, or from a post that is there to be looked at
        or(
          v.get("tip").has((s) => and(s.get("post").eq(p.get("base")), s.get("root").eq(c.get("from")), s.get("clockMs").eq(c.get("fromMs")))),
          named(tx.refs, p.get("base"), (q) => says2(q, "Post", (b) => and(b.get("vault").eq(p.get("vault")), b.get("claim").get("to").eq(c.get("from")), b.get("claim").get("toMs").eq(c.get("fromMs")))))
        )
      );
    })), 1602]
  );
};
var asked = (o, q) => and(near2(q.get("atMs")), named(tx.refs, q.get("post"), (r) => says2(r, "Post", (p) => {
  const t = p.get("terms");
  return and(
    bonded(o, t, t.get("fee")),
    not(passed(p.get("atMs"), t.get("askMs"))),
    t.get("gate").match(yes, signedBy),
    t.get("finalMs").add(t.get("finalMs")).has((ms) => p.get("atMs").add(ms).has((over2) => over2.le(q.get("backMs")))),
    q.get("asks").cases({
      Data: () => not(p.get("shown")),
      Step: (i) => i.lt(p.get("claim").get("count")),
      // Due by when the post was made here, not by the time a committee wrote on its state
      Omitted: (input) => tx.refs.any((x) => isRequest(x, (m) => and(m.get("vault").eq(p.get("vault")), m.get("input").eq(input), m.get("atMs").add(t.get("includeMs")).has((due) => due.le(p.get("madeMs"))))))
    })
  );
})));
var over = (q, p) => passed(q.get("atMs"), p.get("terms").get("answerMs"));
var isData = (q) => q.get("asks").cases({ Data: () => yes }, no);
var settledQuestion = (i, q) => {
  const paid = (p) => and(not(over(q, p)), halves(i, p.get("by"), p, p.get("terms").get("fee")));
  const answered = (p) => {
    const c = p.get("claim");
    return q.get("asks").cases({
      Data: () => p.get("shown"),
      Step: (n) => found("Step", (x) => isRecord(x, { claim: c, index: n })),
      Omitted: (input) => found("Refused", (x) => isRecord(x, { atMs: c.get("throughMs"), input, root: c.get("to"), rules: c.get("rules") }))
    });
  };
  return rules([or(
    // Answered in time: the post is only read, unless it is all its steps that are shown
    named(tx.refs, q.get("post"), (r) => says2(r, "Post", (p) => and(paid(p), answered(p)))),
    named(tx.inputs, q.get("post"), (r) => says2(r, "Post", (p) => when(
      over(q, p),
      // Not answered: the post goes, and does not go on as another
      and(whole(i, q.get("by"), p.get("terms"), p.get("terms").get("fee")), tx.outputs.every((o) => o.get("datumBytes").decode(PostsDatumTy).match(yes, (d) => d.cases({ Post: () => no }, yes)))),
      and(isData(q), paid(p), found("Data", (c) => c.eq(p.get("claim"))))
    ))),
    and(signedBy(q.get("by")), q.get("backMs").le(tx.now))
  ), 1605]);
};
var goesOn3 = (o, i) => and(guardedIn2(o, tx.self), o.get("identity").cases({ Successor: (j) => j.eq(i) }, no));
var settledPost = (i, own, p) => {
  const t = p.get("terms");
  const asks = (test) => tx.inputs.any((x) => says2(x, "Question", (q) => and(q.get("post").eq(own), test(q))));
  const stood = tx.outputs.any((o) => and(o.get("identity").cases({ Successor: (j) => tx.inputs.at(j).has((v) => v.get("objectId").eq(p.get("vault"))) }, no), vaultIn(o, (w) => w.get("tip").has((s) => s.get("post").eq(own)))));
  const idle = tx.outputs.every((o) => o.get("datumBytes").decode(CheckedDatumTy).match(yes, (d) => d.cases({ Vault: (w) => w.get("tip").match(yes, (s) => s.get("post").ne(own)) }, yes)));
  const ends = tx.outputs.every((o) => o.get("identity").cases({ Successor: (j) => j.ne(i) }, yes)), stands = and(stood, whole(i, p.get("by"), t, t.get("bond")));
  const shows = tx.outputs.any((o) => and(goesOn3(o, i), bonded(o, t, t.get("bond")), o.get("datumBytes").decode(PostsDatumTy).has((d) => d.cases({ Post: (n) => and(
    near2(n.get("atMs")),
    isRecord(n, { ...Object.fromEntries(["away", "base", "by", "claim", "madeMs", "terms", "vault"].map((k) => [k, p.get(k)])), atMs: n.get("atMs"), shown: yes })
  ) }, no))));
  return rules([when(
    passed(p.get("atMs"), t.get("finalMs")),
    // Its time is up. Whoever made it may take it back only once everyone had time to let it stand
    and(ends, or(stands, and(signedBy(p.get("by")), t.get("finalMs").add(t.get("answerMs")).has((ms) => passed(p.get("atMs"), ms))))),
    and(idle, or(
      and(ends, asks((q) => and(over(q, p), halves(i, q.get("by"), p, t.get("bond"))))),
      and(not(p.get("shown")), asks((q) => and(isData(q), not(over(q, p)))), shows)
    ))
  ), 1606]);
};
var { program: posts, ref: POSTS_REF } = predicate(PostsDatumTy, UnitTy, (d) => tx.target.cases({
  Input: (i) => tx.inputs.at(i).match(reject(1600), (o) => d.cases({ Post: (p) => settledPost(i, o.get("objectId"), p), Question: (q) => settledQuestion(i, q) })),
  // What a post goes on as is for the one it was to judge
  OutputInit: (i) => tx.outputs.at(i).match(reject(1600), (o) => d.cases({
    Post: (p) => when(isFresh(o), posted(o, p), rules([o.get("identity").cases({ Successor: (j) => tx.inputs.at(j).has((b) => says2(b, "Post", () => yes)) }, no), 1600])),
    Question: (q) => rules([isFresh(o), 1600], [asked(o, q), 1603])
  }))
}, reject(1600)));
var wireAway = (a) => ({ domain: a.domainIdHash, era: a.era, log: a.logId, rules: a.rules, trust: a.trust });
var wireTerms = (t) => ({ ...t, bond: u256ToBytes(t.bond), fee: u256ToBytes(t.fee), gate: optional(t.gate) });
function readAway(x) {
  const f = asRecord(x);
  return { logId: id32(f, "log"), domainIdHash: id32(f, "domain"), era: int(f, "era"), trust: id32(f, "trust"), rules: id32(f, "rules") };
}
function readCheckedTerms(x) {
  const f = asRecord(x);
  return {
    asset: id32(f, "asset"),
    askMs: int(f, "askMs"),
    answerMs: int(f, "answerMs"),
    finalMs: int(f, "finalMs"),
    closeMs: int(f, "closeMs"),
    includeMs: int(f, "includeMs"),
    bond: amountOf(f, "bond"),
    fee: amountOf(f, "fee"),
    gate: optionOf(f.gate, (g) => expectTag(g, "bytes").value)
  };
}
var postDatum = (p) => wire(["Post", { ...p, away: wireAway(p.away), terms: wireTerms(p.terms) }]);
function readPost(o) {
  const d = readJudged(o, POSTS_REF), f = d?.fields;
  if (!f || d.name !== "Post") return null;
  const c = asRecord(f.claim);
  return {
    vault: id32(f, "vault"),
    base: id32(f, "base"),
    by: id32(f, "by"),
    away: readAway(f.away),
    terms: readCheckedTerms(f.terms),
    madeMs: int(f, "madeMs"),
    atMs: int(f, "atMs"),
    shown: expectTag(f.shown, "bool").value,
    claim: { rules: id32(c, "rules"), from: id32(c, "from"), fromMs: int(c, "fromMs"), to: id32(c, "to"), toMs: int(c, "toMs"), throughMs: int(c, "throughMs"), count: int(c, "count"), steps: id32(c, "steps") }
  };
}
function readQuestion(o) {
  const d = readJudged(o, POSTS_REF), f = d?.fields;
  if (!f || d.name !== "Question") return null;
  const [kind, of] = expectTag(f.asks, "array").items, name = expectTag(kind, "text").value;
  return {
    post: id32(f, "post"),
    by: id32(f, "by"),
    atMs: int(f, "atMs"),
    backMs: int(f, "backMs"),
    asks: name === "Data" ? { data: true } : name === "Step" ? { step: expectTag(of, "uint").value } : { omitted: expectTag(of, "bytes").value }
  };
}
var theirs = (x) => {
  if (!x) throw new TypeError("posts: another object");
  return x;
};
var guarded3 = judgedBy(POSTS_REF);
var leave = (of, to, resourceId2, amount) => amount === 0n ? [] : [{ ...credit(to, { resourceId: resourceId2, amount }), allocatedTo: of }];
var drawn = (from2, resourceId2, amount) => amount === 0n ? [] : [{ principalId: from2, resourceId: resourceId2, amount }];
var holding = (resourceId2, amount) => amount === 0n ? [] : [{ resourceId: resourceId2, amount }];
var inVault = (p) => objectPrincipal(p.vault);
var postBond = (object, p) => leave(object, p.by, p.terms.asset, 2n * p.terms.bond);
function post(vault2, claim2, signed, by, nowMs, after) {
  const { terms, away } = vault2, base = after?.objectId ?? vault2.tip?.post;
  if (!base) throw new TypeError("posts: the vault has no state to start from");
  const p = { vault: vault2.object.objectId, claim: claim2, base, by, away, terms, madeMs: nowMs, atMs: nowMs, shown: false };
  return {
    signers: [by],
    refs: [vault2.object, ...after ? [after] : []],
    withdrawals: drawn(by, terms.asset, 2n * terms.bond),
    findings: [{ finding: { kind: "signed", log: away.logId, domain: away.domainIdHash, committee: away.trust, root: claim2.to, throughMs: claim2.throughMs }, evidence: { kind: "signed", certified: signed } }],
    outputs: [{ ownership: guarded3, resources: holding(terms.asset, 2n * terms.bond), datum: postDatum(p), redeemer: UNIT }]
  };
}
function ask(object, asks, by, nowMs, requested) {
  const p = theirs(readPost(object)), { terms } = p, backMs = p.atMs + 2n * terms.finalMs;
  const what = "data" in asks ? ["Data", { _unit: true }] : "step" in asks ? ["Step", asks.step] : ["Omitted", asks.omitted];
  return {
    signers: [by, ...terms.gate && !equalBytes(terms.gate, by) ? [terms.gate] : []],
    refs: [object, ...requested ? [requested] : []],
    withdrawals: drawn(by, terms.asset, 2n * terms.fee),
    outputs: [{ ownership: guarded3, resources: holding(terms.asset, 2n * terms.fee), datum: wire(["Question", { asks: what, atMs: nowMs, backMs, by, post: object.objectId }]), redeemer: UNIT }]
  };
}
function answer(question, object, shown2, by, nowMs) {
  const q = theirs(readQuestion(question)), p = theirs(readPost(object)), showing = "data" in q.asks && !p.shown;
  const paid = [...leave(question, p.by, p.terms.asset, p.terms.fee), ...leave(question, inVault(p), p.terms.asset, p.terms.fee)], findings = shown2 ? [shown2] : [];
  return showing ? {
    signers: [by],
    inputs: [{ object, redeemer: UNIT }, { object: question, redeemer: UNIT }],
    findings,
    outputs: [{ ownership: guarded3, resources: object.resources, datum: postDatum({ ...p, atMs: nowMs, shown: true }), successorOf: object, redeemer: UNIT }, ...paid]
  } : { signers: [by], refs: [object], inputs: [{ object: question, redeemer: UNIT }], findings, outputs: paid };
}
function strike(object, question, by) {
  const q = theirs(readQuestion(question)), p = theirs(readPost(object)), { asset: asset2, bond, fee } = p.terms;
  return {
    signers: [by],
    inputs: [{ object, redeemer: UNIT }, { object: question, redeemer: UNIT }],
    outputs: [...leave(object, q.by, asset2, bond), ...leave(object, inVault(p), asset2, bond), ...leave(question, q.by, asset2, 2n * fee)]
  };
}
function takeBack(object) {
  const p = readPost(object), by = p ? p.by : theirs(readQuestion(object)).by;
  return { signers: [by], inputs: [{ object, redeemer: UNIT }], outputs: object.resources.length ? [{ ownership: { kind: "ownedByPrincipal", principalId: by }, toAccount: true, resources: [...object.resources] }] : [] };
}

// packages/kit/src/checked.ts
var LEAST_MS = 3600000n;
var zero5 = u256(0n);
var none642 = u64(0n);
var one2 = u64(1n);
var says3 = (o, kind, test) => and(guardedIn2(o, tx.self), o.get("datumBytes").decode(CheckedDatumTy).has((d) => d.cases({ [kind]: test }, no)));
var isPost = (o, test) => and(guardedIn2(o, id(POSTS_REF[1])), o.get("datumBytes").decode(PostsDatumTy).has((d) => d.cases({ Post: test }, no)));
var isTicket2 = (o, test) => and(guardedIn2(o, id(NOTES_REF[1])), o.get("datumBytes").decode(NotesDatumTy).has((d) => d.cases({ Ticket: test }, no)));
var paidTo2 = (to, resource) => total(tx.outputs, (o) => when(paysTo(o, to), held(o, resource), zero5));
var change2 = (direction, resource) => total(tx.deltas, (d) => when(
  and(d.get("entry").get("resourceId").eq(resource), d.get("direction").cases({ [direction]: () => yes }, no)),
  d.get("entry").get("amount"),
  zero5
));
var inTip = (v, test) => and(tx.imports.length().eq(one2), tx.imports.at(none642).has((x) => and(
  x.get("target").eq(tx.target),
  x.get("sourceLogId").eq(v.get("away").get("log")),
  x.get("sourceDomainIdHash").eq(v.get("away").get("domain")),
  v.get("tip").has((s) => and(s.get("root").eq(x.get("stateRoot")), s.get("throughMs").eq(x.get("throughMs")))),
  test(x.get("row"))
)));
var message2 = (o, m, truth) => rules([and(
  bare2(o),
  isFresh(o),
  zero5.lt(m.get("amount")),
  tx.outputs.fold(none642, (x, n) => when(guardedIn2(x, tx.self), n.add(one2).match(n, (y) => y), n)).eq(one2)
), 1503], [truth, 1505]);
var deposited2 = (m) => and(settlesNothing, tx.refs.any((r) => and(r.get("objectId").eq(m.get("vault")), says3(r, "Vault", (v) => and(
  v.get("closing").isNone(),
  not(v.get("tip").isNone()),
  tx.accounts.any((a) => and(
    a.get("object").is(m.get("vault")),
    a.get("resourceId").eq(v.get("terms").get("asset")),
    a.get("takenOut").eq(zero5),
    a.get("paidIn").eq(m.get("amount")),
    a.get("balance").add(m.get("amount")).has((n) => n.le(v.get("limit")))
  ))
)))));
var burned2 = (m) => and(change2("Mint", m.get("claim")).eq(zero5), change2("Burn", m.get("claim")).eq(m.get("amount")));
var sum = (a, b, limit) => a.add(b).has((n) => n.le(limit));
var opened2 = (o, v) => {
  const t = v.get("terms"), least = u64(LEAST_MS);
  return rules([and(bare2(o), or(
    o.get("identity").cases({ Successor: (i) => tx.inputs.at(i).has((b) => says3(b, "Vault", () => yes)) }, no),
    and(
      isFresh(o),
      zero5.lt(v.get("limit")),
      v.get("closing").isNone(),
      v.get("tip").isNone(),
      least.le(t.get("askMs")),
      least.le(t.get("answerMs")),
      t.get("answerMs").add(t.get("answerMs")).has((n) => sum(n, t.get("askMs"), t.get("finalMs"))),
      sum(t.get("finalMs"), t.get("finalMs"), t.get("closeMs"))
    )
  )), 1503]);
};
var changes = (v, w, changed2) => and(...v.ty.fields.map(([k]) => changed2[k]?.(w.get(k)) ?? w.get(k).eq(v.get(k))));
var closed = (v) => v.get("closing").has((c) => passed(c, v.get("terms").get("closeMs")));
var moves2 = (own, v, w) => {
  const is = (changed2) => changes(v, w, changed2);
  const stands = tx.inputs.any((p) => isPost(p, (q) => {
    const c = q.get("claim");
    return and(
      q.get("vault").eq(own),
      q.get("terms").eq(v.get("terms")),
      passed(q.get("atMs"), v.get("terms").get("finalMs")),
      q.get("away").eq(v.get("away")),
      v.get("tip").has((s) => s.get("post").eq(q.get("base"))),
      is({
        tip: (x) => x.is(recordOf(TipTy, { clockMs: c.get("toMs"), post: p.get("objectId"), root: c.get("to"), throughMs: c.get("throughMs") })),
        // A state from after closing began shows that the ledger is alive
        closing: (x) => v.get("closing").match(x.isNone(), (since) => when(since.le(c.get("throughMs")), x.isNone(), x.is(since)))
      })
    );
  }));
  const begins = and(v.get("tip").isNone(), signedBy(v.get("founder")), is({ tip: (x) => x.has((s) => and(s.get("post").eq(id(new Uint8Array(32))), near2(s.get("throughMs")), near2(s.get("clockMs")))) }));
  const closes = and(
    v.get("closing").isNone(),
    v.get("tip").has((s) => passed(s.get("throughMs"), v.get("terms").get("closeMs"))),
    is({ closing: (x) => x.has(near2) }),
    or(
      and(tx.imports.length().eq(none642), tx.refs.any((r) => says3(r, "Deposit", (m) => and(m.get("vault").eq(own), signedBy(m.get("from")))))),
      inTip(v, (row) => row.cases({ Account: (a) => and(a.get("resourceId").eq(v.get("claim")), signedBy(a.get("owner"))) }, no))
    )
  );
  return and(not(closed(v)), or(begins, stands, closes));
};
var follows2 = (h, v, w) => and(not(closed(v)), changes(v, w, { away: (x) => changes(v.get("away"), x, { era: (n) => h.get("era").add(one2).is(n), trust: (n) => n.eq(h.get("to")) }) }));
var pays2 = (v, vault2, a) => {
  const inputs = tx.inputs.length(), amount = a.get("takenOut"), noInputs = inputs.eq(none642), asset2 = v.get("terms").get("asset");
  const gets = (who) => amount.le(paidTo2(who, asset2));
  const exit = (row) => row.cases({ Object: (o) => says3(o, "Exit", (m) => and(m.get("vault").eq(vault2), m.get("claim").eq(v.get("claim")), m.get("amount").eq(amount), m.get("to").cases({
    Account: (who) => and(noInputs, gets(who)),
    Ticket: (t) => and(inputs.eq(one2), tx.inputs.at(none642).has((i) => and(i.get("objectId").eq(t), isTicket2(i, (k) => and(k.get("vault").eq(vault2), gets(k.get("holder")))))))
  }))) }, no);
  const claimed = (row) => and(noInputs, row.cases({
    Account: (r) => and(r.get("resourceId").eq(v.get("claim")), r.get("balance").eq(amount), signedBy(r.get("owner"))),
    Object: (o) => o.get("ownership").cases({ OwnedByPrincipal: (who) => and(signedBy(who), held(o, v.get("claim")).eq(amount)) }, no)
  }, no));
  const returned = and(inputs.eq(one2), tx.inputs.at(none642).has((o) => says3(o, "Deposit", (m) => and(
    m.get("vault").eq(vault2),
    m.get("amount").eq(amount),
    gets(m.get("from")),
    inTip(v, (row) => row.cases({ Unused: (u) => and(u.get("actor").eq(v.get("claim")), u.get("importId").eq(objectImportId(tx.logId, tx.domain, o.get("objectId")))) }, no))
  ))));
  return rules(
    [and(
      a.get("resourceId").eq(asset2),
      tx.deltas.length().eq(none642),
      tx.accounts.every((x) => or(x.get("takenOut").eq(zero5), and(x.get("owner").eq(a.get("owner")), x.get("resourceId").eq(a.get("resourceId")))))
    ), 1501],
    [or(v.get("closing").isNone(), closed(v)), 1510],
    [or(inTip(v, exit), and(closed(v), or(inTip(v, claimed), returned))), 1508]
  );
};
var { program: checkedVault, ref: CHECKED_VAULT_REF } = predicate(CheckedDatumTy, UnitTy, (d) => tx.target.cases({
  Input: (i) => tx.inputs.at(i).match(reject(1501), (own) => d.cases({
    Vault: (v) => {
      const becomes3 = (test) => rules([tx.outputs.any((o) => and(
        o.get("identity").cases({ Successor: (j) => j.eq(i) }, no),
        o.get("ownership").eq(own.get("ownership")),
        o.get("datumBytes").decode(CheckedDatumTy).has((e) => e.cases({ Vault: test }, no))
      )), 1511]);
      return handover({ contract: own.get("objectId"), trust: v.get("away").get("trust"), era: v.get("away").get("era") }, becomes3((w) => moves2(own.get("objectId"), v, w)), (h) => becomes3((w) => follows2(h, v, w)));
    },
    Deposit: (m) => rules([tx.accounts.any((a) => and(a.get("object").is(m.get("vault")), zero5.lt(a.get("takenOut")))), 1501])
  }, reject(1501))),
  OutputInit: (i) => tx.outputs.at(i).match(reject(1501), (o) => d.cases({ Deposit: (m) => message2(o, m, deposited2(m)), Exit: (m) => message2(o, m, burned2(m)), Vault: (v) => opened2(o, v) })),
  Withdrawal: (i) => tx.accounts.at(i).match(reject(1501), (a) => a.get("object").match(reject(1501), (own) => d.cases({ Vault: (v) => pays2(v, own, a) }, reject(1501))))
}, reject(1501)));
var DAY = 86400000n;
var CHECKED_TIMES = { askMs: 3n * DAY, answerMs: DAY, finalMs: 5n * DAY, closeMs: 10n * DAY, includeMs: DAY };
var guarded4 = judgedBy(CHECKED_VAULT_REF);
var datumOf = (v) => wire(["Vault", { ...v, away: wireAway(v.away), closing: optional(v.closing), limit: u256ToBytes(v.limit), terms: wireTerms(v.terms), tip: optional(v.tip) }]);
function readCheckedVault(o) {
  const d = readJudged(o, CHECKED_VAULT_REF), f = d?.fields;
  if (!f || d.name !== "Vault") return null;
  return {
    terms: readCheckedTerms(f.terms),
    claim: id32(f, "claim"),
    limit: amountOf(f, "limit"),
    founder: id32(f, "founder"),
    away: readAway(f.away),
    closing: optionOf(f.closing, (x) => expectTag(x, "uint").value),
    tip: optionOf(f.tip, (x) => ({ root: id32(asRecord(x), "root"), throughMs: int(asRecord(x), "throughMs"), post: id32(asRecord(x), "post"), clockMs: int(asRecord(x), "clockMs") }))
  };
}
var vaultOf = (o) => {
  const v = readCheckedVault(o);
  if (!v) throw new TypeError("checked: not a checked vault");
  return v;
};
var postable = (object) => ({ object, ...vaultOf(object) });
var readExit = (o) => {
  const d = readJudged(o, CHECKED_VAULT_REF);
  if (d?.name !== "Exit") return null;
  const [kind, to] = expectTag(d.fields.to, "array").items, who = expectTag(to, "bytes").value;
  return { vault: id32(d.fields, "vault"), claim: id32(d.fields, "claim"), amount: amountOf(d.fields, "amount"), to: expectTag(kind, "text").value === "Ticket" ? { ticket: who } : who };
};
var readDeposit = (o) => {
  const d = readJudged(o, CHECKED_VAULT_REF);
  return d?.name !== "Deposit" ? null : { vault: id32(d.fields, "vault"), from: id32(d.fields, "from"), to: id32(d.fields, "to"), amount: amountOf(d.fields, "amount") };
};
var said2 = (name, m) => ({ ownership: guarded4, datum: wire([name, { ...m, amount: u256ToBytes(m.amount) }]), redeemer: UNIT });
var CHECKED = {
  ref: CHECKED_VAULT_REF,
  datumTy: CheckedDatumTy,
  deposit: (m) => said2("Deposit", m),
  readDeposit,
  exit: ({ to, ...m }) => said2("Exit", { ...m, to: "ticket" in to ? ["Ticket", to.ticket] : ["Account", to] })
};
function openCheckedVault(t, by, commandId = newCommandId()) {
  const v = {
    terms: { ...t.terms, asset: t.resourceId },
    claim: claimAsset(t.away).resourceId,
    limit: t.limit,
    founder: by,
    closing: null,
    tip: null,
    away: { logId: t.away.logId, domainIdHash: sha256(utf8(t.away.domainId)), trust: t.trust, era: 0n, rules: rulesHash(t.rules) }
  };
  return { signers: [by], commandId, outputs: [{ ownership: guarded4, datum: datumOf(v), redeemer: UNIT }] };
}
var becomes2 = (object, v, signers, more = {}, fuel) => ({
  signers,
  ...more,
  inputs: [{ object, redeemer: UNIT, ...fuel && { fuel } }, ...more.inputs ?? []],
  outputs: [{ ownership: object.ownership, datum: datumOf(v), successorOf: object, redeemer: UNIT }, ...more.outputs ?? []]
});
function begin(object, root, nowMs) {
  const v = vaultOf(object);
  return becomes2(object, { ...v, tip: { root, post: none, clockMs: nowMs, throughMs: nowMs } }, [v.founder]);
}
function stand(object, posted2, by) {
  const v = vaultOf(object), p = readPost(posted2);
  if (!p) throw new TypeError("checked: not a post");
  const { to: root, toMs: clockMs, throughMs } = p.claim;
  return becomes2(
    object,
    { ...v, tip: { root, clockMs, throughMs, post: posted2.objectId }, closing: v.closing !== null && v.closing <= throughMs ? null : v.closing },
    [by],
    { inputs: [{ object: posted2, redeemer: UNIT }], outputs: postBond(posted2, p) }
  );
}
function followCheckedHandover(object, statements, by) {
  const v = vaultOf(object), { to } = readHandover(statements);
  return becomes2(object, { ...v, away: { ...v.away, trust: to, era: v.away.era + 1n } }, [by], { statements }, HANDOVER_FUEL);
}
function closeChecked(object, shows, by, nowMs) {
  return becomes2(object, { ...vaultOf(object), closing: nowMs }, [by], "deposit" in shows ? { refs: [shows.deposit] } : { imports: [{ from: shows, to: object }] });
}
var payOut2 = (object, amount, signers, from2, more) => {
  const resourceId2 = vaultOf(object).terms.asset, withdraw = accountOf(object);
  return { signers, refs: [object], withdrawals: [{ principalId: withdraw, resourceId: resourceId2, amount, redeemer: UNIT }], imports: [{ from: from2, to: { withdraw, resourceId: resourceId2 } }], ...more };
};
function payCheckedExit(object, x, by, ticket) {
  const m = x.row.kind === "object" ? readExit(x.row.object) : null, resourceId2 = vaultOf(object).terms.asset;
  if (!m) throw new TypeError("checked: not an exit");
  if (m.to instanceof Uint8Array) return payOut2(object, m.amount, [by], x, { outputs: [credit(m.to, { resourceId: resourceId2, amount: m.amount })] });
  if (!ticket || !equalBytes(ticket.objectId, m.to.ticket)) throw new TypeError("checked: another ticket");
  const { input, output: output2, holder } = ticketTo(ticket);
  return payOut2(object, m.amount, [by], x, { inputs: [input], outputs: [output2, credit(holder, { resourceId: resourceId2, amount: m.amount })] });
}
function takeCheckedClaim(object, x, owner5) {
  const v = vaultOf(object), { row } = x;
  const amount = row.kind === "account" ? row.balance : row.kind === "object" ? row.object.resources.reduce((n, r) => n + (equalBytes(r.resourceId, v.claim) && !isUnits(r) ? r.amount : 0n), 0n) : 0n;
  return payOut2(object, amount, [owner5], x, { outputs: [credit(owner5, { resourceId: v.terms.asset, amount })] });
}
function returnCheckedDeposit(object, deposit2, proof, by) {
  const m = readDeposit(deposit2);
  if (!m) throw new TypeError("checked: not a deposit");
  return payOut2(object, m.amount, [by], proof, { inputs: [{ object: deposit2, redeemer: UNIT }], outputs: [credit(m.from, { resourceId: vaultOf(object).terms.asset, amount: m.amount })] });
}
var CheckedBridge = class extends Bridge {
  constructor(terms) {
    super(terms, CHECKED);
  }
  /**
   * Whether a vault is this bridge's, for a ledger with these rules that started from this genesis (its
   * tables root), both as whoever asks knows them. After the first post the vault goes by a later state;
   * give the root the vault began with then, from the ledger's history.
   */
  matchesFrom(object, rules2, root) {
    const v = readCheckedVault(object);
    return this.matches(object) && v !== null && equalBytes(v.away.rules, rulesHash(rules2)) && v.tip !== null && equalBytes(v.tip.root, root);
  }
  matches(object) {
    const v = readCheckedVault(object), { home, away } = this.terms;
    return v !== null && equalBytes(object.objectId, home.vault) && equalBytes(v.terms.asset, home.resourceId) && equalBytes(v.claim, this.claim.resourceId) && equalBytes(v.away.logId, away.logId) && equalBytes(v.away.domainIdHash, sha256(utf8(away.domainId)));
  }
};

// packages/kit/src/review.ts
var readers = {
  escrow: readEscrow,
  hold: readHold,
  vesting: readVesting,
  treasury: readTreasury,
  motion: readMotion,
  office: readOffice,
  person: readPerson,
  offer: readOffer,
  order: readOrder,
  /** A bridge's vault, what it knows of the other ledger away from there, and deposits and exits. */
  vault: readVault,
  peer: readPeer,
  message: readMessage
};
function recognize(object) {
  for (const [module, read] of Object.entries(readers)) {
    const terms = read(object);
    if (terms) return { module, terms };
  }
  return null;
}
var grantorOf = (c, p) => c !== null && !c.lineage.length && "grantor" in c.spec && equalBytes(c.spec.grantor, p);
function reviewIntent(body, who, find) {
  const amounts = /* @__PURE__ */ new Map(), units = /* @__PURE__ */ new Map(), ids = /* @__PURE__ */ new Map(), concerns = [];
  const count3 = (r, sign) => {
    const k = toHex(r.resourceId);
    ids.set(k, r.resourceId);
    if (!isUnits(r)) return void amounts.set(k, (amounts.get(k) ?? 0n) + BigInt(sign) * r.amount);
    const held2 = units.get(k) ?? /* @__PURE__ */ new Map();
    for (const u of r.units) {
      ids.set(toHex(u), u);
      held2.set(toHex(u), (held2.get(toHex(u)) ?? 0) + sign);
    }
    units.set(k, held2);
  };
  const self2 = who instanceof Uint8Array ? [who] : who, me = (p) => self2.some((x) => equalBytes(x, p));
  const mine = (o) => o.kind === "ownedByPrincipal" && me(o.principalId);
  const guarded5 = (o) => o.kind === "ownedByPredicate" || o.kind === "sharedByPredicate";
  const settles = [], locks = [], pays3 = [];
  const known2 = (ref) => {
    const o = find(ref);
    if (o && equalBytes(o.objectId, ref.objectId) && o.version === ref.version) return o;
    concerns.push({ kind: "unknown-input", objectId: toHex(ref.objectId) });
    return null;
  };
  const drawn2 = (o) => {
    const owner5 = accountOf(o);
    return body.withdrawals.filter((w) => equalBytes(w.principalId, owner5)).map(({ resourceId: resourceId2, amount }) => ({ resourceId: resourceId2, amount }));
  };
  const objects = [];
  for (const ref of body.consumedInputs) {
    const o = known2(ref);
    if (!o) continue;
    if (mine(o.ownership)) o.resources.forEach((r) => count3(r, -1));
    else if (guarded5(o.ownership)) {
      const draws = drawn2(o);
      objects.push(accountOf(o));
      settles.push({ resources: o.resources, rules: recognize(o), ...draws.length ? { draws } : {} });
    }
  }
  if (body.redeemersByTarget.some((r) => r.target.kind === "withdrawal" || r.target.kind === "grant")) for (const r of body.readOnlyRefs) {
    const o = r.kind === "object" ? known2(r.objectRef) : null;
    if (!o || !guarded5(o.ownership)) continue;
    const draws = drawn2(o), owner5 = accountOf(o);
    objects.push(owner5);
    if (draws.length || body.proposedOutputs.some((x) => grantorOf(x.capability, owner5))) settles.push({ resources: [], rules: recognize(o), ...draws.length ? { draws } : {} });
  }
  for (const w of body.withdrawals) if (me(w.principalId)) count3({ resourceId: w.resourceId, amount: w.amount }, -1);
  const powers = body.proposedOutputs.flatMap((o, output2) => {
    if (mine(o.ownership)) o.resources.forEach((r) => count3(r, 1));
    else if (o.ownership.kind === "ownedByPrincipal") {
      if (o.resources.length) pays3.push({ to: o.ownership.principalId, resources: o.resources });
    } else if (guarded5(o.ownership)) {
      const rules2 = recognize(o);
      if (!rules2) concerns.push({ kind: "unknown-guard", output: output2 });
      locks.push({ resources: o.resources, rules: rules2 });
    } else if (o.ownership.kind === "immutable" && o.resources.length) concerns.push({ kind: "frozen", output: output2 });
    const c = o.capability;
    if (!c) return [];
    const { limits } = c;
    if ([...self2, ...objects].some((p) => grantorOf(c, p)) && limits.total === null && limits.period === null) concerns.push({ kind: "unlimited-power", output: output2 });
    return [{ capability: c, holder: o.ownership }];
  });
  const net = (sign) => [
    ...[...amounts].filter(([, n]) => n * BigInt(sign) > 0n).map(([k, n]) => ({ resourceId: ids.get(k), amount: n * BigInt(sign) })),
    ...[...units].map(([k, held2]) => ({ resourceId: ids.get(k), units: sortIds([...held2].filter(([, n]) => n * sign > 0).map(([u]) => ids.get(u))) })).filter((r) => r.units.length)
  ];
  return {
    gives: net(-1),
    receives: net(1),
    pays: pays3,
    settles,
    locks,
    powers,
    revokes: body.revocations.map(toHex),
    statements: body.readOnlyRefs.flatMap((r) => r.kind === "statement" ? [toHex(r.digest)] : []),
    imports: body.readOnlyRefs.flatMap((r) => r.kind === "import" ? [toHex(r.importId)] : []),
    concerns
  };
}

// packages/kit/src/wallet.ts
var Wallet = class {
  constructor(ledger, signer, approve2, accounts = []) {
    this.ledger = ledger;
    this.signer = signer;
    this.approve = approve2;
    this.accounts = accounts;
  }
  ledger;
  signer;
  approve;
  accounts;
  get principalId() {
    return this.signer.principalId;
  }
  async review(body) {
    const held2 = new Map(await Promise.all([...body.consumedInputs, ...body.readOnlyRefs.flatMap((r) => r.kind === "object" ? [r.objectRef] : [])].map(async (r) => [toHex(r.objectId), await this.ledger.object(toHex(r.objectId))])));
    return reviewIntent(body, [this.principalId, ...this.accounts], (r) => held2.get(toHex(r.objectId)));
  }
  /** This person's signature on an intent, such as one that others drew up and sign too; null when they decline. */
  async sign(body) {
    const own = structuredClone(body);
    return await this.approve(await this.review(own), own) ? this.signer.sign(sigPayload(own.logId, own.domainId, txId(own))) : null;
  }
  /**
   * Review, sign and submit a plan; null when the person declines. A plan that others sign as well
   * needs their signatures: `cosigners` answers with each one's, or null.
   */
  async send(plan, options = {}) {
    const body = buildIntent(this.ledger.ref, plan), mine = await this.sign(body);
    if (!mine) return null;
    const signed = [{ ...this.signer, sign: () => mine }];
    for (const c of options.cosigners ?? []) {
      const signature = await c.sign(body);
      if (!signature) return null;
      signed.push({ principalId: c.principalId, publicKey: c.publicKey, sign: () => signature });
    }
    return await this.ledger.submit(signTransition(this.ledger.ref, plan, signed, options.others), { commandId: options.commandId ?? toHex(newCommandId()) });
  }
};

export {
  asset,
  formatAmount,
  parseAmount,
  NO_LIMITS,
  rootCapability,
  sortIds,
  defineAsset,
  issue,
  burn,
  transfer,
  actFor,
  newCommandId,
  credit,
  accountOf,
  pay,
  payAll,
  payOut,
  deposit,
  HOLD_ERRORS,
  HoldDatumTy,
  hold,
  HOLD_REF,
  readHold,
  placeHold,
  capture,
  releaseExpired,
  allow,
  empower,
  passOn,
  revoke,
  VESTING_ERRORS,
  VestingDatumTy,
  VestingRedeemerTy,
  vesting,
  VESTING_REF,
  vest,
  readVesting,
  vestedAt,
  claimVested,
  cancelVesting,
  MAX_MEMBERS,
  MembersTy,
  weigh,
  checkGroup,
  wireMembers,
  readGroup,
  TREASURY_ERRORS,
  TREASURY_APPROVAL,
  ApprovalTy,
  approvedBy,
  TreasuryDatumTy,
  treasury,
  TREASURY_REF,
  treasuryOf,
  readTreasury,
  approve,
  spendTreasury,
  asTreasury,
  MOTION_CONSENT,
  MOTION_ERRORS,
  MotionDatumTy,
  MotionRedeemerTy,
  ConsentTy,
  motion,
  MOTION_REF,
  moveThat,
  readMotion,
  consent,
  carryMotion,
  returnMotion,
  OFFICE_ERRORS,
  OfficeDatumTy,
  office,
  OFFICE_REF,
  officeOf,
  readOffice,
  MAX_DEVICES,
  PERSON_ERRORS,
  PersonDatumTy,
  PersonRedeemerTy,
  person,
  PERSON_REF,
  personOf,
  readPerson,
  asPerson,
  usePerson,
  addDevices,
  proposeChange,
  stopChange,
  changeNow,
  finishChange,
  OFFER_ERRORS,
  OfferRedeemerTy,
  OfferDatumTy,
  offer,
  OFFER_REF,
  OrderDatumTy,
  order,
  ORDER_REF,
  makeOffer,
  readOffer,
  takeOffer,
  makeOrder,
  readOrder,
  orderPrice,
  takeOrder,
  withdrawOffer,
  swap,
  HANDOVER,
  StateTy,
  HandoverTy,
  handover,
  signHandover,
  HANDOVER_FUEL,
  readHandover,
  BRIDGE_ERRORS,
  CLOSING_SLACK_MS,
  BridgeDatumTy,
  vault,
  VAULT_REF,
  readPeer,
  readVault,
  readMessage,
  claimAsset,
  openVault,
  payExit,
  startClosing,
  followHandover,
  showState,
  takeClaim,
  returnDeposit,
  Bridge,
  ClaimTy,
  FindingTy,
  found,
  NEAR_MS,
  near2 as near,
  passed,
  guardedIn2 as guardedIn,
  isFresh,
  bare2 as bare,
  NotesDatumTy,
  notes,
  NOTES_REF,
  isRequest,
  readNote,
  request,
  openTicket,
  ticketTo,
  sellTicket,
  TermsTy,
  AwayTy,
  TipTy,
  DepositTy2 as DepositTy,
  PayeeTy,
  ExitTy2 as ExitTy,
  CheckedVaultTy,
  CheckedDatumTy,
  PostTy,
  PostsDatumTy,
  posts,
  POSTS_REF,
  wireAway,
  wireTerms,
  readAway,
  readCheckedTerms,
  readPost,
  readQuestion,
  postBond,
  post,
  ask,
  answer,
  strike,
  takeBack,
  LEAST_MS,
  checkedVault,
  CHECKED_VAULT_REF,
  CHECKED_TIMES,
  readCheckedVault,
  postable,
  openCheckedVault,
  begin,
  stand,
  followCheckedHandover,
  closeChecked,
  payCheckedExit,
  takeCheckedClaim,
  returnCheckedDeposit,
  CheckedBridge,
  recognize,
  reviewIntent,
  Wallet
};
