import {
  AccountView,
  ActView,
  FINDING,
  HostFaultError,
  ImportView,
  KERNEL,
  MAX_DATUM_BYTES,
  MAX_DELEGATION_DEPTH,
  MAX_ENTRY_UNITS,
  MAX_PART_BYTES,
  MAX_SCOPE_BYTES,
  MAX_TX_ACCOUNTS,
  MAX_TX_ACTS,
  MAX_TX_DELTAS,
  MAX_TX_IMPORTS,
  MAX_TX_INPUTS,
  MAX_TX_OUTPUTS,
  MAX_TX_REFS,
  MAX_TX_SIGNERS,
  MAX_TX_STATEMENTS,
  MAX_TX_WITHDRAWALS,
  ObjectView,
  OutputView,
  ResourceDeltaView,
  StatementView,
  U64_MAX,
  addU256,
  array,
  asRecord,
  bool,
  bytes,
  compareBytes,
  decodeAccountRecord,
  decodeConsumedMarker,
  decodeDatum,
  decodeEvidence,
  decodeFinding,
  decodeGrantRecord,
  decodeIntentBody,
  decodeLedgerCbor,
  decodeLedgerImport,
  decodeLedgerRules,
  decodeProgram,
  decodeResourceDescriptor,
  decodeSignedStatement,
  decodeStepInput,
  decodeSupplyRecord,
  decodeTransaction,
  decodeTransitionIntent,
  decodeUnitMarker,
  decodeVal,
  decodeVersionedObject,
  encodeAccountRecord,
  encodeCapability,
  encodeGrantRecord,
  encodeIntentBody,
  encodeLedgerCbor,
  encodeLedgerRules,
  encodeProgram,
  encodeResourceDescriptor,
  encodeStepInput,
  encodeSupplyRecord,
  encodeTransaction,
  encodeTransitionContext,
  encodeVersionedObject,
  equalBytes,
  expectTag,
  fixedBytes,
  freshObjectId,
  fromHex,
  importIdOf,
  isStep,
  isUnits,
  objectPrincipal,
  planId,
  principalId,
  programRef,
  quantity,
  record,
  requestKey,
  resourceId,
  rulesHash,
  runProgram,
  sha256,
  sigPayload,
  statementDigest,
  stepEffectId,
  stepInputHash,
  stepPath,
  stepsRoot,
  subU256,
  text,
  toCbor,
  toHex,
  transactionHash,
  txId,
  u256ToBytes,
  uint,
  utf8,
  verifySettlementQC
} from "./chunk-NFRWPEOV.mjs";

// packages/ledger-program/src/crl-call.ts
function encodeCrlRequest(program, ctx, redeemerBytes, fuelLimit = U64_MAX) {
  const fuel = uint(fuelLimit);
  const ast = decodeLedgerCbor(encodeProgram(program));
  const context = decodeLedgerCbor(encodeTransitionContext(ctx));
  return encodeLedgerCbor(record({ program: ast, context, redeemer: bytes(redeemerBytes), fuelLimit: fuel }));
}
var CRL_ARENA_EXHAUSTED = "resource:arena_exhausted";
function unsupported() {
  throw new HostFaultError("unexpected CRL interpreter response");
}
function decodeCrlResponse(out, fuelLimit) {
  const r = asRecord(decodeLedgerCbor(out, 256));
  const fuelUsed = expectTag(r.fuelUsed, "uint").value;
  if (Object.keys(r).length !== 4 || fuelUsed > fuelLimit) unsupported();
  if (expectTag(r.ok, "bool").value) {
    expectTag(r.code, "null");
    const value = asRecord(r.result);
    if (Object.keys(value).length !== 1 || expectTag(value.tag, "text").value !== "accept") unsupported();
    return { ok: true, value: { tag: "accept" }, fuelUsed };
  }
  expectTag(r.result, "null");
  return { ok: false, code: expectTag(r.code, "text").value, fuelUsed };
}
function toRunResult(r, limit) {
  const steps = r.fuelUsed;
  if (r.ok) return { result: { tag: "done", outcome: r.value }, steps };
  if ((r.code === "fuel:exhausted" || r.code === CRL_ARENA_EXHAUSTED) && steps === limit)
    return { result: { tag: "fuelExhausted" }, steps };
  const match = /^predicate:rejected\((\d+)\)$/.exec(r.code);
  if (match && Number(match[1]) <= 4294967295)
    return { result: { tag: "done", outcome: { tag: "reject", code: Number(match[1]) } }, steps };
  throw new HostFaultError("unexpected interpreter result for checked invocation " + r.code);
}
function crlViaInvokeJson(invokeJson, wasmRef) {
  return {
    evalRequest(request, fuelLimit) {
      let out;
      try {
        out = invokeJson(wasmRef, "eval_crl_json", toHex(request));
      } catch (error) {
        const message = String(error?.message ?? error);
        if (/unreachable/i.test(message)) return { ok: false, code: CRL_ARENA_EXHAUSTED, fuelUsed: fuelLimit };
        throw error;
      }
      if (typeof out !== "string" || !/^(?:[0-9a-f]{2})*$/.test(out)) unsupported();
      return decodeCrlResponse(fromHex(out), fuelLimit);
    },
    runProgram(program, ctx, redeemer, limit) {
      return toRunResult(this.evalRequest(encodeCrlRequest(program, ctx, redeemer, limit), limit), limit);
    }
  };
}

// packages/ledger-program/src/rules.ts
var Rejection = class extends Error {
  constructor(code) {
    super(code);
    this.code = code;
    this.name = "Rejection";
  }
  code;
};
function requireRule(condition, code) {
  if (!condition) throw new Rejection(code);
}
function guardCodec(fn, code = "codec:invalid_cbor") {
  try {
    return fn();
  } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError) throw new Rejection(code);
    throw error;
  }
}
var sum = (a, b) => guardCodec(() => addU256(a, b), "conservation:u256_overflow");
var encode = (x) => encodeLedgerCbor(toCbor(x));
var contains = (list, id) => list.some((v) => equalBytes(v, id));
var strictlySorted = (ids) => ids.every((x, i) => i === 0 || compareBytes(ids[i - 1], x) < 0);
var sameRef = (a, b) => a.version === b.version && equalBytes(a.objectId, b.objectId);
var consumedKey = (r) => encode([r.objectId, r.version]);
var refKey = (r) => toHex(consumedKey(r));

// packages/ledger-program/src/accounts.ts
var accountKey = (principal, resource) => toHex(principal) + toHex(resource);
var isPayment = (o) => o.identity.kind === "account";
var isGuarded = (o) => o.ownership.kind === "ownedByPredicate" || o.ownership.kind === "sharedByPredicate";
function objectsByPrincipal(loaded) {
  let objects;
  return (principal) => (objects ??= new Map(loaded.filter(isGuarded).map((o) => [toHex(objectPrincipal(o.objectId)), o]))).get(toHex(principal)) ?? null;
}
function touchedAccounts(state, b, objectOf) {
  const rows = /* @__PURE__ */ new Map();
  const touch = (owner, resourceId2, takenOut, paidIn) => {
    const key = accountKey(owner, resourceId2), row = rows.get(key);
    if (row) row.paidIn += paidIn;
    else rows.set(key, { owner, resourceId: resourceId2, object: objectOf(owner), balance: state.accounts.get(key)?.balance ?? 0n, takenOut, paidIn });
  };
  for (const w of b.withdrawals) touch(w.principalId, w.resourceId, w.amount, 0n);
  for (const o of b.proposedOutputs) if (isPayment(o) && o.ownership.kind === "ownedByPrincipal") {
    for (const r of o.resources) if (!isUnits(r)) touch(o.ownership.principalId, r.resourceId, 0n, r.amount);
  }
  return [...rows.values()];
}
var NOTHING = encodeLedgerCbor({ tag: "null" });
function checkAccountShapes(b) {
  const ok = "account:malformed";
  requireRule(b.withdrawals.every((w, i, all) => {
    const p = all[i - 1];
    return w.amount > 0n && (!p || (compareBytes(p.principalId, w.principalId) || compareBytes(p.resourceId, w.resourceId)) < 0);
  }), ok);
  requireRule(b.proposedOutputs.every((o) => !isPayment(o) || o.ownership.kind === "ownedByPrincipal" && !o.capability && compareBytes(o.datum, NOTHING) === 0 && o.resources.length > 0 && !o.resources.some(isUnits)), ok);
}
function settleAccounts(accounts) {
  requireRule(accounts.every((a) => a.balance >= a.takenOut), "account:insufficient");
  return new Map(accounts.map((a) => [accountKey(a.owner, a.resourceId), { balance: sum(a.balance - a.takenOut, a.paidIn) }]));
}

// packages/ledger-program/src/capabilities.ts
var Grants = class {
  constructor(table, effectiveTimeMs) {
    this.table = table;
    this.effectiveTimeMs = effectiveTimeMs;
  }
  table;
  effectiveTimeMs;
  /** Records changed or created, by capability object id (hex). */
  changed = /* @__PURE__ */ new Map();
  charges = /* @__PURE__ */ new Map();
  record(id) {
    const g = this.changed.get(toHex(id)) ?? this.table.get(toHex(id));
    requireRule(g, "capability:not_found");
    return g;
  }
  /** `may` holds for the signers, and for the guarded objects whose predicates will be asked (`revokingObject`). */
  revoke(id, may) {
    const g = this.record(id);
    requireRule(!g.revoked, "capability:revoked");
    requireRule([id, ...g.lineage].some((x) => may(this.record(x).revoker)), "capability:revoker_unsigned");
    this.changed.set(toHex(id), { ...g, revoked: true });
  }
  requireLive(o) {
    requireRule([o.objectId, ...o.capability.lineage].every((id) => !this.record(id).revoked), "capability:revoked");
  }
  charge(o, amount) {
    requireRule(amount > 0n, "capability:zero_amount");
    for (const id of [o.objectId, ...o.capability.lineage]) this.charges.set(toHex(id), sum(this.charges.get(toHex(id)) ?? 0n, amount));
  }
  /** Check every charge against its record's limits and count it, in the order first charged. */
  settle() {
    for (const [id, amount] of this.charges) {
      const g = this.changed.get(id) ?? this.table.get(id), { total, perTx, period } = g.limits;
      const used = total === null ? 0n : sum(g.used, amount), now = period ? this.effectiveTimeMs / period.lengthMs : 0n;
      requireRule(now >= g.period, "capability:period_closed");
      const usedInPeriod = period ? sum(now === g.period ? g.usedInPeriod : 0n, amount) : 0n;
      requireRule(
        (perTx === null || amount <= perTx) && (total === null || used <= total) && (!period || usedInPeriod <= period.amount),
        "capability:quantitative_exceeded"
      );
      this.changed.set(id, { ...g, used, period: now, usedInPeriod });
    }
  }
  issue(id, c, revoker) {
    this.changed.set(toHex(id), { limits: c.limits, lineage: c.lineage, revoker, revoked: false, used: 0n, period: 0n, usedInPeriod: 0n });
  }
};
function revokingObject(table, id, signers, objectOf) {
  const revokers = [id, ...table.get(toHex(id))?.lineage ?? []].flatMap((x) => table.get(toHex(x))?.revoker ?? []);
  if (revokers.some((r) => contains(signers, r))) return null;
  for (const r of revokers) {
    const o = objectOf(r);
    if (o) return o;
  }
  return null;
}
function grantingObject(o, objectOf) {
  const c = o.capability;
  return c && o.identity.kind === "fresh" && !c.lineage.length && "grantor" in c.spec ? objectOf(c.spec.grantor) : null;
}
var MAX_NAMED = 16;
function checkCapabilityShape(c) {
  const ok = "capability:malformed", s = c.spec;
  requireRule(c.lineage.length <= MAX_DELEGATION_DEPTH && c.delegationDepth <= MAX_DELEGATION_DEPTH, ok);
  const { total, perTx, period } = c.limits;
  requireRule(total !== 0n && perTx !== 0n && (!period || period.lengthMs > 0n && period.amount > 0n), ok);
  if (s.kind === "ActCap") {
    const n = utf8(s.scope).length;
    requireRule(n > 0 && n <= MAX_SCOPE_BYTES, ok);
  } else requireRule(s.resourceIds.length > 0 && s.resourceIds.length <= MAX_NAMED && strictlySorted(s.resourceIds), ok);
  if (s.kind === "SpendCap" && s.allowedRecipients)
    requireRule(s.allowedRecipients.length <= MAX_NAMED && strictlySorted(s.allowedRecipients), ok);
}
function authorize(b, inputs, refs, outputs, definitions, accounts, objectOf, grants, effectiveTimeMs) {
  for (const id of b.revocations) grants.revoke(id, (who) => contains(b.requiredSigners, who) || objectOf(who) !== null);
  const acts = [];
  const signs = (id) => contains(b.requiredSigners, id);
  const find = (ref2) => {
    const o = [...inputs, ...refs].find((x) => sameRef(x, ref2));
    requireRule(o?.capability, "capability:not_found");
    return o;
  };
  const exercise = (o, amount) => {
    requireUsable(o, b, inputs, grants, effectiveTimeMs);
    grants.charge(o, amount);
  };
  const needed = /* @__PURE__ */ new Map();
  inputs.forEach((o, i) => {
    if (o.ownership.kind !== "ownedByPrincipal" || signs(o.ownership.principalId)) return;
    requireRule(o.resources.length > 0 && !o.capability, "auth:missing_owner_signature");
    for (const r of o.resources) needed.set(i + "/" + toHex(r.resourceId), quantity(r));
  });
  b.withdrawals.forEach((w, i) => {
    if (!accounts[i].object && !signs(w.principalId)) needed.set("account/" + i, w.amount);
  });
  for (const { capRef, use } of b.capabilityUses) {
    const cap = find(capRef), s = cap.capability.spec;
    if (use.kind !== "act") {
      const key = use.kind === "spend" ? use.inputIndex + "/" + toHex(use.resourceId) : "account/" + use.withdrawalIndex, amount = needed.get(key);
      requireRule(amount !== void 0, "capability:unneeded_use");
      const taken = use.kind === "withdraw" ? b.withdrawals[use.withdrawalIndex] : null;
      const owner = taken ? { kind: "ownedByPrincipal", principalId: taken.principalId } : inputs[use.inputIndex].ownership;
      const resource = taken ? taken.resourceId : use.resourceId;
      requireRule(s.kind === "SpendCap" && owner.kind === "ownedByPrincipal" && equalBytes(s.grantor, owner.principalId) && contains(s.resourceIds, resource), "capability:scope_violation");
      const to = s.allowedRecipients;
      requireRule(
        !to || !b.resourceDeltas.some((d) => equalBytes(d.entry.resourceId, resource)) && b.proposedOutputs.every((out) => !out.resources.some((r) => equalBytes(r.resourceId, resource)) || out.ownership.kind === "ownedByPrincipal" && (contains(to, out.ownership.principalId) || equalBytes(s.grantor, out.ownership.principalId))),
        "capability:scope_violation"
      );
      exercise(cap, amount);
      needed.delete(key);
    } else {
      const { target } = use;
      const id = target.kind === "input" ? inputs[target.index]?.objectId : target.kind === "output" ? outputs[target.index]?.objectId : target.kind === "withdrawal" ? target.index < b.withdrawals.length ? accounts[target.index].object?.objectId : void 0 : target.kind === "resourceDelta" ? null : void 0;
      requireRule(
        id !== void 0 && (target.kind !== "resourceDelta" || target.index < b.resourceDeltas.length) && acts.length < MAX_TX_ACTS,
        "intent:malformed_inputs"
      );
      requireRule(s.kind === "ActCap" && (!s.targetObjectId || id !== null && equalBytes(s.targetObjectId, id)), "capability:scope_violation");
      exercise(cap, use.amount);
      acts.push({
        capability: cap.capability,
        target,
        amount: use.amount,
        holder: cap.ownership.kind === "ownedByPrincipal" ? cap.ownership.principalId : null
      });
    }
  }
  requireRule(needed.size === 0, "auth:missing_owner_signature");
  for (const d of b.resourceDeltas) {
    if (d.authorizingCapRef === null) {
      requireRule(d.direction === "mint" && b.definitions.some((x) => equalBytes(x.resourceId, d.entry.resourceId)) || definitions(toHex(d.entry.resourceId))?.supplyPolicy === "predicate-controlled", "capability:not_found");
      continue;
    }
    const cap = find(d.authorizingCapRef), s = cap.capability.spec;
    requireRule(s.kind === (d.direction === "mint" ? "MintCap" : "BurnCap") && contains(s.resourceIds, d.entry.resourceId), "capability:scope_violation");
    exercise(cap, quantity(d.entry));
  }
  grants.settle();
  return acts;
}
function requireUsable(o, b, inputs, grants, effectiveTimeMs) {
  const c = o.capability, t = c.temporalBound;
  requireRule(
    o.ownership.kind === "ownedByPrincipal" ? contains(b.requiredSigners, o.ownership.principalId) : isGuarded(o) && inputs.includes(o),
    "capability:not_held"
  );
  requireRule((t.validFromMs === null || effectiveTimeMs >= t.validFromMs) && (t.expiresAtMs === null || effectiveTimeMs <= t.expiresAtMs) && (t.expiresAtAuthorityCutMs === null || b.authorityCutMs <= t.expiresAtAuthorityCutMs), "capability:expired");
  requireRule(b.authorityCutMs >= c.minAuthorityCutMs, "capability:stale_authority");
  grants.requireLive(o);
}
var subset = (a, b) => a.every((x) => contains(b, x));
var sameId = (a, b) => a === b || a !== null && b !== null && equalBytes(a, b);
var sameIds = (a, b) => a.length === b.length && a.every((x, i) => equalBytes(x, b[i]));
function narrows(child, parent) {
  if (child.kind === "ActCap") return parent.kind === "ActCap" && equalBytes(child.grantor, parent.grantor) && child.scope === parent.scope && (parent.targetObjectId === null || sameId(child.targetObjectId, parent.targetObjectId)) && (parent.boundDigest === null || sameId(child.boundDigest, parent.boundDigest));
  if (parent.kind !== child.kind || !subset(child.resourceIds, parent.resourceIds)) return false;
  if (child.kind !== "SpendCap" || parent.kind !== "SpendCap") return true;
  return equalBytes(child.grantor, parent.grantor) && (parent.allowedRecipients === null || child.allowedRecipients !== null && subset(child.allowedRecipients, parent.allowedRecipients));
}
function within(c, p) {
  const from = (a, z) => z === null || a !== null && a >= z;
  const until = (a, z) => z === null || a !== null && a <= z;
  return from(c.temporalBound.validFromMs, p.temporalBound.validFromMs) && until(c.temporalBound.expiresAtMs, p.temporalBound.expiresAtMs) && until(c.temporalBound.expiresAtAuthorityCutMs, p.temporalBound.expiresAtAuthorityCutMs) && c.minAuthorityCutMs >= p.minAuthorityCutMs;
}
function rootRevoker(s, definition) {
  if (s.kind === "SpendCap" || s.kind === "ActCap") return s.grantor;
  const issuer = definition(s.resourceIds[0])?.issuerPrincipalId;
  requireRule(issuer && s.resourceIds.every((id) => {
    const d = definition(id);
    return d && d.supplyPolicy !== "fixed" && equalBytes(d.issuerPrincipalId, issuer);
  }), "capability:not_issuable");
  return issuer;
}
function checkCapabilityOutputs(b, inputs, refs, outputs, objectOf, grants, effectiveTimeMs) {
  b.proposedOutputs.forEach((out, i) => {
    const c = out.capability;
    if (!c) return;
    if (out.identity.kind === "successor") {
      const p = inputs[out.identity.inputIndex]?.capability;
      requireRule(p && equalBytes(encodeLedgerCbor(encodeCapability(c)), encodeLedgerCbor(encodeCapability(p))), "capability:successor_mismatch");
    } else if (c.lineage.length === 0) {
      const revoker = rootRevoker(c.spec, (id) => b.definitions.find((d) => equalBytes(d.resourceId, id)));
      requireRule(contains(b.requiredSigners, revoker) || grantingObject(out, objectOf), "capability:grantor_unsigned");
      grants.issue(outputs[i].objectId, c, revoker);
    } else {
      const parent = [...inputs, ...refs].find((o) => equalBytes(o.objectId, c.lineage[c.lineage.length - 1]));
      const p = parent?.capability;
      requireRule(parent && p, "capability:not_found");
      requireUsable(parent, b, inputs, grants, effectiveTimeMs);
      requireRule(
        sameIds(c.lineage, [...p.lineage, parent.objectId]) && c.delegationDepth < p.delegationDepth && narrows(c.spec, p.spec) && within(c, p),
        "capability:not_attenuated"
      );
      grants.issue(outputs[i].objectId, c, parent.ownership.kind === "ownedByPrincipal" ? parent.ownership.principalId : objectPrincipal(parent.objectId));
    }
  });
}

// packages/ledger-program/src/conservation.ts
function checkDescriptor(d) {
  requireRule(equalBytes(d.resourceId, resourceId(d.originLogId, d.originDomainId, d.issuerPrincipalId, d.salt)) && d.maxSupply !== null === (d.supplyPolicy === "capped") && (d.kind === "fungible" || d.displayDecimals === 0) && (d.policyPredicateRef === null ? d.supplyPolicy !== "predicate-controlled" : d.policyPredicateRef[1].length === 32), "resource:invalid_descriptor");
}
function checkEntries(entries, definitions) {
  entries.forEach((r, i) => {
    const order = i === 0 ? -1 : compareBytes(entries[i - 1].resourceId, r.resourceId);
    requireRule(order !== 0, "conservation:duplicate_resource");
    requireRule(order < 0, "conservation:unsorted_resources");
    const d = definitions(toHex(r.resourceId));
    requireRule(d, "conservation:unknown_resource");
    requireRule(isUnits(r) === (d.kind === "non-fungible"), "conservation:wrong_kind");
    requireRule(quantity(r) > 0n, "conservation:zero_dust");
    if (isUnits(r)) requireRule(r.units.length <= MAX_ENTRY_UNITS && strictlySorted(r.units), "conservation:unsorted_units");
  });
}
var unitKey = (resource, unit) => toHex(resource) + toHex(unit);
function checkConservation(state, b, inputs, definitions) {
  const left = /* @__PURE__ */ new Map(), right = /* @__PURE__ */ new Map();
  const supply = /* @__PURE__ */ new Map(), mintedUnits = [];
  function add(side, r) {
    const id = toHex(r.resourceId);
    if (!isUnits(r)) {
      side.set(id, sum(side.get(id) ?? 0n, r.amount));
      return;
    }
    for (const u of r.units) {
      const key = unitKey(r.resourceId, u);
      requireRule(!side.has(key), "conservation:duplicate_unit");
      side.set(key, 1n);
    }
  }
  for (const o of [...inputs, ...b.proposedOutputs]) checkEntries(o.resources, definitions);
  for (const o of inputs) for (const r of o.resources) add(left, r);
  for (const w of b.withdrawals) {
    const taken = { resourceId: w.resourceId, amount: w.amount };
    checkEntries([taken], definitions);
    add(left, taken);
  }
  for (const o of b.proposedOutputs) for (const r of o.resources) add(right, r);
  for (const d of b.definitions) supply.set(toHex(d.resourceId), { resourceId: d.resourceId, totalMinted: 0n, totalBurned: 0n, circulating: 0n });
  for (const { entry: entry2, direction } of b.resourceDeltas) {
    checkEntries([entry2], definitions);
    const id = toHex(entry2.resourceId), n = quantity(entry2);
    const isNew = b.definitions.some((x) => equalBytes(x.resourceId, entry2.resourceId));
    requireRule(definitions(id).supplyPolicy !== "fixed" || isNew && direction === "mint", "conservation:supply_fixed");
    const s = supply.get(id) ?? state.supply.get(id);
    if (direction === "mint") {
      s.totalMinted = sum(s.totalMinted, n);
      if (isUnits(entry2)) for (const u of entry2.units) {
        const key = unitKey(entry2.resourceId, u);
        requireRule(!state.units.has(key), "conservation:unit_already_minted");
        mintedUnits.push(key);
      }
      add(left, entry2);
    } else {
      s.totalBurned = sum(s.totalBurned, n);
      add(right, entry2);
    }
    supply.set(id, s);
  }
  for (const [id, s] of supply) {
    requireRule(s.totalMinted >= s.totalBurned, "conservation:mismatch");
    s.circulating = subU256(s.totalMinted, s.totalBurned);
    const max = definitions(id).maxSupply;
    requireRule(max === null || s.circulating <= max, "conservation:cap_exceeded");
  }
  for (const key of /* @__PURE__ */ new Set([...left.keys(), ...right.keys()])) requireRule(left.get(key) === right.get(key), "conservation:mismatch");
  return { supply, mintedUnits };
}

// packages/ledger-program/src/state.ts
var LEDGER_STATE_FORMAT = "chronolog-ledger-state/v3";
var TABLES_DOMAIN = "chronolog-ledger/tables/v1";
var EMPTY_TABLES_ROOT = "cas:sha256-c8d2a2faffac41f71f26c294b42fd997ce116a1c15dc9bcbf768baf30e05b840";
var tableKey = (table, keyHex) => table + "/" + keyHex;
var importKey = (actor, id) => toHex(actor) + toHex(id);
var MissingTableNode = class extends Error {
  constructor(hash) {
    super("ledger tables: missing CAS node " + hash);
    this.hash = hash;
    this.name = "MissingTableNode";
  }
  hash;
};
var defaultBackend;
function setDefaultTablesBackend(backend) {
  defaultBackend = backend;
}
function defaultTablesBackend() {
  if (!defaultBackend) throw new TypeError("ledger tables backend");
  return defaultBackend;
}
var encode2 = (x) => encodeLedgerCbor(toCbor(x));
var hex = (b) => toHex(b);
var TablesView = class {
  constructor(backend, root, overlay) {
    this.backend = backend;
    this.root = root;
    this.overlay = overlay;
  }
  backend;
  root;
  overlay;
  // The empty tree has no entries and is never read: a replica's CAS holds no genesis nodes, and a
  // read-only query cannot create them. It is created when the first writes commit.
  read(key) {
    if (this.overlay.has(key)) return this.overlay.get(key);
    return this.root === EMPTY_TABLES_ROOT ? null : this.backend.get(this.root, key);
  }
  write(key, value) {
    this.overlay.set(key, value);
  }
  keys(prefix) {
    const out = new Set(this.root === EMPTY_TABLES_ROOT ? [] : this.backend.range(this.root, prefix).map((e) => e.key));
    for (const [k, v] of this.overlay) if (k.startsWith(prefix)) {
      if (v === null) out.delete(k);
      else out.add(k);
    }
    return [...out].sort();
  }
  commit() {
    if (this.overlay.size) {
      const ops = [...this.overlay.keys()].sort().map((key) => {
        const value = this.overlay.get(key);
        return value === null ? { type: "delete", key } : { type: "set", key, value };
      });
      if (this.root === EMPTY_TABLES_ROOT && this.backend.empty() !== EMPTY_TABLES_ROOT) throw new TypeError("ledger tables backend");
      this.root = this.backend.mutate(this.root, ops);
      this.overlay = /* @__PURE__ */ new Map();
    }
    return this.root;
  }
};
var LedgerTable = class {
  constructor(view, name, decode, pack) {
    this.view = view;
    this.name = name;
    this.decode = decode;
    this.pack = pack;
  }
  view;
  name;
  decode;
  pack;
  cache = /* @__PURE__ */ new Map();
  has(key) {
    return this.raw(key) !== null;
  }
  get(key) {
    let v = this.cache.get(key);
    if (v === void 0) {
      const raw = this.raw(key);
      if (raw === null) return void 0;
      v = this.decode(fromHex(raw));
      this.cache.set(key, v);
    }
    return structuredClone(v);
  }
  set(key, value) {
    this.view().write(tableKey(this.name, key), hex(this.pack(value)));
    this.cache.set(key, structuredClone(value));
    return this;
  }
  delete(key) {
    if (!this.has(key)) return false;
    this.view().write(tableKey(this.name, key), null);
    this.cache.delete(key);
    return true;
  }
  /** The table's keys (lowercase hex) that start with `start`, sorted. */
  keys(start = "") {
    const prefix = tableKey(this.name, "");
    return this.view().keys(prefix + start).map((k) => k.slice(prefix.length));
  }
  /** Bytes as stored: the canonical CBOR of the table value. */
  bytes(key) {
    const raw = this.raw(key);
    return raw === null ? void 0 : fromHex(raw);
  }
  raw(key) {
    return this.view().read(tableKey(this.name, key));
  }
};
var objectBytes = (o) => encodeLedgerCbor(encodeVersionedObject(o));
var supplyBytes = (r) => encodeLedgerCbor(encodeSupplyRecord(r));
var descriptorBytes = (d) => encodeLedgerCbor(encodeResourceDescriptor(d));
var receiptBytes = (r) => encode2({ txId: fromHex(r.txId), outcomeDigest: fromHex(r.outcomeDigest) });
var id32 = (v) => fixedBytes(expectTag(v, "bytes").value);
var decodeImportMarker = (b) => {
  const r = asRecord(decodeLedgerCbor(b));
  return {
    txId: id32(r.txId),
    atMs: expectTag(r.atMs, "uint").value,
    sourceLogId: id32(r.sourceLogId),
    sourceDomainId: expectTag(r.sourceDomainId, "text").value
  };
};
var decodeReceipt = (b) => {
  const r = asRecord(decodeLedgerCbor(b));
  return { txId: toHex(id32(r.txId)), outcomeDigest: toHex(id32(r.outcomeDigest)) };
};
function effectValue(v) {
  if (v?.tag === "text") return v.value;
  if (v?.tag === "array") return v.items.map(effectValue);
  return Object.fromEntries(Object.entries(asRecord(v)).map(([k, x]) => [k, effectValue(x)]));
}
var intentionBytes = (e) => encode2({ id: fromHex(e.id), topic: e.topic, payload: e.payload });
var decodeIntention = (b) => {
  const r = asRecord(decodeLedgerCbor(b));
  return { id: toHex(id32(r.id)), topic: expectTag(r.topic, "text").value, payload: effectValue(r.payload) };
};
var LedgerState = class _LedgerState {
  constructor(logId, domainId, json = emptyState(), backend = defaultBackend) {
    this.logId = logId;
    this.domainId = domainId;
    if (json === null || typeof json !== "object" || json.format !== LEDGER_STATE_FORMAT || typeof json.tables !== "string")
      throw new TypeError("ledger state format");
    if (!backend) throw new TypeError("ledger tables backend");
    this.view = new TablesView(backend, json.tables, new Map(Object.entries(json.pending ?? {})));
    const view = () => this.view;
    this.objects = new LedgerTable(view, "objects", (b) => decodeVersionedObject(b), objectBytes);
    this.accounts = new LedgerTable(view, "accounts", (b) => decodeAccountRecord(b), (a) => encodeLedgerCbor(encodeAccountRecord(a)));
    this.consumed = new LedgerTable(view, "consumed", (b) => decodeConsumedMarker(b), encode2);
    this.definitions = new LedgerTable(view, "definitions", (b) => decodeResourceDescriptor(b), descriptorBytes);
    this.supply = new LedgerTable(view, "supply", (b) => decodeSupplyRecord(b), supplyBytes);
    this.imports = new LedgerTable(view, "imports", decodeImportMarker, encode2);
    this.requests = new LedgerTable(view, "requests", decodeReceipt, receiptBytes);
    this.receipts = new LedgerTable(view, "receipts", decodeReceipt, receiptBytes);
    this.units = new LedgerTable(view, "units", (b) => decodeUnitMarker(b), encode2);
    this.grants = new LedgerTable(view, "grants", (b) => decodeGrantRecord(b), (g) => encodeLedgerCbor(encodeGrantRecord(g)));
    this.programs = new LedgerTable(
      view,
      "programs",
      (b) => decodeProgram(expectTag(decodeLedgerCbor(b), "bytes").value),
      (p) => encodeLedgerCbor(bytes(encodeProgram(p)))
    );
    this.intentions = new LedgerTable(view, "intentions", decodeIntention, intentionBytes);
  }
  logId;
  domainId;
  view;
  objects;
  /** By principal and resource (`accountKey`). */
  accounts;
  consumed;
  definitions;
  supply;
  /** What this ledger has acted on of others, by who acted and `importId` (`importKey`). */
  imports;
  requests;
  receipts;
  units;
  grants;
  programs;
  intentions;
  get backend() {
    return this.view.backend;
  }
  fork() {
    return this.on(this.view.backend);
  }
  /** The same tables, with the writes not yet in the tree, over another store. */
  on(backend) {
    const next = new _LedgerState(this.logId, this.domainId, { format: LEDGER_STATE_FORMAT, tables: this.view.root }, backend);
    next.view = new TablesView(backend, this.view.root, new Map(this.view.overlay));
    return next;
  }
  /** Writes not yet in the tree, as table entries (a deletion is null). */
  pendingEntries() {
    return this.view.overlay.entries();
  }
  /** Commit pending writes and return the tables root (`cas:sha256-<hex>`). */
  tablesRoot() {
    return this.view.commit();
  }
  toJson() {
    return { format: LEDGER_STATE_FORMAT, tables: this.tablesRoot() };
  }
};
function ledgerStateRoot(state) {
  return fromHex(state.tablesRoot().slice("cas:sha256-".length));
}
function emptyState() {
  return { format: LEDGER_STATE_FORMAT, tables: EMPTY_TABLES_ROOT };
}

// packages/ledger-program/src/imports.ts
import { decodeProllyProof, verifyProllyProof } from "@chronolog/prolly";
function rowEntry(row) {
  switch (row.kind) {
    case "object":
      return { key: tableKey("objects", toHex(row.object.objectId)), value: objectBytes(row.object) };
    case "account":
      return { key: tableKey("accounts", accountKey(row.principalId, row.resourceId)), value: encodeLedgerCbor(encodeAccountRecord({ balance: row.balance })) };
    case "unused":
      return { key: tableKey("imports", importKey(row.actor, row.importId)), value: null };
  }
}
function checkImport(x, verifySignature) {
  const { attestation: a, certificate, committee, row } = x;
  const signed = verifySettlementQC(a, certificate, committee, {
    logId: a.logId,
    domainId: a.domainId,
    contractHash: a.contractHash,
    throughMs: a.executedThroughMs,
    verifySignature
  });
  requireRule(signed.ok, signed.ok ? "" : signed.code);
  requireRule(row.kind !== "object" || row.object.domainId === a.domainId, "import:not_in_state");
  const { key, value } = rowEntry(row);
  let proof;
  try {
    proof = decodeProllyProof(x.proof);
  } catch (error) {
    if (!isMalformedTree(error)) throw error;
    return requireRule(false, "import:not_in_state");
  }
  const { valid } = verifyProllyProof(toHex(a.domainStateRoot), proof, {
    expectedKey: utf8(key),
    expectedKeyMode: "order-keyed",
    expectedDomain: TABLES_DOMAIN,
    ...value ? { expectedValue: utf8(toHex(value)) } : {}
  });
  requireRule(valid && proof.kind === (value ? "inclusion" : "absence"), "import:not_in_state");
}
var isMalformedTree = (error) => error instanceof Error && (error.name === "CanonicalError" || error.message.startsWith("PROLLY_"));
var isConfigured = ({ attestation: a }, sources) => sources.some((s) => equalBytes(s.logId, a.logId) && s.domainId === a.domainId && equalBytes(s.committeeConfigHash, a.committeeConfigHash));

// packages/ledger-program/src/view.ts
var UNIT = record({ _unit: bool(true) });
var hashText = (s) => sha256(utf8(s));
var some = (v) => v === null ? null : [1, v];
var TARGET = { input: "Input", output: "OutputInit", resourceDelta: "ResourceDelta", withdrawal: "Withdrawal", grant: "Grant", revocation: "Revocation" };
var wireTarget = (t) => [TARGET[t.kind], t.index];
var entry = (r) => ({ amount: u256ToBytes(quantity(r)), resourceId: r.resourceId, units: isUnits(r) ? r.units : [] });
function ownership(g) {
  switch (g.kind) {
    case "immutable":
      return { tag: "array", items: [text("Immutable"), UNIT] };
    case "ownedByPrincipal":
      return toCbor(["OwnedByPrincipal", g.principalId]);
    case "sharedByPredicate":
      return toCbor([
        "SharedByPredicate",
        { domainIdHash: hashText(g.domainId), paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1] }
      ]);
    case "ownedByPredicate":
      return toCbor([
        "OwnedByPredicate",
        { checkOnInit: g.checkOnInit, paramsDigest: g.paramsDigest, predicateRef: g.predicateRef[1] }
      ]);
  }
}
function common(o) {
  return {
    datumBytes: bytes(o.datum),
    datumHash: bytes(sha256(o.datum)),
    hasCapability: bool(o.capability !== null),
    objectId: bytes(o.objectId),
    ownership: ownership(o.ownership),
    resources: toCbor(o.resources.map(entry)),
    version: uint(o.version)
  };
}
var objectView = (o) => decodeVal(ObjectView, record({ ...common(o), provenance: toCbor({
  createdTxId: o.provenance.createdTxId,
  originDomainIdHash: hashText(o.provenance.originDomainId),
  originLogId: o.provenance.originLogId
}) }));
var outputView = (o, p) => decodeVal(OutputView, record({
  ...common(o),
  allocatedTo: toCbor(some(p.allocatedTo)),
  identity: toCbor(p.identity.kind === "successor" ? ["Successor", p.identity.inputIndex] : ["Fresh", { _unit: true }])
}));
function rowView(row) {
  switch (row.kind) {
    case "object":
      return { tag: "array", items: [text("Object"), record(common(row.object))] };
    case "account":
      return toCbor(["Account", { balance: u256ToBytes(row.balance), owner: row.principalId, resourceId: row.resourceId }]);
    case "unused":
      return toCbor(["Unused", { actor: row.actor, importId: row.importId }]);
  }
}
function predicateContext(t, target, program, ref2, redeemer) {
  const { body: b } = t;
  const guarded = { input: t.inputs, output: t.outputs, resourceDelta: [], withdrawal: t.accounts.map((a) => a.object), grant: t.grantors, revocation: t.revokers }[target.kind][target.index];
  const datum = guarded ? guarded.datum : encode({ _unit: true });
  const targetDatumVal = decodeDatum(program.datumTy, datum);
  requireRule(targetDatumVal, "predicate:bad_datum");
  const redeemerVal = decodeDatum(program.redeemerTy, redeemer);
  requireRule(redeemerVal, "predicate:bad_redeemer");
  return {
    target: { tag: target.kind === "output" ? "outputInit" : target.kind, idx: BigInt(target.index) },
    targetDatumVal,
    redeemerVal,
    txId: t.txId,
    planId: t.planId,
    programRef: ref2,
    logId: b.logId,
    domainIdHash: hashText(b.domainId),
    authorityCutMs: b.authorityCutMs,
    effectiveTimeMs: t.effectiveTimeMs,
    caps: t.caps,
    signers: b.requiredSigners,
    inputs: t.inputs.map(objectView),
    refInputs: t.refs.map(objectView),
    outputs: t.outputs.map((o, i) => outputView(o, b.proposedOutputs[i])),
    resourceDeltas: b.resourceDeltas.map((d) => decodeVal(ResourceDeltaView, toCbor({
      authorizingCapObjectId: some(d.authorizingCapRef && d.authorizingCapRef.objectId),
      direction: [d.direction === "mint" ? "Mint" : "Burn", { _unit: true }],
      entry: entry(d.entry)
    }))),
    imports: t.imports.map(({ importId, target: target2, configured, from: { attestation: a, row } }) => decodeVal(ImportView, record({
      committee: bytes(a.committeeConfigHash),
      configured: bool(configured),
      importId: bytes(importId),
      row: rowView(row),
      sourceDomainIdHash: bytes(hashText(a.domainId)),
      sourceLogId: bytes(a.logId),
      stateRoot: bytes(a.domainStateRoot),
      target: toCbor(wireTarget(target2)),
      throughMs: uint(a.executedThroughMs)
    }))),
    statements: t.statements.map(({ digest, statement: { core } }) => decodeVal(StatementView, toCbor({ digest, payload: core.payload, signers: core.signers, typeId: core.typeId }))),
    acts: t.acts.map((a) => {
      const s = a.capability.spec;
      if (s.kind !== "ActCap") throw new TypeError("act");
      return decodeVal(ActView, toCbor({
        amount: u256ToBytes(a.amount),
        boundDigest: some(s.boundDigest),
        grantor: s.grantor,
        holder: some(a.holder),
        scope: utf8(s.scope),
        target: wireTarget(a.target),
        targetObjectId: some(s.targetObjectId)
      }));
    }),
    accounts: t.accounts.map((a) => decodeVal(AccountView, toCbor({
      balance: u256ToBytes(a.balance),
      object: some(a.object && a.object.objectId),
      owner: a.owner,
      paidIn: u256ToBytes(a.paidIn),
      resourceId: a.resourceId,
      takenOut: u256ToBytes(a.takenOut)
    })))
  };
}

// packages/ledger-program/src/kernel.ts
var StateFault = class extends HostFaultError {
};
var MAX_TX_USES = 32;
var MAX_TX_REVOCATIONS = 32;
var MAX_TX_DEFINITIONS = 8;
var MAX_TX_PROGRAMS = 4;
var MAX_OBJECT_RESOURCES = 16;
var guardProgram = (o) => o.ownership.kind === "ownedByPredicate" || o.ownership.kind === "sharedByPredicate" ? o.ownership.predicateRef[1] : null;
function readObject(state, ref2, consuming) {
  requireRule(!consuming || !state.consumed.has(refKey(ref2)), "object:already_consumed");
  const o = state.objects.get(toHex(ref2.objectId));
  requireRule(o && o.version === ref2.version, "object:not_found");
  return o;
}
function resolveDatum(value, refs) {
  if (value.tag === "array") return array(value.items.map((x) => resolveDatum(x, refs)));
  if (value.tag !== "map") return value;
  const kind = value.entries.find(([k]) => k.tag === "text" && k.value === "kind")?.[1];
  if (kind?.tag === "text" && kind.value === "outputOrdinal") {
    const index = asRecord(value).index;
    requireRule(value.entries.length === 2 && index?.tag === "uint" && index.value < BigInt(refs.length), "intent:malformed_inputs");
    const objectRef = refs[Number(index.value)];
    requireRule(objectRef, "intent:malformed_inputs");
    return toCbor({ kind: "existing", objectRef });
  }
  return { tag: "map", entries: value.entries.map(([k, v]) => [resolveDatum(k, refs), resolveDatum(v, refs)]) };
}
function materializeOutputs(body, id = txId(body)) {
  const used = /* @__PURE__ */ new Set();
  const refs = body.proposedOutputs.map(({ identity }, j) => {
    if (identity.kind !== "successor") return { objectId: freshObjectId(id, j), version: 0n };
    const r = body.consumedInputs[identity.inputIndex];
    requireRule(r && !used.has(identity.inputIndex), "intent:malformed_inputs");
    used.add(identity.inputIndex);
    requireRule(r.version < U64_MAX, "object:version_overflow");
    return { objectId: r.objectId, version: r.version + 1n };
  });
  const named = refs.map((r, j) => isPayment(body.proposedOutputs[j]) ? null : r);
  return body.proposedOutputs.map((o, j) => ({
    ...refs[j],
    domainId: body.domainId,
    ownership: o.ownership,
    resources: o.resources,
    capability: o.capability,
    datum: encodeLedgerCbor(resolveDatum(decodeLedgerCbor(o.datum), named)),
    provenance: { originLogId: body.logId, originDomainId: body.domainId, createdTxId: id }
  }));
}
function syntax(state, intent, ctx) {
  const b = intent.body, lim = b.declaredBounds;
  const id = guardCodec(() => {
    decodeIntentBody(encodeIntentBody(b));
    return txId(b);
  });
  requireRule(equalBytes(b.logId, state.logId) && b.domainId === state.domainId, "intent:wrong_domain");
  requireRule((lim.validFromMs === null || ctx.effectiveTimeMs >= lim.validFromMs) && (lim.validUntilMs === null || ctx.effectiveTimeMs <= lim.validUntilMs), "bounds:invalid_window");
  const datumLimit = Math.min(lim.maxDatumBytes, MAX_DATUM_BYTES);
  const count = (kind) => b.readOnlyRefs.filter((r) => r.kind === kind).length;
  requireRule(b.consumedInputs.length <= MAX_TX_INPUTS && b.withdrawals.length <= MAX_TX_WITHDRAWALS && b.readOnlyRefs.length <= MAX_TX_REFS && b.resourceDeltas.length <= MAX_TX_DELTAS && b.proposedOutputs.length <= Math.min(MAX_TX_OUTPUTS, lim.maxOutputs) && b.requiredSigners.length <= MAX_TX_SIGNERS && count("import") <= MAX_TX_IMPORTS && count("statement") <= MAX_TX_STATEMENTS && b.capabilityUses.length <= MAX_TX_USES && b.revocations.length <= MAX_TX_REVOCATIONS && b.definitions.length <= MAX_TX_DEFINITIONS && b.programs.length <= MAX_TX_PROGRAMS && b.proposedOutputs.every((o) => o.datum.length <= datumLimit && o.resources.length <= MAX_OBJECT_RESOURCES) && b.redeemersByTarget.reduce((n, r) => n + r.fuelLimit, 0n) <= lim.maxFuel && lim.maxFuel <= ctx.remainingStatementFuel, "bounds:exceeded");
  requireRule(
    b.requiredSigners.length + b.consumedInputs.length > 0 && strictlySorted(b.requiredSigners) && strictlySorted(b.revocations) && b.requiredSigners.length === intent.signatures.length && strictlySorted(b.consumedInputs.map((r) => r.objectId)) && b.readOnlyRefs.every((r, i, all) => r.kind === "object" || !all.some((x, j) => j < i && (r.kind === "statement" ? x.kind === r.kind && equalBytes(x.digest, r.digest) : x.kind === r.kind && equalBytes(x.importId, r.importId)))),
    "intent:malformed_inputs"
  );
  checkAccountShapes(b);
  for (const o of b.proposedOutputs) {
    requireRule(o.ownership.kind !== "sharedByPredicate" || o.ownership.domainId === b.domainId, "intent:wrong_domain");
    if (!o.capability) continue;
    checkCapabilityShape(o.capability);
    requireRule(o.resources.length === 0, "capability:carries_value");
  }
  const outputs = guardCodec(() => materializeOutputs(b, id), "intent:malformed_inputs");
  requireRule(outputs.every((o) => o.datum.length <= datumLimit), "bounds:exceeded");
  const plan = planId(b);
  requireRule(!state.receipts.has(toHex(plan)), "intent:duplicate_already_committed");
  const key = requestKey(b);
  const receipt = key && state.requests.get(toHex(key));
  requireRule(!receipt, "intent:command_id_conflict");
  return { id, plan, outputs, key };
}
var isFinding = (core) => equalBytes(core.typeId, FINDING);
function checkFindings(state, statements, ctx) {
  const said = statements.flatMap(({ statement: { core } }) => isFinding(core) ? [core.payload] : []), evidence = ctx.findings?.evidence ?? [];
  requireRule(said.length === evidence.length, "finding:mismatch");
  said.forEach((payload, i) => requireRule(ctx.findings.holds(payload, evidence[i], state), "finding:not_found"));
}
function authenticate(intent, id, ctx) {
  const { body: b, signatures } = intent, a = ctx.authority;
  requireRule(a.authorityCutMs === b.authorityCutMs, "auth:authority_cut_mismatch");
  const keys = new Map(a.keys.flatMap((k) => k.length === 1952 ? [[toHex(principalId(k)), k]] : []));
  function check(who, message, sig) {
    const key = keys.get(toHex(who));
    requireRule(key, "auth:unknown_principal");
    requireRule(!a.revokedPrincipals?.has(toHex(who)), "auth:revoked");
    requireRule(sig.length === 3309 && ctx.verifySignature(key, message, sig), "auth:invalid_signature");
  }
  const payload = sigPayload(b.logId, b.domainId, id);
  b.requiredSigners.forEach((who, i) => check(who, payload, signatures[i]));
  const carried = ctx.statements ?? [];
  const named = b.readOnlyRefs.flatMap((r) => r.kind === "statement" ? [r.digest] : []);
  requireRule(carried.length === named.length, "statement:mismatch");
  return named.map((digest, i) => {
    const statement = carried[i], { core } = statement;
    requireRule(equalBytes(guardCodec(() => statementDigest(core)), digest), "statement:mismatch");
    requireRule(equalBytes(core.logId, b.logId) && core.domainId === b.domainId, "statement:wrong_domain");
    requireRule(core.authorityCutMs <= b.authorityCutMs, "statement:future_authority");
    requireRule((isFinding(core) ? core.signers.length === 0 && ctx.findings : core.signers.length > 0) && core.signers.length <= MAX_TX_SIGNERS && strictlySorted(core.signers) && core.signers.length === statement.signatures.length && core.payload.length <= MAX_DATUM_BYTES, "statement:malformed");
    core.signers.forEach((who, j) => check(who, digest, statement.signatures[j]));
    return { digest, statement };
  });
}
function readReferences(state, b, ctx) {
  const refs = [], carried = ctx.imports ?? [], imports = [];
  for (const r of b.readOnlyRefs) {
    if (r.kind === "object") {
      requireRule(!b.consumedInputs.some((i) => sameRef(i, r.objectRef)) && !refs.some((o) => sameRef(o, r.objectRef)), "intent:malformed_inputs");
      refs.push(readObject(state, r.objectRef, false));
    } else if (r.kind === "import") {
      const x = carried[imports.length];
      requireRule(x && equalBytes(guardCodec(() => importIdOf(x)), r.importId), "import:mismatch");
      checkImport(x, ctx.verifySignature);
      requireRule(!ctx.vouches || ctx.vouches(x), "import:not_so");
      imports.push({ importId: r.importId, target: r.target, from: x, configured: isConfigured(x, ctx.authority.sources ?? []) });
    }
  }
  requireRule(imports.length === carried.length, "import:mismatch");
  return { refs, imports };
}
function importActor(target, b, inputs, accounts, policyOf) {
  const { kind, index } = target;
  const o = kind === "input" ? inputs[index] : kind === "withdrawal" && index < b.withdrawals.length ? accounts[index].object : null;
  if (o && isGuarded(o)) return kind === "input" ? o.objectId : accounts[index].owner;
  const resource = kind === "resourceDelta" ? b.resourceDeltas[index]?.entry.resourceId : void 0;
  requireRule(resource && policyOf(toHex(resource)), "import:bad_target");
  return resource;
}
function requiredPredicates(b, inputs, accounts, grantors, revokers, policyOf) {
  const list = [];
  const add = (kind, index, predicate) => {
    if (predicate) list.push({ target: { kind, index }, predicate });
  };
  inputs.forEach((o, i) => add("input", i, guardProgram(o)));
  b.proposedOutputs.forEach((o, i) => {
    if (o.ownership.kind !== "ownedByPredicate" || o.ownership.checkOnInit) add("output", i, guardProgram(o));
  });
  b.resourceDeltas.forEach((d, i) => add("resourceDelta", i, policyOf(toHex(d.entry.resourceId))));
  b.withdrawals.forEach((_, i) => {
    const o = accounts[i].object;
    if (o) add("withdrawal", i, guardProgram(o));
  });
  grantors.forEach((o, i) => {
    if (o) add("grant", i, guardProgram(o));
  });
  revokers.forEach((o, i) => {
    if (o) add("revocation", i, guardProgram(o));
  });
  return list;
}
var consumptionSlot = (r) => toHex(r.objectId) + ":" + r.version;
var CONSUMED_TOPIC = "ledger.consumed";
function consumption(b, id, input, index, redeemer, outputs, ctx) {
  const objectId = toHex(input.objectId), version = input.version.toString();
  const payload = {
    txId: toHex(id),
    objectId,
    version,
    predicate: toHex(guardProgram(input)),
    datum: toHex(input.datum),
    redeemer: toHex(redeemer),
    outputs: outputs.flatMap((o, j) => b.proposedOutputs[j].allocatedTo !== index ? [] : [{
      // A payment into an account left no object
      ...isPayment(b.proposedOutputs[j]) ? { objectId: "", version: "" } : { objectId: toHex(o.objectId), version: o.version.toString() },
      owner: o.ownership.kind === "ownedByPrincipal" ? toHex(o.ownership.principalId) : "",
      resources: o.resources.map((r) => ({ resourceId: toHex(r.resourceId), quantity: quantity(r).toString(), units: isUnits(r) ? r.units.map(toHex) : [] }))
    }])
  };
  return { id: ctx.effectId(consumptionSlot(input)), topic: CONSUMED_TOPIC, payload };
}
function executeTransition(state, intent, ctx) {
  let stage = 1, fuelUsed = 0n;
  try {
    const b = intent.body;
    const { id, plan, outputs, key } = syntax(state, intent, ctx);
    stage = 2;
    const statements = authenticate(intent, id, ctx);
    stage = 3;
    const inputs = b.consumedInputs.map((r) => readObject(state, r, true));
    const { refs, imports } = readReferences(state, b, ctx);
    const objectOf = objectsByPrincipal([...inputs, ...refs]), accounts = touchedAccounts(state, b, objectOf);
    requireRule(accounts.length <= MAX_TX_ACCOUNTS, "bounds:exceeded");
    const definitions = (r) => b.definitions.find((d) => toHex(d.resourceId) === r) ?? state.definitions.get(r);
    const policyOf = (r) => definitions(r)?.policyPredicateRef?.[1] ?? null;
    const usedImports = imports.map((x) => {
      const key2 = importKey(importActor(x.target, b, inputs, accounts, policyOf), x.importId);
      requireRule(!state.imports.has(key2), "import:already_used");
      return key2;
    });
    requireRule(inputs.every((o) => o.ownership.kind !== "immutable"), "object:immutable_consumed");
    for (const o of outputs) {
      requireRule(o.ownership.kind !== "immutable" || o.version === 0n, "object:invalid_version");
      requireRule(o.version !== 0n || !state.objects.has(toHex(o.objectId)) && !state.consumed.has(refKey(o)), "object:already_exists");
    }
    const published = new Map(b.programs.map((raw) => {
      requireRule(ctx.authority.programs === "open", "predicate:programs_closed");
      const p = guardCodec(() => decodeProgram(raw), "predicate:invalid_program");
      return [toHex(programRef(p)[1]), p];
    }));
    const programOf = (ref2) => published.get(toHex(ref2)) ?? state.programs.get(toHex(ref2));
    const known = (ref2) => published.has(toHex(ref2)) || state.programs.has(toHex(ref2));
    b.definitions.forEach((d, i) => {
      requireRule(equalBytes(d.originLogId, b.logId) && d.originDomainId === b.domainId, "resource:invalid_descriptor");
      checkDescriptor(d);
      requireRule(b.requiredSigners.some((x) => equalBytes(x, d.issuerPrincipalId)), "resource:issuer_unsigned");
      requireRule(
        !state.definitions.has(toHex(d.resourceId)) && !b.definitions.some((x, j) => j < i && equalBytes(x.resourceId, d.resourceId)),
        "resource:already_defined"
      );
      requireRule(!d.policyPredicateRef || known(d.policyPredicateRef[1]), "predicate:unknown_program");
    });
    b.proposedOutputs.forEach((o) => {
      const guard = guardProgram(o);
      requireRule(!guard || known(guard), "predicate:unknown_program");
      requireRule(o.allocatedTo === null || inputs[o.allocatedTo] && guardProgram(inputs[o.allocatedTo]), "intent:bad_allocation");
    });
    const grants = new Grants(state.grants, ctx.effectiveTimeMs);
    const acts = authorize(b, inputs, refs, outputs, definitions, accounts, objectOf, grants, ctx.effectiveTimeMs);
    stage = 4;
    const conserved = checkConservation(state, b, inputs, definitions);
    const balances = settleAccounts(accounts);
    checkCapabilityOutputs(b, inputs, refs, outputs, objectOf, grants, ctx.effectiveTimeMs);
    stage = 5;
    const grantors = b.proposedOutputs.map((o) => grantingObject(o, objectOf)), revokers = b.revocations.map((id2) => revokingObject(state.grants, id2, b.requiredSigners, objectOf));
    const required = requiredPredicates(b, inputs, accounts, grantors, revokers, policyOf);
    const redeemers = b.redeemersByTarget;
    requireRule(redeemers.length >= required.length, "predicate:missing_redeemer");
    requireRule(redeemers.length === required.length && required.every(({ target: t }, i) => redeemers[i].target.kind === t.kind && redeemers[i].target.index === t.index), "predicate:unexpected_redeemer");
    const view = {
      body: b,
      txId: id,
      planId: plan,
      effectiveTimeMs: ctx.effectiveTimeMs,
      inputs,
      outputs,
      refs,
      statements,
      imports,
      acts,
      accounts,
      caps: ctx.authority.caps ?? [],
      grantors,
      revokers
    };
    const effects = [];
    for (const [i, { target, predicate }] of required.entries()) {
      const { redeemer, fuelLimit } = redeemers[i];
      const program = programOf(predicate);
      requireRule(program, "predicate:unknown_program");
      if (!equalBytes(programRef(program)[1], predicate)) throw new StateFault("program digest mismatch");
      const { result, steps } = guardCodec(() => {
        const context = predicateContext(view, target, program, predicate, redeemer);
        encodeTransitionContext(context);
        return ctx.wasmInterpreter ? ctx.wasmInterpreter.runProgram(program, context, redeemer, fuelLimit) : runProgram(program, context, fuelLimit);
      }, "bounds:exceeded");
      fuelUsed += steps;
      requireRule(result.tag !== "fuelExhausted", "predicate:fuel_exhausted");
      if (result.tag !== "done") throw new HostFaultError("invalid CRL result");
      if (result.outcome.tag === "reject") throw new Rejection("predicate:rejected(" + result.outcome.code + ")");
      if (target.kind === "input") effects.push(consumption(b, id, inputs[target.index], target.index, redeemer, outputs, ctx));
    }
    checkFindings(state, statements, ctx);
    stage = 6;
    const next = state.fork();
    for (const o of inputs) {
      next.objects.delete(toHex(o.objectId));
      next.consumed.set(refKey(o), { txId: id, factId: ctx.factId, authorTimeMs: ctx.effectiveTimeMs, object: sha256(objectBytes(o)) });
    }
    outputs.forEach((o, j) => {
      if (!isPayment(b.proposedOutputs[j])) next.objects.set(toHex(o.objectId), o);
    });
    for (const [k, a] of balances) if (a.balance > 0n) next.accounts.set(k, a);
    else next.accounts.delete(k);
    for (const [ref2, p] of published) next.programs.set(ref2, p);
    for (const d of b.definitions) next.definitions.set(toHex(d.resourceId), d);
    for (const [k, s] of conserved.supply) next.supply.set(k, s);
    for (const u of conserved.mintedUnits) next.units.set(u, { mintTxId: id });
    for (const [k, g] of grants.changed) next.grants.set(k, g);
    for (const e of effects) next.intentions.set(e.id, e);
    for (const [i, { from: { attestation: a } }] of imports.entries())
      next.imports.set(usedImports[i], { txId: id, atMs: ctx.effectiveTimeMs, sourceLogId: a.logId, sourceDomainId: a.domainId });
    const receipt = { txId: toHex(id), outcomeDigest: toHex(sha256(encode(["accepted", id]))) };
    next.receipts.set(toHex(plan), receipt);
    if (key) next.requests.set(toHex(key), receipt);
    return { ok: true, state: next, txId: id, outputs, effects, fuelUsed };
  } catch (error) {
    if (!(error instanceof Rejection)) throw error;
    return { ok: false, state, code: error.code, stage, fuelUsed };
  }
}

// packages/ledger-program/src/witness-tables.ts
import { computeCasHashPure, createEmptyProllyTreeSync, getProllyEntrySync, mutateProllyTreeSync } from "@chronolog/prolly";
var utf82 = (s) => new TextEncoder().encode(s);
var text2 = (b) => new TextDecoder("utf-8", { fatal: true }).decode(b);
var PREFIX = "cas:sha256-";
var TREE = { keyMode: "order-keyed", domain: TABLES_DOMAIN };
var encodeNodes = (nodes) => encodeLedgerCbor(array(nodes.map((n) => array([bytes(n.bytes), ...n.links.map((l) => bytes(fixedBytes(l)))]))));
var decodeNodes = (raw) => expectTag(decodeLedgerCbor(raw), "array").items.map((n) => {
  const [data, ...links] = expectTag(n, "array").items.map((x) => expectTag(x, "bytes").value);
  if (!data) throw new TypeError("witness: node");
  return { bytes: data, links: links.map((l) => fixedBytes(l)) };
});
function tablesOver(source, limit = Infinity) {
  const held = /* @__PURE__ */ new Map();
  let left = limit;
  const store = {
    getSync(hash) {
      const known = held.get(hash);
      if (known) return known;
      const node = source(hash);
      if (!node) throw new MissingTableNode(hash);
      left -= node.bytes.length + 32 * node.links.length;
      requireRule(left >= 0, "bounds:not_checkable");
      held.set(hash, node);
      return node;
    },
    putSync(bytes2, links = []) {
      const hash = computeCasHashPure(bytes2, links);
      held.set(hash, { bytes: bytes2, links });
      return hash;
    }
  }, cas = store;
  return {
    empty: () => PREFIX + createEmptyProllyTreeSync(cas, TREE),
    get(root, key) {
      const value = getProllyEntrySync(cas, root.slice(PREFIX.length), utf82(key));
      return value === null ? null : text2(value);
    },
    mutate: (root, ops) => PREFIX + mutateProllyTreeSync(cas, root.slice(PREFIX.length), ops.map((op) => op.type === "set" ? { type: "set", key: utf82(op.key), value: utf82(op.value) } : { type: "delete", key: utf82(op.key) })),
    // The kernel never lists a table
    range: () => {
      throw new TypeError("tables over nodes: range");
    },
    node: (hash) => held.get(hash) ?? source(hash)
  };
}
function witnessTables(nodes) {
  const held = new Map(nodes.map((n) => {
    const links = n.links.map((l) => toHex(fixedBytes(l)));
    return [computeCasHashPure(n.bytes, links), { bytes: n.bytes, links }];
  }));
  return tablesOver((hash) => held.get(hash) ?? null);
}

// packages/ledger-program/src/judge.ts
var STEP_SLACK_MS = 3600000n;
var CHECKABLE_BYTES = 512 * 1024;
var CHECKABLE_FUEL = 4000000n;
function runByRules(rules, state, t, fact, host) {
  const left = CHECKABLE_BYTES - encodeTransaction(t).length;
  const refused = (code) => ({ ok: false, code, stage: 1, state, fuelUsed: 0n });
  if (left < 0) return refused("bounds:not_checkable");
  if (t.imports.some(({ row, attestation: a }) => row.kind !== "object" && equalBytes(a.logId, rules.home.logId) && a.domainId === rules.home.domainId)) return refused("import:not_checkable");
  const signers = new Set([t.intent.body.requiredSigners, ...t.statements.map((s) => s.core.signers)].flat().map(toHex));
  const before = state.fork();
  before.tablesRoot();
  const over = before.on(tablesOver((hash) => state.backend.node(hash), left));
  const result = executeTransition(over, t.intent, {
    ...fact,
    remainingStatementFuel: rules.maxFuel,
    authority: {
      authorityCutMs: rules.authorityCutMs,
      keys: t.keys,
      revokedPrincipals: new Set(rules.revokedPrincipals.map(toHex)),
      caps: rules.holders.filter((h) => signers.has(toHex(h.principalId))).map((h) => [h.principalId, utf8(h.role)]),
      programs: rules.programs,
      sources: rules.sources
    },
    statements: t.statements,
    imports: t.imports,
    verifySignature: host.verifySignature,
    wasmInterpreter: host.runner,
    ...host.vouches ? { vouches: host.vouches } : {}
  });
  if (!result.ok) return { ...result, state };
  const after = result.state.on(state.backend);
  try {
    const root = ledgerStateRoot(result.state);
    return { ok: true, root, result: { ...result, state: after } };
  } catch (error) {
    if (error instanceof Rejection) return refused(error.code);
    throw error;
  }
}
var isSo = (here) => ({ attestation: a, row }) => {
  if (!equalBytes(a.logId, here.logId) || a.domainId !== here.domainId) return true;
  if (row.kind !== "object") return false;
  const now = here.objects.get(toHex(row.object.objectId)), said = objectBytes(row.object);
  if (now?.version === row.object.version) return equalBytes(objectBytes(now), said);
  const used = here.consumed.get(refKey(row.object));
  return used !== void 0 && equalBytes(used.object, sha256(said));
};
var readRules = (evidence, hash) => {
  const rules = decodeLedgerRules(evidence);
  requireRule(equalBytes(rulesHash(rules), hash), "finding:other_rules");
  return rules;
};
function runHere(rules, state, t, fact, here, host) {
  const runner = host.interpreter(rules.crl);
  requireRule(runner, "finding:other_interpreter");
  return runByRules(rules, state, t, fact, { verifySignature: host.verifySignature, runner, vouches: isSo(here) });
}
var runStep = (rules, state, s, here, host) => runHere(rules, state, decodeTransaction(s.transaction), { effectiveTimeMs: s.atMs, factId: s.factId, effectId: (slot) => stepEffectId(rules.logId, s, slot) }, here, host);
var clockAfter = (clockMs, s) => s.atMs > clockMs ? s.atMs : clockMs;
var isTimely = (clockMs, s, claim) => s.atMs + STEP_SLACK_MS >= clockMs && s.atMs <= claim.throughMs;
function stateAt(rules, root, witness) {
  requireRule(witness.length <= CHECKABLE_BYTES / 4 * 5, "finding:too_large");
  return new LedgerState(rules.logId, rules.domainId, { format: LEDGER_STATE_FORMAT, tables: "cas:sha256-" + toHex(root) }, witnessTables(decodeNodes(witness)));
}
function stepHolds(claim, index, e, here, host) {
  if (!isStep(claim.steps, claim.count, index, { input: stepInputHash(e.input), after: e.after, clockMs: e.clockMs }, e.path)) return false;
  if (index === 0n ? e.before !== null : !e.before || !isStep(claim.steps, claim.count, index - 1n, e.before.leaf, e.before.path)) return false;
  const from = e.before?.leaf ?? { after: claim.from, clockMs: claim.fromMs }, s = decodeStepInput(e.input);
  if (!isTimely(from.clockMs, s, claim) || e.clockMs !== clockAfter(from.clockMs, s)) return false;
  if (index === claim.count - 1n && (!equalBytes(e.after, claim.to) || e.clockMs !== claim.toMs)) return false;
  const rules = readRules(e.rules, claim.rules), step = runStep(rules, stateAt(rules, from.after, e.witness), s, here, host);
  return step.ok && equalBytes(step.root, e.after);
}
function holds(f, e, here, host) {
  if (f.kind === "carried" && e.kind === "carried") {
    if (e.transaction.length > CHECKABLE_BYTES) return false;
    const { validFromMs, validUntilMs } = decodeTransaction(e.transaction).intent.body.declaredBounds;
    return equalBytes(transactionHash(e.transaction), f.input) && validFromMs === null && validUntilMs === null;
  }
  if (f.kind === "data" && e.kind === "data")
    return BigInt(e.steps.length) === f.claim.count && equalBytes(stepsRoot(e.steps.map((s) => ({ ...s, input: stepInputHash(s.input) }))), f.claim.steps);
  if (f.kind === "signed" && e.kind === "signed") {
    const { attestation: a, certificate, committee } = e.certified;
    return equalBytes(a.logId, f.log) && equalBytes(sha256(utf8(a.domainId)), f.domain) && equalBytes(a.committeeConfigHash, f.committee) && equalBytes(a.domainStateRoot, f.root) && a.executedThroughMs === f.throughMs && verifySettlementQC(a, certificate, committee, {
      logId: a.logId,
      domainId: a.domainId,
      contractHash: a.contractHash,
      throughMs: a.executedThroughMs,
      verifySignature: host.verifySignature
    }).ok;
  }
  if (f.kind === "step" && e.kind === "step") return stepHolds(f.claim, f.index, e, here, host);
  if (f.kind === "refused" && e.kind === "refused") {
    if (!equalBytes(transactionHash(e.transaction), f.input)) return false;
    const rules = readRules(e.rules, f.rules), fact = { effectiveTimeMs: f.atMs, factId: f.input, effectId: () => toHex(f.input) };
    return !runHere(rules, stateAt(rules, f.root, e.witness), decodeTransaction(e.transaction), fact, here, host).ok;
  }
  return false;
}
var isMalformed = (error) => error instanceof Rejection || error instanceof StateFault || error instanceof TypeError || error instanceof RangeError || isMalformedTree(error);
var findingHolds = (host) => (finding, evidence, here) => {
  try {
    return holds(decodeFinding(finding), decodeEvidence(evidence), here, host);
  } catch (error) {
    if (error instanceof MissingTableNode || isMalformed(error)) return false;
    throw error;
  }
};

// packages/ledger-program/src/reducer.ts
var LEDGER_PROGRAM_FORMAT = "chronolog-ledger-program/v3";
var ROLE = /^[a-z][a-z0-9_.-]{0,63}$/;
var NOT_HEX = /[^0-9a-f]/;
var isHex = (v, bytes2) => typeof v === "string" && v.length % 2 === 0 && (bytes2 === void 0 || v.length === bytes2 * 2) && !NOT_HEX.test(v);
var decimal = (v) => {
  if (typeof v !== "string" || !/^(?:0|[1-9][0-9]{0,19})$/.test(v)) throw new TypeError("config:decimal");
  return BigInt(v);
};
function readConfig(value) {
  const c = value;
  if (c === null || typeof c !== "object" || c.format !== LEDGER_PROGRAM_FORMAT || typeof c.crl !== "string" || !/^cas:sha256-[0-9a-f]{64}$/.test(c.crl) || c.predicates !== "wasm" && c.predicates !== "reference" || c.programs !== "open" && c.programs !== "genesis" || !isHex(c.logId, 32) || typeof c.domainId !== "string" || !Array.isArray(c.revokedPrincipals) || !c.revokedPrincipals.every((x) => isHex(x, 32)) || !Array.isArray(c.roles) || c.roles.length > 16 || !c.roles.every((x, i) => typeof x === "string" && ROLE.test(x) && (i === 0 || c.roles[i - 1] < x)))
    throw new TypeError("config:invalid");
  decimal(c.authorityCutMs);
  decimal(c.maxFuel);
  if (!Array.isArray(c.sources)) throw new TypeError("config:invalid");
  if (c.checkable !== void 0 && (c.roles.length || decimal(c.maxFuel) > CHECKABLE_FUEL || !Array.isArray(c.checkable?.holders) || !c.checkable.holders.every((h) => Array.isArray(h) && h.length === 2 && isHex(h[0], 32) && typeof h[1] === "string" && ROLE.test(h[1])) || !isHex(c.checkable.home?.logId, 32) || typeof c.checkable.home.domainId !== "string"))
    throw new TypeError("config:invalid");
  const sources = readSources(c.sources).map((x) => toHex(x.logId) + toHex(x.committeeConfigHash) + x.domainId);
  if (new Set(sources).size !== sources.length || c.sources.some((x) => x.logId === c.logId && x.domainId === c.domainId)) throw new TypeError("config:invalid");
  return c;
}
var readSources = (sources) => sources.map((s) => {
  if (s === null || typeof s !== "object" || !isHex(s.logId, 32) || typeof s.domainId !== "string" || !isHex(s.committee, 32)) throw new TypeError("config:invalid");
  return { logId: fromHex(s.logId), domainId: s.domainId, committeeConfigHash: fromHex(s.committee) };
});
function checkableRules(c) {
  if (!c.checkable) throw new TypeError("ledger: not checkable");
  return {
    kernel: KERNEL,
    logId: fromHex(c.logId),
    domainId: c.domainId,
    crl: fromHex(c.crl.slice(-64)),
    authorityCutMs: decimal(c.authorityCutMs),
    maxFuel: decimal(c.maxFuel),
    programs: c.programs,
    revokedPrincipals: c.revokedPrincipals.map(fromHex),
    sources: readSources(c.sources),
    holders: c.checkable.holders.map(([who, role]) => ({ principalId: fromHex(who), role })),
    home: { logId: fromHex(c.checkable.home.logId), domainId: c.checkable.home.domainId }
  };
}
var CodecRefusal = class extends Error {
};
function decodePayload(raw) {
  const p = raw;
  if (p === null || typeof p !== "object" || !isHex(p.intent) || !Array.isArray(p.keys) || !p.keys.every((k) => isHex(k, 1952)) || ![p.statements, p.imports, p.evidence].every((xs) => xs === void 0 || Array.isArray(xs) && xs.every((x) => isHex(x))))
    throw new CodecRefusal();
  try {
    const intent = decodeTransitionIntent(fromHex(p.intent));
    const keys = p.keys.map(fromHex);
    const statements = (p.statements ?? []).map((a) => decodeSignedStatement(fromHex(a)));
    const imports = (p.imports ?? []).map((x) => decodeLedgerImport(fromHex(x)));
    const evidence = (p.evidence ?? []).map(fromHex);
    if (evidence.some((x) => x.length > MAX_PART_BYTES)) throw new CodecRefusal();
    return { intent, keys, statements, imports, evidence };
  } catch (error) {
    if (error instanceof RangeError || error instanceof TypeError || error instanceof Error && /CBOR|CRL|codec/i.test(error.message))
      throw new CodecRefusal();
    throw error;
  }
}
function rolesOf(roles, { intent, statements, keys }, ctx) {
  if (!roles.length) return [];
  const byId = new Map(keys.map((k) => [toHex(principalId(k)), k]));
  const signers = new Map([intent.body.requiredSigners, ...statements.map((s) => s.core.signers)].flat().map((who) => [toHex(who), who]));
  return [...signers].sort(([a], [b]) => a < b ? -1 : 1).flatMap(([hex2, who]) => {
    const key = byId.get(hex2);
    return key ? roles.filter((role) => ctx.can(role, toHex(key))).map((role) => [who, utf8(role)]) : [];
  });
}
function createLedgerReducer(host) {
  return {
    reduce(state, tx, ctx) {
      const config = readConfig(ctx.config);
      if (tx.intent !== "transition") return { ok: false, code: "ledger:unknown_command", detail: String(tx.intent) };
      let decoded;
      try {
        decoded = decodePayload(tx.payload);
      } catch (error) {
        if (error instanceof CodecRefusal) return { ok: false, code: "codec:invalid_cbor" };
        throw error;
      }
      const ledger = new LedgerState(fromHex(config.logId), config.domainId, state, host.tables);
      const fact = { factId: fromHex(tx.factId), effectiveTimeMs: BigInt(tx.authorTimestampMs), effectId: (slot) => ctx.effectId(slot) };
      const runner = config.predicates === "wasm" ? crlViaInvokeJson(host.invokeJson, config.crl) : { runProgram: (p, c, _redeemer, limit) => runProgram(p, c, limit) };
      const batch = {
        ...fact,
        remainingStatementFuel: decimal(config.maxFuel),
        authority: {
          authorityCutMs: decimal(config.authorityCutMs),
          keys: decoded.keys,
          revokedPrincipals: new Set(config.revokedPrincipals),
          caps: rolesOf(config.roles, decoded, ctx),
          programs: config.programs,
          sources: decoded.imports.length ? readSources(config.sources) : []
        },
        statements: decoded.statements,
        imports: decoded.imports,
        findings: { evidence: decoded.evidence, holds: findingHolds({ verifySignature: host.verifySignature, interpreter: (crl) => toHex(crl) === config.crl.slice(-64) ? runner : null }) },
        verifySignature: host.verifySignature,
        wasmInterpreter: runner
      };
      if (config.checkable) {
        const step = decoded.evidence.length ? { ok: false, code: "finding:mismatch", stage: 2 } : runByRules(checkableRules(config), ledger, decoded, fact, { verifySignature: host.verifySignature, runner });
        return step.ok ? { ok: true, state: step.result.state.toJson() } : { ok: false, code: step.code, detail: "stage " + step.stage };
      }
      const result = executeTransition(ledger, decoded.intent, batch);
      if (!result.ok) return { ok: false, code: result.code, detail: "stage " + result.stage };
      return { ok: true, state: result.state.toJson() };
    },
    query(state, input) {
      const s = state;
      if (input === null || input === void 0) return s;
      const ledger = () => new LedgerState(new Uint8Array(32), "", s, host.tables);
      const bytes2 = (b) => b === void 0 ? null : toHex(b);
      const q = input;
      const arg = (name) => {
        const v = q.arguments?.[name];
        if (!isHex(v)) throw new TypeError("query:argument");
        return v;
      };
      switch (q.query) {
        // The effects program's source query: `{ id, topic, payload }` or null.
        case "intention":
          return ledger().intentions.get(arg("effectId")) ?? null;
        case "objects":
          return ledger().objects.keys();
        case "object":
          return bytes2(ledger().objects.bytes(arg("objectId")));
        case "programs":
          return ledger().programs.keys();
        case "definition":
          return bytes2(ledger().definitions.bytes(arg("resourceId")));
        case "grant":
          return bytes2(ledger().grants.bytes(arg("objectId")));
        // One balance (decimal), or all of a principal's by resource id
        case "balance":
          return (ledger().accounts.get(arg("principalId") + arg("resourceId"))?.balance ?? 0n).toString();
        case "balances": {
          const l = ledger(), who = arg("principalId");
          if (who.length !== 64) throw new TypeError("query:argument");
          return Object.fromEntries(l.accounts.keys(who).map((k) => [k.slice(64), l.accounts.get(k).balance.toString()]));
        }
        case "supply":
          return bytes2(ledger().supply.bytes(arg("resourceId")));
        case "receipt":
          return ledger().receipts.get(arg("planId")) ?? null;
        default:
          throw new TypeError("query:unknown");
      }
    }
  };
}

// packages/ledger-program/src/genesis.ts
function genesisState(genesis) {
  const state = new LedgerState(fixedBytes(genesis.logId), genesis.domainId, emptyState(), PENDING_ONLY);
  for (const p of genesis.programs ?? []) state.programs.set(toHex(programRef(p)[1]), p);
  for (const d of genesis.resources ?? []) {
    const id = toHex(d.resourceId);
    checkDescriptor(d);
    requireRule(!state.definitions.has(id), "resource:already_defined");
    requireRule(!d.policyPredicateRef || state.programs.has(toHex(d.policyPredicateRef[1])), "predicate:unknown_program");
    state.definitions.set(id, d);
    state.supply.set(id, { resourceId: d.resourceId, totalMinted: 0n, totalBurned: 0n, circulating: 0n });
  }
  function supplied(r) {
    const id = toHex(r.resourceId), s = state.supply.get(id), max = state.definitions.get(id).maxSupply;
    s.circulating = s.totalMinted = sum(s.circulating, quantity(r));
    requireRule(max === null || s.circulating <= max, "conservation:cap_exceeded");
    state.supply.set(id, s);
  }
  for (const { principalId: principalId2, resourceId: resourceId2, amount } of genesis.accounts ?? []) {
    const key = accountKey(fixedBytes(principalId2), fixedBytes(resourceId2)), entry2 = { resourceId: resourceId2, amount };
    requireRule(!state.accounts.has(key), "account:malformed");
    checkEntries([entry2], (id) => state.definitions.get(id));
    supplied(entry2);
    state.accounts.set(key, { balance: amount });
  }
  for (const o of genesis.objects ?? []) {
    const key = toHex(o.objectId), g = o.ownership;
    requireRule(o.domainId === genesis.domainId && !state.objects.has(key) && o.version === 0n && (g.kind !== "sharedByPredicate" || g.domainId === genesis.domainId) && (!o.capability || o.resources.length === 0) && o.resources.length <= MAX_OBJECT_RESOURCES, "object:invalid_genesis");
    if (g.kind === "ownedByPredicate" || g.kind === "sharedByPredicate") requireRule(state.programs.has(toHex(g.predicateRef[1])), "predicate:unknown_program");
    decodeLedgerCbor(o.datum, MAX_DATUM_BYTES);
    decodeVersionedObject(objectBytes(o));
    if (o.capability) {
      checkCapabilityShape(o.capability);
      requireRule(o.capability.lineage.length === 0, "object:invalid_genesis");
      state.grants.set(key, {
        limits: o.capability.limits,
        lineage: [],
        revoker: rootRevoker(o.capability.spec, (id) => state.definitions.get(toHex(id))),
        revoked: false,
        used: 0n,
        period: 0n,
        usedInPeriod: 0n
      });
    }
    checkEntries(o.resources, (id) => state.definitions.get(id));
    for (const r of o.resources) {
      supplied(r);
      if (isUnits(r)) for (const u of r.units) {
        requireRule(!state.units.has(unitKey(r.resourceId, u)), "conservation:unit_already_minted");
        state.units.set(unitKey(r.resourceId, u), { mintTxId: o.provenance.createdTxId });
      }
    }
    state.objects.set(key, o);
  }
  const pending = [...state.pendingEntries()].filter((e) => e[1] !== null).sort(([a], [b]) => a < b ? -1 : 1);
  return { ...emptyState(), pending: Object.fromEntries(pending) };
}
function isGenesisState(state, logId, domainId) {
  try {
    const { tables, pending = {}, ...rest } = state;
    if (tables !== EMPTY_TABLES_ROOT || Object.keys(rest).length !== 1) return false;
    const s = new LedgerState(logId, domainId, state, PENDING_ONLY);
    const all = (t) => t.keys().map((k) => t.get(k));
    const again = genesisState({
      logId,
      domainId,
      programs: all(s.programs),
      resources: all(s.definitions),
      objects: all(s.objects),
      accounts: s.accounts.keys().map((k) => ({ principalId: fromHex(k.slice(0, 64)), resourceId: fromHex(k.slice(64)), amount: s.accounts.get(k).balance }))
    }).pending;
    return Object.keys(pending).length === Object.keys(again).length && Object.entries(again).every(([k, v]) => pending[k] === v);
  } catch {
    return false;
  }
}
var PENDING_ONLY = {
  empty: () => EMPTY_TABLES_ROOT,
  get: () => null,
  mutate: () => {
    throw new TypeError("genesis tables are pending");
  },
  range: () => [],
  node: () => null
};

// packages/ledger-program/src/node-tables.ts
import {
  createEmptyProllyTreeSync as createEmptyProllyTreeSync2,
  getProllyEntrySync as getProllyEntrySync2,
  mutateProllyTreeSync as mutateProllyTreeSync2,
  rangeProllyEntriesSync
} from "@chronolog/peer-session";
import { ContentAddressedStore, MemoryBytesStore } from "@chronolog/peer-session/kernel";
var utf83 = (s) => new TextEncoder().encode(s);
var text3 = (b) => new TextDecoder("utf-8", { fatal: true }).decode(b);
var bare = (root) => root.startsWith("cas:sha256-") ? root.slice("cas:sha256-".length) : root;
var ref = (hash) => "cas:sha256-" + hash;
var TREE2 = { keyMode: "order-keyed", domain: TABLES_DOMAIN };
function prollyTablesBackend(cas = new ContentAddressedStore({ store: new MemoryBytesStore() })) {
  const onMissingCas = (hash) => {
    throw new MissingTableNode(hash);
  };
  return {
    cas,
    node: (hash) => cas.getSync(hash) ?? null,
    empty: () => ref(createEmptyProllyTreeSync2(cas, TREE2)),
    get(root, key) {
      const value = getProllyEntrySync2(cas, bare(root), utf83(key), { onMissingCas });
      return value === null ? null : text3(value);
    },
    mutate(root, ops) {
      return ref(mutateProllyTreeSync2(cas, bare(root), ops.map((op) => op.type === "set" ? { type: "set", key: utf83(op.key), value: utf83(op.value) } : { type: "delete", key: utf83(op.key) }), { onMissingCas }));
    },
    range(root, prefix) {
      const bounds = prefix === "" ? {} : {
        start: utf83(prefix),
        end: utf83(prefix.slice(0, -1) + String.fromCharCode(prefix.charCodeAt(prefix.length - 1) + 1))
      };
      return rangeProllyEntriesSync(cas, bare(root), { ...bounds, onMissingCas }).map((e) => ({ key: text3(e.key), value: text3(e.value) }));
    }
  };
}
function recording(cas) {
  const read = /* @__PURE__ */ new Map();
  const store = new Proxy(cas, {
    get(target, name) {
      if (name === "getSync") {
        return (hash, partition) => {
          const node = target.getSync(hash, partition);
          if (node !== null) read.set(hash, { bytes: new Uint8Array(node.bytes), links: node.links.map(fromHex) });
          return node;
        };
      }
      const value = Reflect.get(target, name, target);
      return typeof value === "function" ? value.bind(target) : value;
    }
  });
  return { store, read };
}
function recordReads(state, read) {
  const backend = state.backend;
  if (!(backend.cas instanceof ContentAddressedStore)) throw new TypeError("witness: the state is not over a prolly CAS");
  const { store, read: nodes } = recording(backend.cas);
  read(new LedgerState(state.logId, state.domainId, { format: LEDGER_STATE_FORMAT, tables: state.fork().tablesRoot() }, prollyTablesBackend(store)));
  return [...nodes.entries()].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0).map(([, node]) => node);
}

// packages/ledger-program/src/prove.ts
import { encodeProllyProof, proveProllyLookup } from "@chronolog/prolly";
async function proveRow(state, certified, row) {
  const { cas } = state.backend, { key, value } = rowEntry(row);
  const proof = await proveProllyLookup(cas, toHex(certified.attestation.domainStateRoot), utf8(key));
  if (proof.kind !== (value ? "inclusion" : "absence")) throw new Error(value ? "ROW_NOT_IN_STATE" : "ROW_IN_STATE");
  return { ...certified, row, proof: encodeProllyProof(proof) };
}
async function proveObject(state, certified, objectId) {
  const object = state.objects.get(toHex(objectId));
  if (!object) throw new Error("ROW_NOT_IN_STATE");
  return await proveRow(state, certified, { kind: "object", object });
}
async function proveBalance(state, certified, principalId2, resourceId2) {
  const held = state.accounts.get(accountKey(principalId2, resourceId2));
  if (!held) throw new Error("ROW_NOT_IN_STATE");
  return await proveRow(state, certified, { kind: "account", principalId: principalId2, resourceId: resourceId2, balance: held.balance });
}

// packages/ledger-program/src/history.ts
var stepLeaf = (s) => ({ ...s, input: stepInputHash(s.input) });
var History = class {
  constructor(rules, start, startMs, host, here) {
    this.rules = rules;
    this.startMs = startMs;
    this.host = host;
    this.here = here;
    ledgerStateRoot(start);
    this.states = [start];
  }
  rules;
  startMs;
  host;
  here;
  /** The state after each step; the first is the one before any. */
  states;
  steps = [];
  /** The latest time any of the first `n` steps had. */
  clock(n = this.steps.length) {
    return n === 0 ? this.startMs : this.steps[n - 1].clockMs;
  }
  get state() {
    return this.states.at(-1);
  }
  /** Run one more transaction; it is a step if the rules accept it. */
  add(t, fact) {
    const input = { ...fact, transaction: encodeTransaction(t) }, step = runStep(this.rules, this.state, input, this.here(), this.host);
    if (!step.ok) return step;
    this.steps.push({ input: encodeStepInput(input), after: step.root, clockMs: clockAfter(this.clock(), input) });
    this.states.push(step.result.state);
    return step.result;
  }
  /** That the steps from number `first` up to `end` lead where they do. */
  claim(first, end, throughMs) {
    return {
      rules: rulesHash(this.rules),
      from: ledgerStateRoot(this.states[first]),
      fromMs: this.clock(first),
      to: ledgerStateRoot(this.states[end]),
      toMs: this.clock(end),
      throughMs,
      count: BigInt(end - first),
      steps: stepsRoot(this.steps.slice(first, end).map(stepLeaf))
    };
  }
  /** The place of the state a claim starts from. */
  base(claim) {
    const first = this.states.findIndex((s) => equalBytes(ledgerStateRoot(s), claim.from));
    if (first < 0 || first + Number(claim.count) >= this.states.length) throw new TypeError("history: not from a state it holds");
    return first;
  }
  of(claim) {
    const first = this.base(claim);
    return this.steps.slice(first, first + Number(claim.count));
  }
  /** Answer a question about step `index`. */
  showStep(claim, index) {
    const steps = this.of(claim), leaves = steps.map(stepLeaf), step = steps[index], before = this.states[this.base(claim) + index];
    const nodes = recordReads(before, (tables) => {
      runStep(this.rules, tables, decodeStepInput(step.input), this.here(), this.host);
    });
    return { finding: { kind: "step", claim, index: BigInt(index) }, evidence: {
      kind: "step",
      rules: encodeLedgerRules(this.rules),
      ...step,
      path: stepPath(leaves, index),
      before: index === 0 ? null : { leaf: leaves[index - 1], path: stepPath(leaves, index - 1) },
      witness: encodeNodes(nodes)
    } };
  }
  showData(claim) {
    return { finding: { kind: "data", claim }, evidence: { kind: "data", steps: this.of(claim) } };
  }
  /** That the state a claim leads to refuses a transaction, since it was carried out or never could be. */
  showRefused(claim, t) {
    const transaction = encodeTransaction(t), input = transactionHash(transaction), at = this.states[this.base(claim) + Number(claim.count)];
    const fact = { effectiveTimeMs: claim.throughMs, factId: input, effectId: () => "00".repeat(32) };
    const nodes = recordReads(at, (tables) => {
      runHere(this.rules, tables, t, fact, this.here(), this.host);
    });
    return { finding: { kind: "refused", rules: claim.rules, root: claim.to, atMs: claim.throughMs, input }, evidence: { kind: "refused", rules: encodeLedgerRules(this.rules), transaction, witness: encodeNodes(nodes) } };
  }
};
function firstFalseStep(rules, start, claim, steps, here, host) {
  let state = start, clockMs = claim.fromMs;
  for (const [i, { input, after, clockMs: next }] of steps.entries()) {
    try {
      const s = decodeStepInput(input), step = isTimely(clockMs, s, claim) ? runStep(rules, state, s, here, host) : null;
      if (!step?.ok || !equalBytes(step.root, after) || next !== clockAfter(clockMs, s) || i === steps.length - 1 && (!equalBytes(after, claim.to) || next !== claim.toMs)) return i;
      state = step.result.state;
      clockMs = next;
    } catch (error) {
      if (!isMalformed(error)) throw error;
      return i;
    }
  }
  return null;
}

// packages/ledger-program/src/index.ts
setDefaultTablesBackend(prollyTablesBackend());

export {
  encodeCrlRequest,
  CRL_ARENA_EXHAUSTED,
  decodeCrlResponse,
  toRunResult,
  crlViaInvokeJson,
  Rejection,
  requireRule,
  guardCodec,
  sum,
  encode,
  contains,
  strictlySorted,
  sameRef,
  consumedKey,
  refKey,
  accountKey,
  isPayment,
  isGuarded,
  objectsByPrincipal,
  touchedAccounts,
  checkAccountShapes,
  settleAccounts,
  Grants,
  revokingObject,
  grantingObject,
  checkCapabilityShape,
  authorize,
  rootRevoker,
  checkCapabilityOutputs,
  checkDescriptor,
  checkEntries,
  unitKey,
  checkConservation,
  LEDGER_STATE_FORMAT,
  TABLES_DOMAIN,
  EMPTY_TABLES_ROOT,
  tableKey,
  importKey,
  MissingTableNode,
  setDefaultTablesBackend,
  defaultTablesBackend,
  LedgerTable,
  objectBytes,
  supplyBytes,
  descriptorBytes,
  receiptBytes,
  LedgerState,
  ledgerStateRoot,
  emptyState,
  rowEntry,
  checkImport,
  isMalformedTree,
  isConfigured,
  predicateContext,
  StateFault,
  MAX_OBJECT_RESOURCES,
  readObject,
  materializeOutputs,
  consumptionSlot,
  CONSUMED_TOPIC,
  executeTransition,
  encodeNodes,
  decodeNodes,
  tablesOver,
  witnessTables,
  STEP_SLACK_MS,
  CHECKABLE_BYTES,
  CHECKABLE_FUEL,
  runByRules,
  runHere,
  runStep,
  clockAfter,
  isTimely,
  isMalformed,
  findingHolds,
  LEDGER_PROGRAM_FORMAT,
  isHex,
  readConfig,
  readSources,
  checkableRules,
  createLedgerReducer,
  genesisState,
  isGenesisState,
  prollyTablesBackend,
  recordReads,
  proveRow,
  proveObject,
  proveBalance,
  stepLeaf,
  History,
  firstFalseStep
};
