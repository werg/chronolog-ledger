// packages/core/src/ids.ts
import { bytesToHex, concatBytes, hexToBytes, sha256Sync, utf8 } from "@chronolog/peer-session/canonical";
import { compareBytes, concatBytes as concatBytes2, equalBytes, utf8 as utf82 } from "@chronolog/peer-session/canonical";
var sha256 = (data) => sha256Sync(data);
var toHex = (a) => bytesToHex(a);
var fromHex = (hex) => hexToBytes(hex);
function fixedBytes(b, size = 32) {
  if (!(b instanceof Uint8Array) || b.length !== size) throw new RangeError(`expected ${size} bytes`);
  return b;
}
function uint32be(n) {
  if (!Number.isInteger(n) || n < 0 || n > 4294967295) throw new RangeError("u32");
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n);
  return b;
}
function encodeUtf8LenPrefixed(s) {
  const bytes3 = utf8(s);
  return concatBytes(uint32be(bytes3.length), bytes3);
}
var tags = Object.freeze({
  executionFrontier: "chronolog/execution-frontier/v1",
  inputFrontier: "chronolog/input-frontier/v1"
});
function hashDomain(key, payload) {
  if (!Object.hasOwn(tags, key)) throw new TypeError("unknown hash domain");
  return sha256(concatBytes(encodeUtf8LenPrefixed(tags[key]), Uint8Array.of(0), payload));
}
function prefixedHash(prefix, ...parts) {
  return sha256(concatBytes(utf8(prefix), ...parts));
}
var principalId = (key) => prefixedHash("chronolog/principal/v1", fixedBytes(key, 1952));
var resourceId = (log, domain, issuer, salt) => prefixedHash("chronolog-ledger/resource/v1", fixedBytes(log), encodeUtf8LenPrefixed(domain), fixedBytes(issuer), fixedBytes(salt));
var freshObjectId = (tx, index) => prefixedHash("chronolog-ledger/obj/v1", fixedBytes(tx), uint32be(index));
var sigPayload = (log, domain, tx) => prefixedHash("chronolog-ledger/tx-sig/v1", fixedBytes(log), encodeUtf8LenPrefixed(domain), fixedBytes(tx));
var effectId = (tx, index) => prefixedHash("chronolog-ledger/effect/v1", fixedBytes(tx), uint32be(index));
var effectPayloadDigest = (payload) => prefixedHash("chronolog-ledger/effect-payload/v1", payload);

// packages/core/src/u256.ts
var U256_MAX = (1n << 256n) - 1n;
var U64_MAX = (1n << 64n) - 1n;
function checkedUint(n, max2 = U64_MAX) {
  if (typeof n !== "bigint" || n < 0n || n > max2) throw new RangeError("unsigned integer out of range");
  return n;
}
var checkedU256 = (n) => checkedUint(n, U256_MAX);
var addU256 = (a, b) => checkedU256(checkedU256(a) + checkedU256(b));
var subU256 = (a, b) => checkedU256(checkedU256(a) - checkedU256(b));
function cmpU256(a, b) {
  return checkedU256(a) === checkedU256(b) ? 0 : a < b ? -1 : 1;
}
function u256ToBytes(n) {
  checkedU256(n);
  const bytes3 = new Uint8Array(32);
  for (let i = 31; i >= 0; i--, n >>= 8n) bytes3[i] = Number(n & 255n);
  return bytes3;
}
function bytesToU256(bytes3) {
  if (!(bytes3 instanceof Uint8Array) || bytes3.length !== 32) throw new RangeError("U256 requires 32 bytes");
  let n = 0n;
  for (const b of bytes3) n = n << 8n | BigInt(b);
  return n;
}

// packages/core/src/cbor.ts
import {
  assertCanonicalCbor,
  CanonicalError,
  DEFAULT_DECODE_LIMITS,
  encodeCanonicalCbor
} from "@chronolog/peer-session/canonical";
var MAX_CBOR_DEPTH = 32;
var MAX_CBOR_BYTES = 16 * 1024 * 1024;
var MAX_PART_BYTES = 1024 * 1024;
var uint = (value2) => ({ tag: "uint", value: checkedUint(value2) });
var bytes = (value2) => ({ tag: "bytes", value: value2 });
var text = (value2) => ({ tag: "text", value: value2 });
var bool = (value2) => ({ tag: "bool", value: value2 });
var nil = Object.freeze({ tag: "null" });
var array = (items) => ({ tag: "array", items });
var map = (entries) => ({ tag: "map", entries });
var record = (fields2) => map(Object.entries(fields2).map(([k, v]) => [text(k), v]));
function toCbor(value2, depth = 0) {
  if (depth > MAX_CBOR_DEPTH) throw new RangeError("CBOR depth");
  if (value2 === null) return nil;
  if (value2 instanceof Uint8Array) return bytes(value2);
  if (typeof value2 === "string") return text(value2);
  if (typeof value2 === "bigint") return uint(value2);
  if (typeof value2 === "boolean") return bool(value2);
  if (typeof value2 === "number" && Number.isSafeInteger(value2)) return uint(BigInt(value2));
  if (Array.isArray(value2)) return array(value2.map((x) => toCbor(x, depth + 1)));
  if (typeof value2 === "object" && (Object.getPrototypeOf(value2) === Object.prototype || Object.getPrototypeOf(value2) === null)) {
    return map(Object.entries(value2).map(([k, v]) => [text(k), toCbor(v, depth + 1)]));
  }
  throw new TypeError("unsupported ledger value");
}
function asRecord(v) {
  if (v.tag !== "map") throw new TypeError("expected map");
  const result = /* @__PURE__ */ Object.create(null);
  for (const [k, item] of v.entries) {
    if (k.tag !== "text" || Object.hasOwn(result, k.value)) throw new TypeError("invalid record field");
    result[k.value] = item;
  }
  return result;
}
function expectTag(v, tag) {
  if (v?.tag !== tag) throw new TypeError("expected " + tag);
  return v;
}
function limit(n) {
  if (!Number.isSafeInteger(n) || n < 0 || n > MAX_CBOR_BYTES) throw new RangeError("CBOR byte cap");
  return n;
}
function toCanonical(v, depth) {
  if (depth > MAX_CBOR_DEPTH) throw new RangeError("CBOR depth");
  switch (v?.tag) {
    case "uint":
      return checkedUint(v.value);
    case "bool":
      if (typeof v.value !== "boolean") throw new TypeError("CBOR bool");
      return v.value;
    case "null":
      return null;
    case "text":
      if (typeof v.value !== "string") throw new TypeError("CBOR text");
      return v.value;
    case "bytes":
      if (!(v.value instanceof Uint8Array)) throw new TypeError("CBOR bytes");
      return v.value;
    case "array":
      return v.items.map((item) => toCanonical(item, depth + 1));
    case "map": {
      const m = /* @__PURE__ */ new Map();
      for (const [k, item] of v.entries) {
        if (k.tag !== "text" || typeof k.value !== "string") throw new TypeError("unsupported CBOR map key");
        m.set(k.value, toCanonical(item, depth + 1));
      }
      return m;
    }
    default:
      throw new TypeError("unsupported CBOR tag");
  }
}
function fromCanonical(v, depth) {
  if (depth > MAX_CBOR_DEPTH) throw new RangeError("CBOR depth");
  if (v === null) return nil;
  if (typeof v === "boolean") return bool(v);
  if (typeof v === "bigint") {
    if (v < 0n || v > U64_MAX) throw new TypeError("unsupported CBOR encoding");
    return uint(v);
  }
  if (typeof v === "string") return text(v);
  if (v instanceof Uint8Array) return bytes(new Uint8Array(v));
  if (Array.isArray(v)) return array(v.map((item) => fromCanonical(item, depth + 1)));
  return map([...v].map(([k, item]) => {
    if (typeof k !== "string") throw new TypeError("unsupported CBOR map key");
    return [text(k), fromCanonical(item, depth + 1)];
  }));
}
var rethrow = (error) => {
  if (error instanceof CanonicalError) throw new TypeError(error.message);
  throw error;
};
function encodeLedgerCbor(value2, maxBytes = MAX_CBOR_BYTES) {
  const cap = limit(maxBytes);
  let out;
  try {
    out = encodeCanonicalCbor(toCanonical(value2, 0));
  } catch (error) {
    return rethrow(error);
  }
  if (out.length > cap) throw new RangeError("CBOR byte cap");
  return out;
}
function decodeLedgerCbor(input, maxBytes = MAX_CBOR_BYTES) {
  if (!(input instanceof Uint8Array) || input.length > limit(maxBytes)) throw new RangeError("CBOR byte cap");
  let value2;
  try {
    value2 = assertCanonicalCbor(input, { ...DEFAULT_DECODE_LIMITS, maxBytes: input.length, maxDepth: MAX_CBOR_DEPTH + 1, maxBignumBytes: 0 });
  } catch (error) {
    return rethrow(error);
  }
  return fromCanonical(value2, 0);
}

// packages/core/src/reader.ts
function checkIndex(index, max2 = 4294967295) {
  if (!Number.isInteger(index) || index < 0 || index > max2) throw new RangeError("invalid index");
  return index;
}
function fields(schema) {
  const keys = Object.keys(schema);
  return (value2) => {
    const r = asRecord(value2);
    if (Object.keys(r).length !== keys.length) throw new TypeError("unexpected field count");
    const result = {};
    for (const k of keys) {
      if (!Object.hasOwn(r, k)) throw new TypeError("missing field " + k);
      result[k] = schema[k](r[k]);
    }
    return result;
  };
}
function oneOf(...choices) {
  return (v) => {
    const name = str(v);
    if (!choices.includes(name)) throw new TypeError("unexpected tag");
    return name;
  };
}
function byKind(cases) {
  return (v) => {
    const kind = str(asRecord(v).kind);
    if (!Object.hasOwn(cases, kind)) throw new TypeError("unexpected kind");
    return cases[kind](v);
  };
}
var nullable = (read) => (v) => v.tag === "null" ? null : read(v);
var list = (read) => (v) => expectTag(v, "array").items.map(read);
var raw = (v) => expectTag(v, "bytes").value;
var digest = (v) => fixedBytes(raw(v));
var signature = (v) => fixedBytes(raw(v), 3309);
var amount = (v) => bytesToU256(raw(v));
var str = (v) => expectTag(v, "text").value;
var flag = (v) => expectTag(v, "bool").value;
var u64 = (v) => checkedUint(expectTag(v, "uint").value);
var indexUpTo = (max2) => (v) => checkIndex(Number(u64(v)), max2);
var u32 = indexUpTo(4294967295);
var canonical = (v) => {
  const data = raw(v);
  decodeLedgerCbor(data);
  return data;
};
var casRef = (v) => {
  const entries = expectTag(v, "array").items;
  if (entries.length !== 2 || str(entries[0]) !== "cas") throw new TypeError("invalid CasRef");
  return ["cas", digest(entries[1])];
};
var readValue = (v, read) => read(v instanceof Uint8Array ? decodeLedgerCbor(v) : v);
var readPart = (v, read) => read(v instanceof Uint8Array ? decodeLedgerCbor(v, MAX_PART_BYTES) : v);

// packages/core/src/transition.ts
var isUnits = (r) => "units" in r;
var quantity = (r) => isUnits(r) ? BigInt(r.units.length) : r.amount;
var MAX_DELEGATION_DEPTH = 8;
var MAX_SCOPE_BYTES = 64;
var wireAmount = (n) => u256ToBytes(n);
function wireRef(r) {
  return { objectId: fixedBytes(r.objectId), version: checkedUint(r.version) };
}
var wireIds = (ids) => ids.map((id) => fixedBytes(id));
var wireId = (id) => id && fixedBytes(id);
var wireTime = (t) => t === null ? null : checkedUint(t);
function wireCas(ref) {
  if (ref === null) return null;
  if (ref.length !== 2 || ref[0] !== "cas") throw new TypeError("CasRef");
  return ["cas", fixedBytes(ref[1])];
}
function wireEntry(r) {
  return isUnits(r) ? { resourceId: fixedBytes(r.resourceId), units: wireIds(r.units) } : { resourceId: fixedBytes(r.resourceId), amount: wireAmount(r.amount) };
}
function wireSpec(s) {
  switch (s.kind) {
    case "MintCap":
    case "BurnCap":
      return { kind: s.kind, resourceIds: wireIds(s.resourceIds) };
    case "SpendCap":
      return {
        kind: s.kind,
        grantor: fixedBytes(s.grantor),
        resourceIds: wireIds(s.resourceIds),
        allowedRecipients: s.allowedRecipients && wireIds(s.allowedRecipients)
      };
    case "ActCap":
      return {
        kind: s.kind,
        grantor: fixedBytes(s.grantor),
        scope: s.scope,
        targetObjectId: wireId(s.targetObjectId),
        boundDigest: wireId(s.boundDigest)
      };
  }
}
var wireLimit = (n) => n === null ? null : wireAmount(n);
var wireLimits = (l) => ({
  total: wireLimit(l.total),
  perTx: wireLimit(l.perTx),
  period: l.period && { lengthMs: checkedUint(l.period.lengthMs), amount: wireAmount(l.period.amount) }
});
function wireCapability(c) {
  return c && {
    spec: wireSpec(c.spec),
    limits: wireLimits(c.limits),
    temporalBound: {
      validFromMs: wireTime(c.temporalBound.validFromMs),
      expiresAtMs: wireTime(c.temporalBound.expiresAtMs),
      expiresAtAuthorityCutMs: wireTime(c.temporalBound.expiresAtAuthorityCutMs)
    },
    minAuthorityCutMs: checkedUint(c.minAuthorityCutMs),
    delegationDepth: checkIndex(c.delegationDepth, MAX_DELEGATION_DEPTH),
    lineage: wireIds(c.lineage)
  };
}
function wireOwnership(g) {
  switch (g.kind) {
    case "immutable":
      return { kind: g.kind };
    case "ownedByPrincipal":
      return { kind: g.kind, principalId: fixedBytes(g.principalId) };
    case "ownedByPredicate":
      return {
        kind: g.kind,
        predicateRef: wireCas(g.predicateRef),
        paramsDigest: fixedBytes(g.paramsDigest),
        checkOnInit: g.checkOnInit
      };
    case "sharedByPredicate":
      return {
        kind: g.kind,
        domainId: g.domainId,
        predicateRef: wireCas(g.predicateRef),
        paramsDigest: fixedBytes(g.paramsDigest)
      };
  }
}
var wireContent = (o) => ({
  ownership: wireOwnership(o.ownership),
  resources: o.resources.map(wireEntry),
  datum: o.datum,
  capability: wireCapability(o.capability)
});
function wireTarget(t) {
  return { kind: t.kind, index: checkIndex(t.index) };
}
function wireDescriptor(d) {
  return {
    ...d,
    resourceId: fixedBytes(d.resourceId),
    originLogId: fixedBytes(d.originLogId),
    issuerPrincipalId: fixedBytes(d.issuerPrincipalId),
    salt: fixedBytes(d.salt),
    displayDecimals: checkIndex(d.displayDecimals),
    maxSupply: d.maxSupply === null ? null : wireAmount(d.maxSupply),
    policyPredicateRef: wireCas(d.policyPredicateRef),
    metadataDigest: fixedBytes(d.metadataDigest)
  };
}
var encodeResourceDescriptor = (d) => toCbor(wireDescriptor(d));
var encodeSupplyRecord = (s) => toCbor({
  resourceId: fixedBytes(s.resourceId),
  totalMinted: wireAmount(s.totalMinted),
  totalBurned: wireAmount(s.totalBurned),
  circulating: wireAmount(s.circulating)
});
var encodeGrantRecord = (g) => toCbor({
  limits: wireLimits(g.limits),
  lineage: wireIds(g.lineage),
  revoker: fixedBytes(g.revoker),
  revoked: g.revoked,
  used: wireAmount(g.used),
  period: checkedUint(g.period),
  usedInPeriod: wireAmount(g.usedInPeriod)
});
var encodeAccountRecord = (a) => toCbor({ balance: wireAmount(a.balance) });
var encodeCapability = (c) => toCbor(wireCapability(c));
var encodeVersionedObject = (o) => toCbor({
  ...wireRef(o),
  domainId: o.domainId,
  ...wireContent(o),
  provenance: {
    originLogId: fixedBytes(o.provenance.originLogId),
    originDomainId: o.provenance.originDomainId,
    createdTxId: fixedBytes(o.provenance.createdTxId)
  }
});
function encodeIntentBody(b) {
  const lim = b.declaredBounds;
  return toCbor({
    logId: fixedBytes(b.logId),
    domainId: b.domainId,
    authorityCutMs: checkedUint(b.authorityCutMs),
    requiredSigners: wireIds(b.requiredSigners),
    consumedInputs: b.consumedInputs.map(wireRef),
    withdrawals: b.withdrawals.map((w) => ({ principalId: fixedBytes(w.principalId), resourceId: fixedBytes(w.resourceId), amount: wireAmount(w.amount) })),
    readOnlyRefs: b.readOnlyRefs.map((r) => r.kind === "object" ? { kind: r.kind, objectRef: wireRef(r.objectRef) } : r.kind === "statement" ? { kind: r.kind, digest: fixedBytes(r.digest) } : { kind: r.kind, importId: fixedBytes(r.importId), target: wireTarget(r.target) }),
    capabilityUses: b.capabilityUses.map(({ capRef, use }) => ({ capRef: wireRef(capRef), use: use.kind === "spend" ? { kind: use.kind, inputIndex: checkIndex(use.inputIndex), resourceId: fixedBytes(use.resourceId) } : use.kind === "withdraw" ? { kind: use.kind, withdrawalIndex: checkIndex(use.withdrawalIndex) } : { kind: use.kind, target: wireTarget(use.target), amount: wireAmount(use.amount) } })),
    revocations: wireIds(b.revocations),
    programs: b.programs,
    definitions: b.definitions.map(wireDescriptor),
    proposedOutputs: b.proposedOutputs.map((o) => ({
      ...wireContent(o),
      identity: o.identity.kind === "successor" ? { kind: "successor", inputIndex: checkIndex(o.identity.inputIndex) } : { kind: o.identity.kind },
      allocatedTo: o.allocatedTo === null ? null : checkIndex(o.allocatedTo)
    })),
    resourceDeltas: b.resourceDeltas.map((d) => ({
      entry: wireEntry(d.entry),
      direction: d.direction,
      authorizingCapRef: d.authorizingCapRef && wireRef(d.authorizingCapRef)
    })),
    redeemersByTarget: b.redeemersByTarget.map((r) => ({ target: wireTarget(r.target), redeemer: r.redeemer, fuelLimit: checkedUint(r.fuelLimit) })),
    declaredBounds: {
      maxFuel: checkedUint(lim.maxFuel),
      maxOutputs: checkIndex(lim.maxOutputs, 65535),
      maxDatumBytes: checkIndex(lim.maxDatumBytes),
      validFromMs: wireTime(lim.validFromMs),
      validUntilMs: wireTime(lim.validUntilMs)
    },
    commandId: wireId(b.commandId)
  });
}
var encodeTransitionIntent = (i) => record({ body: encodeIntentBody(i.body), signatures: array(i.signatures.map((s) => bytes(fixedBytes(s, 3309)))) });
var encodeStatementCore = (s) => toCbor({
  logId: fixedBytes(s.logId),
  domainId: s.domainId,
  authorityCutMs: checkedUint(s.authorityCutMs),
  typeId: fixedBytes(s.typeId),
  signers: wireIds(s.signers),
  payload: s.payload
});
var encodeSignedStatement = (s) => record({ core: encodeStatementCore(s.core), signatures: array(s.signatures.map((x) => bytes(fixedBytes(x, 3309)))) });
var OBJECT_PRINCIPAL = "chronolog-ledger/object-principal/v1";
var objectPrincipal = (objectId) => sha256(encodeLedgerCbor(record({ [OBJECT_PRINCIPAL]: bytes(fixedBytes(objectId)) })));
var txId = (body) => prefixedHash("chronolog-ledger/tx/v2", encodeLedgerCbor(encodeIntentBody(body)));
var planId = (body) => prefixedHash(
  "chronolog-ledger/plan/v1",
  encodeLedgerCbor(encodeIntentBody({ ...body, requiredSigners: [], readOnlyRefs: body.readOnlyRefs.filter((r) => r.kind !== "statement") }))
);
var statementType = (name) => prefixedHash("chronolog-ledger/statement-type/v1", encodeUtf8LenPrefixed(name));
var statementDigest = (core) => prefixedHash("chronolog-ledger/statement/v1", encodeLedgerCbor(encodeStatementCore(core)));
function requestKey(b) {
  return b.commandId === null ? null : prefixedHash(
    "chronolog-ledger/request/v1",
    fixedBytes(b.logId),
    encodeUtf8LenPrefixed(b.domainId),
    encodeLedgerCbor(array(b.requiredSigners.map(bytes))),
    fixedBytes(b.commandId)
  );
}
var readRef = fields({ objectId: digest, version: u64 });
var readEntry = (v) => v.tag === "map" && v.entries.some(([k]) => k.tag === "text" && k.value === "units") ? fields({ resourceId: digest, units: list(digest) })(v) : fields({ resourceId: digest, amount })(v);
var readOwnership = byKind({
  immutable: fields({ kind: oneOf("immutable") }),
  ownedByPrincipal: fields({ kind: oneOf("ownedByPrincipal"), principalId: digest }),
  ownedByPredicate: fields({ kind: oneOf("ownedByPredicate"), predicateRef: casRef, paramsDigest: digest, checkOnInit: flag }),
  sharedByPredicate: fields({ kind: oneOf("sharedByPredicate"), domainId: str, predicateRef: casRef, paramsDigest: digest })
});
var readSpec = byKind({
  MintCap: fields({ kind: oneOf("MintCap"), resourceIds: list(digest) }),
  BurnCap: fields({ kind: oneOf("BurnCap"), resourceIds: list(digest) }),
  SpendCap: fields({ kind: oneOf("SpendCap"), grantor: digest, resourceIds: list(digest), allowedRecipients: nullable(list(digest)) }),
  ActCap: fields({ kind: oneOf("ActCap"), grantor: digest, scope: str, targetObjectId: nullable(digest), boundDigest: nullable(digest) })
});
var readLimits = fields({
  total: nullable(amount),
  perTx: nullable(amount),
  period: nullable(fields({ lengthMs: u64, amount }))
});
var readCapability = fields({
  spec: readSpec,
  limits: readLimits,
  temporalBound: fields({ validFromMs: nullable(u64), expiresAtMs: nullable(u64), expiresAtAuthorityCutMs: nullable(u64) }),
  minAuthorityCutMs: u64,
  delegationDepth: indexUpTo(MAX_DELEGATION_DEPTH),
  lineage: list(digest)
});
var content = { ownership: readOwnership, resources: list(readEntry), datum: canonical, capability: nullable(readCapability) };
var readTarget = fields({ kind: oneOf("input", "output", "resourceDelta", "withdrawal", "grant", "revocation"), index: u32 });
var readDescriptor = fields({
  resourceId: digest,
  kind: oneOf("fungible", "non-fungible"),
  originLogId: digest,
  originDomainId: str,
  issuerPrincipalId: digest,
  salt: digest,
  displayDecimals: u32,
  supplyPolicy: oneOf("fixed", "capability-controlled", "capped", "predicate-controlled"),
  maxSupply: nullable(amount),
  policyPredicateRef: nullable(casRef),
  metadataDigest: digest
});
var readBody = fields({
  logId: digest,
  domainId: str,
  authorityCutMs: u64,
  commandId: nullable(digest),
  requiredSigners: list(digest),
  consumedInputs: list(readRef),
  withdrawals: list(fields({ principalId: digest, resourceId: digest, amount })),
  readOnlyRefs: list(byKind({
    object: fields({ kind: oneOf("object"), objectRef: readRef }),
    import: fields({ kind: oneOf("import"), importId: digest, target: readTarget }),
    statement: fields({ kind: oneOf("statement"), digest })
  })),
  capabilityUses: list(fields({ capRef: readRef, use: byKind({
    spend: fields({ kind: oneOf("spend"), inputIndex: u32, resourceId: digest }),
    act: fields({ kind: oneOf("act"), target: readTarget, amount }),
    withdraw: fields({ kind: oneOf("withdraw"), withdrawalIndex: u32 })
  }) })),
  revocations: list(digest),
  programs: list(canonical),
  definitions: list(readDescriptor),
  proposedOutputs: list(fields({ ...content, allocatedTo: nullable(u32), identity: byKind({
    fresh: fields({ kind: oneOf("fresh") }),
    successor: fields({ kind: oneOf("successor"), inputIndex: u32 }),
    account: fields({ kind: oneOf("account") })
  }) })),
  resourceDeltas: list(fields({ entry: readEntry, direction: oneOf("mint", "burn"), authorizingCapRef: nullable(readRef) })),
  redeemersByTarget: list(fields({ target: readTarget, redeemer: canonical, fuelLimit: u64 })),
  declaredBounds: fields({
    maxFuel: u64,
    maxDatumBytes: u32,
    maxOutputs: indexUpTo(65535),
    validFromMs: nullable(u64),
    validUntilMs: nullable(u64)
  })
});
var decodeIntentBody = (v) => readValue(v, readBody);
var decodeTransitionIntent = (v) => readPart(v, fields({ body: readBody, signatures: list(signature) }));
var decodeVersionedObject = (v) => readValue(v, fields({
  ...content,
  objectId: digest,
  version: u64,
  domainId: str,
  provenance: fields({ originLogId: digest, originDomainId: str, createdTxId: digest })
}));
var decodeSignedStatement = (v) => readPart(v, fields({
  core: fields({ logId: digest, domainId: str, authorityCutMs: u64, typeId: digest, signers: list(digest), payload: canonical }),
  signatures: list(signature)
}));
var decodeResourceDescriptor = (v) => readValue(v, readDescriptor);
var decodeSupplyRecord = (v) => readValue(v, fields({
  resourceId: digest,
  totalMinted: amount,
  totalBurned: amount,
  circulating: amount
}));
var decodeConsumedMarker = (v) => readValue(v, fields({ txId: digest, factId: digest, authorTimeMs: u64, object: digest }));
var decodeGrantRecord = (v) => readValue(v, fields({
  limits: readLimits,
  lineage: list(digest),
  revoker: digest,
  revoked: flag,
  used: amount,
  period: u64,
  usedInPeriod: amount
}));
var decodeAccountRecord = (v) => readValue(v, fields({ balance: amount }));
var decodeUnitMarker = (v) => readValue(v, fields({ mintTxId: digest }));

// packages/core/src/final-cut.ts
import {
  computeGenesisLogId,
  decodeKernelCbor,
  finalityCertificateRef,
  hexToBytes as hexToBytes2,
  parseCasRef,
  readFinalityCertificate,
  verifyFinalityCertificate
} from "@chronolog/peer-session";
var refBytes = (ref) => hexToBytes2(parseCasRef(ref));
function certificateRefBytes(certificate) {
  return refBytes(finalityCertificateRef(certificate));
}
function finalCutOf(f) {
  const c = f.certificate, sequence = c.cut.lane === "settled-sequence";
  if (f.orderingMode !== (sequence ? "settled-sequence" : "authored-crdt") || f.settledAtMs !== void 0 !== sequence) throw new TypeError("final-cut:lane");
  return {
    finalThroughMs: c.cut.lane === "authored-order" ? BigInt(c.cut.finalThroughMs) : f.settledAtMs,
    statementHash: certificateRefBytes(c),
    predecessorHash: c.start === null ? null : refBytes(c.start.verifierStateRoot),
    inputCommitment: refBytes(c.decided.accepted),
    factCount: BigInt(c.decided.count.accepted),
    authorityStatementHash: c.authority === null ? null : refBytes(c.authority)
  };
}
async function verifyFinalCuts(inputs, cas) {
  const out = /* @__PURE__ */ new Map();
  for (const f of inputs) {
    const ref = finalityCertificateRef(f.certificate);
    if (out.has(ref)) continue;
    const verdict = await verifyFinalityCertificate(f.certificate, cas);
    const genesis = await cas.get(parseCasRef(f.certificate.genesis), "any");
    if (genesis === null) throw new Error("FINALITY_CERTIFICATE_INVALID:missing-genesis");
    const logId = hexToBytes2(computeGenesisLogId(decodeKernelCbor(genesis.bytes)));
    let authorityCutMs = null;
    if (f.certificate.authority !== null) {
      const cut = (await readFinalityCertificate(cas, f.certificate.authority)).cut;
      if (cut.lane !== "authored-order") throw new Error("FINALITY_CERTIFICATE_UNSUPPORTED:settled-sequence");
      authorityCutMs = BigInt(cut.finalThroughMs);
    }
    out.set(ref, { logId, domainId: f.certificate.domain, verdict, throughMs: await cutTime(f.certificate, cas), authorityCutMs });
  }
  return out;
}
async function cutTime({ cut, evidence }, cas) {
  if (cut.lane === "authored-order") return BigInt(cut.finalThroughMs);
  for (const ref of [...evidence].reverse()) {
    const node = await cas.get(parseCasRef(ref), "any");
    const batch = node && decodeKernelCbor(node.bytes).batch;
    if (batch?.height === cut.height) return BigInt(batch.atMs);
  }
  throw new Error("FINALITY_CERTIFICATE_INVALID:missing-evidence");
}

// packages/core/src/types.ts
var HostFaultError = class extends Error {
  constructor(message, options) {
    super(message, options);
    this.name = "HostFaultError";
  }
};
function encodeExecutionFrontier(e) {
  return toCbor([fixedBytes(e.inputFrontierHash), fixedBytes(e.domainStateRoot), checkedUint(e.statementFuelUsed)]);
}
function encodeInputFrontier(f) {
  fixedBytes(f.logId);
  checkedUint(f.authorityLink.authorityCutMs);
  fixedBytes(f.authorityLink.authorityRoot);
  if (f.kind === "final-cut") {
    if (f.contractHash !== null) fixedBytes(f.contractHash);
    return toCbor([
      "final-cut",
      f.logId,
      f.domainId,
      f.orderingMode,
      f.contractHash,
      certificateRefBytes(f.certificate),
      { authorityCutMs: f.authorityLink.authorityCutMs, authorityRoot: f.authorityLink.authorityRoot },
      f.dependencies,
      f.closedEnvironment
    ]);
  }
  fixedBytes(f.inputCommitment);
  checkedUint(f.factCount);
  fixedBytes(f.authorityLink.authorityStatementHash);
  return toCbor(f);
}
var executionFrontierHash = (e) => hashDomain("executionFrontier", encodeLedgerCbor(encodeExecutionFrontier(e)));
var inputFrontierHash = (f) => hashDomain("inputFrontier", encodeLedgerCbor(encodeInputFrontier(f)));
var exportPayloadDigest = (p) => prefixedHash("chronolog-ledger/export-payload/v1", encodeLedgerCbor(p));
var exportId = (c) => prefixedHash("chronolog-ledger/export-core/v1", encodeLedgerCbor(toCbor(c)));
var COMMITTEE = "chronolog-ledger/committee/v2";
var MAX_COMMITTEE = 58;
var committeeConfigHash = (c) => sha256(encodeLedgerCbor(toCbor({ [COMMITTEE]: c.members.map((m) => ({ id: m.principalId, weight: m.weight })) })));
var settlementCommitPreimage = (s) => prefixedHash("chronolog-ledger/qc-commit/v2", encodeLedgerCbor(toCbor(s)));
var executionAttestationPreimage = (s) => prefixedHash("chronolog-ledger/qc-exec/v2", encodeLedgerCbor(toCbor(s)));

// packages/core/src/local-claim.ts
var verified = /* @__PURE__ */ new WeakMap();
var isVerifiedClaim = (v) => typeof v === "object" && v !== null && verified.has(v);
function localHandle(c) {
  const snapshot = structuredClone(c);
  const handle = {};
  for (const key of Object.keys(snapshot)) {
    Object.defineProperty(handle, key, { enumerable: true, get: () => structuredClone(snapshot[key]) });
  }
  Object.freeze(handle);
  verified.set(handle, snapshot);
  return handle;
}
function claimSnapshot(handle) {
  return verified.get(handle);
}

// packages/core/src/evidence.ts
import { finalityCertificateRef as finalityCertificateRef2, verifyProllyProof } from "@chronolog/peer-session";
import { verifyMLDSA65Sync as chronologVerifyMLDSA65Sync } from "@chronolog/peer-session/kernel";
import { installMLDSA65Module, mldsa65PublicKeyFromSeedSync, signMLDSA65Sync } from "@chronolog/peer-session";
var verifyMLDSA65Sync = (pk, message, sig) => chronologVerifyMLDSA65Sync(pk, message, sig);
var fail = (code) => ({ ok: false, code });
function validateCommitteeConfig(committee) {
  const members2 = committee.members;
  if (!Array.isArray(members2) || !members2.length || Object.keys(committee).length !== 1) return fail("qc:invalid_config");
  if (members2.length > MAX_COMMITTEE) return fail("qc:too_many_members");
  let totalWeight = 0n;
  for (const [i, m] of members2.entries()) {
    if (!m || Object.keys(m).length !== 3 || !(m.pubKey instanceof Uint8Array) || m.pubKey.length !== 1952 || !(m.principalId instanceof Uint8Array) || !equalBytes(principalId(m.pubKey), m.principalId) || i > 0 && compareBytes(members2[i - 1].principalId, m.principalId) >= 0 || typeof m.weight !== "bigint" || m.weight <= 0n || m.weight > U64_MAX) return fail("qc:invalid_config");
    totalWeight += m.weight;
    if (totalWeight > U64_MAX) return fail("qc:weight_overflow");
  }
  return { ok: true, totalWeight };
}
function verifySettlementQC(s, qc, committee, ctx) {
  const validated = validateCommitteeConfig(committee);
  if (!validated.ok) return validated;
  if (qc.format !== "chronolog-settlement-qc/v1") return fail("qc:invalid_config");
  const { members: members2 } = committee, { totalWeight } = validated;
  let signedWeight = 0n;
  const indices = [];
  for (const [i, m] of members2.entries()) {
    if ((qc.signerBitmap[i >> 3] ?? 0) & 1 << (i & 7)) {
      indices.push(i);
      signedWeight += m.weight;
    }
  }
  const config = committeeConfigHash(committee);
  const exec = "executedThroughMs" in s;
  if ("signerBitmap" in s || qc.qcKind !== (exec ? "execution" : "commit") || !equalBytes(s.logId, ctx.logId) || s.domainId !== ctx.domainId || !equalBytes(s.contractHash, ctx.contractHash) || (exec ? s.executedThroughMs : s.finalThroughMs) !== ctx.throughMs || !equalBytes(qc.committeeConfigHash, config) || !equalBytes(s.committeeConfigHash, config)) return fail("qc:context_mismatch");
  if (qc.signerBitmap.length !== Math.ceil(members2.length / 8)) return fail("qc:bitmap_length");
  const tail = members2.length % 8;
  if (tail && qc.signerBitmap.at(-1) >>> tail) return fail("qc:nonzero_bitmap_padding");
  if (indices.length !== qc.signatures.length) return fail("qc:sig_count_mismatch");
  if (qc.signatures.some((sig) => sig.length !== 3309)) return fail("qc:invalid_sig_length");
  if (signedWeight * 3n <= totalWeight * 2n) return fail("qc:insufficient_weight");
  let preimage;
  try {
    for (const v of Object.values(s)) {
      if (v instanceof Uint8Array) fixedBytes(v);
      else if (typeof v === "bigint") checkedUint(v);
    }
    preimage = exec ? executionAttestationPreimage(s) : settlementCommitPreimage(s);
  } catch {
    return fail("qc:context_mismatch");
  }
  const verify = ctx.verifySignature ?? verifyMLDSA65Sync;
  for (const [k, i] of indices.entries()) {
    if (!verify(members2[i].pubKey, preimage, qc.signatures[k])) return fail("qc:invalid_signature");
  }
  return { ok: true, signedWeight, totalWeight, indices };
}
function settlementQC(committee, qcKind, sign) {
  fits(committee.members);
  const signerBitmap = new Uint8Array(Math.ceil(committee.members.length / 8)), signatures = [];
  committee.members.forEach((m, i) => {
    const signature2 = sign(m);
    if (!signature2) return;
    signerBitmap[i >> 3] |= 1 << (i & 7);
    signatures.push(fixedBytes(signature2, 3309));
  });
  return { format: "chronolog-settlement-qc/v1", qcKind, committeeConfigHash: committeeConfigHash(committee), signerBitmap, signatures };
}
function fits(members2) {
  if (members2.length > MAX_COMMITTEE) throw new RangeError(`committee: ${members2.length} members, but one of more than ${MAX_COMMITTEE} could never hand over to another`);
}
function committeeOf(members2) {
  fits(members2);
  return { members: members2.map((m) => ({ pubKey: m.publicKey, principalId: principalId(m.publicKey), weight: m.weight ?? 1n })).sort((a, b) => compareBytes(a.principalId, b.principalId)) };
}
var encoded = (v) => encodeLedgerCbor(toCbor(v));
var same = (a, b) => equalBytes(encoded(a), encoded(b));
function computationBinding(b) {
  if (!b.execution) throw new TypeError("claim:execution_unverified");
  const { logId, domainId, contractHash, programHash, configHash, stateOrValueRef } = b.subject;
  return {
    logId,
    domainId,
    contractHash,
    programHash,
    configHash,
    inputFrontierHash: inputFrontierHash(b.coverage),
    executionFrontierHash: executionFrontierHash(b.execution),
    claimedOutputDigest: stateOrValueRef.claimedOutputDigest,
    dependencyCommitmentsDigest: sha256(encoded(b.dependencyCommitments))
  };
}
function integrity(c, ctx, root) {
  const { bundle: b, verifiedOrdering: o } = c;
  const { subject: s, coverage: f, execution: e } = b;
  if (b.schema !== "chronolog-claim-bundle/v1-draft" || !equalBytes(s.logId, f.logId) || s.domainId !== f.domainId)
    return "SUBJECT_COVERAGE_MISMATCH";
  if (s.authorityCutMs !== f.authorityLink.authorityCutMs || !equalBytes(s.authorityRoot, f.authorityLink.authorityRoot))
    return "AUTHORITY_CUT_MISMATCH";
  let cut = null;
  if (f.kind === "final-cut") {
    try {
      cut = finalCutOf(f);
    } catch {
      return "ORDERING_MISMATCH";
    }
  }
  if (f.orderingMode !== o.mode || f.kind === "final-cut" && !same(s.contractHash, f.contractHash)) return "ORDERING_MISMATCH";
  if (!equalBytes(inputFrontierHash(f), c.inputFrontierHash) || e && !equalBytes(e.inputFrontierHash, c.inputFrontierHash))
    return "EXECUTION_INPUT_MISMATCH";
  if (!same(e ? executionFrontierHash(e) : null, c.executionFrontierHash) || e && !equalBytes(s.stateOrValueRef.domainStateRoot, e.domainStateRoot)) return "SUBJECT_EXECUTION_MISMATCH";
  const expected = root ? ctx.expectedSubject : {};
  if (expected.logId && !equalBytes(expected.logId, s.logId)) return "UNRECOGNIZED_LOG_ID";
  if (expected.domainId !== void 0 && expected.domainId !== s.domainId) return "UNRECOGNIZED_DOMAIN_ID";
  if (expected.contractHash && !same(expected.contractHash, s.contractHash)) return "UNRECOGNIZED_CONTRACT_HASH";
  if (expected.programHash && !same(expected.programHash, s.programHash)) return "UNRECOGNIZED_PROGRAM_HASH";
  if (expected.configHash && !same(expected.configHash, s.configHash)) return "UNRECOGNIZED_CONFIG_HASH";
  if (c.contradicted) return "COMPUTATION_CONTRADICTED";
  if (f.closedEnvironment !== o.closedEnvironment || o.authorityCutMs !== s.authorityCutMs || !equalBytes(o.authorityRoot, s.authorityRoot) || !same(o.contractHash, s.contractHash) || cut && (o.throughMs !== cut.finalThroughMs || !same(o.statementHash, cut.statementHash)))
    return "ORDERING_MISMATCH";
  if (b.dependencyCommitments.length !== b.requiredDependencies.length || new Set(b.requiredDependencies.map((x) => x.slotId)).size !== b.requiredDependencies.length || b.requiredDependencies.some((slot, i) => !equalBytes(slot.commitment, b.dependencyCommitments[i])))
    return "DEPENDENCY_COMMITMENT_MISMATCH";
  for (const fact of c.computationFacts) {
    if (!e || !same(fact.binding, computationBinding(b))) return "CORROBORATION_BINDING_MISMATCH";
  }
  return void 0;
}
var accepted = { status: "accepted", unmetObligations: [] };
function issue(code, path = "$", status = "rejected") {
  return { status, unmetObligations: [{ code, severity: status, path, detail: code }] };
}
function combine(results, any) {
  if (any && !results.length) return issue("EMPTY_DISJUNCTION");
  if (any && results.some((v) => v.status === "accepted")) return accepted;
  const pending = results.some((v) => v.status === "pending");
  const rejected = results.some((v) => v.status === "rejected");
  if (!pending && !rejected) return accepted;
  return {
    status: pending && (any || !rejected) ? "pending" : "rejected",
    unmetObligations: results.flatMap((v) => v.unmetObligations)
  };
}
function matchesComputation(p, fact, ctx) {
  if (!p.allowed.includes(fact.kind) || p.requireGenesisReplay && (fact.kind !== "local-replay" || fact.replayBasis !== "genesis")) return false;
  if (fact.kind === "committee-attested") {
    const [n, d] = p.minCommitteeFraction ?? [0n, 1n];
    return d > 0n && fact.totalWeight > 0n && fact.attestedWeight <= fact.totalWeight && fact.attestedWeight * d >= fact.totalWeight * n;
  }
  if (fact.kind === "validity-proven") {
    const desc = ctx.trustAnchors.qualifiedProofBackends.get(fact.backendId);
    return !!desc && desc.backendId === fact.backendId && desc.soundnessModel === fact.soundnessModel && desc.securityProfile === fact.securityProfile && equalBytes(desc.relationId, fact.relationId) && equalBytes(desc.verifierDigest, fact.verifierDigest) && equalBytes(desc.imageDigest, fact.imageDigest) && (!p.allowedBackends || p.allowedBackends.includes(fact.backendId)) && (!p.allowedSoundness || p.allowedSoundness.includes(fact.soundnessModel));
  }
  if (fact.kind === "challenged") {
    if (fact.status === "slashed" || fact.status === "disputed") return false;
    return !p.requireUncontestedChallenge || fact.status === "uncontested-expired" && ("committedTimeMs" in ctx ? ctx.committedTimeMs : ctx.verifierClockMs) >= fact.challengeWindowEndsMs;
  }
  return true;
}
function evaluate(rootPolicy, claim, ctx, local) {
  if (!Number.isSafeInteger(ctx.maxDependencyDepth) || ctx.maxDependencyDepth < 1) return issue("INVALID_POLICY_DEPTH");
  let remaining = 4096;
  const now = local ? ctx.verifierClockMs : ctx.committedTimeMs;
  function visit(p, c, depth, path, level, entry) {
    const reject = (code) => issue(code, path);
    const wait = (code) => issue(code, path, "pending");
    if (--remaining < 0 || level > 64) return reject("POLICY_LIMIT_EXCEEDED");
    if (entry) {
      const problem = integrity(c, ctx, level === 0);
      if (problem) return reject(problem);
    }
    const s = c.bundle.subject, o = c.verifiedOrdering;
    const observations = local ? c.localObservations : void 0;
    const halted = o.halted || observations?.localHalt != null;
    if (halted && !(p.kind === "requireOrdering" && p.allowHalted) && !(p.kind === "anyOf" && p.policies.length)) return reject("ORDERING_HALTED");
    switch (p.kind) {
      case "allOf":
      case "anyOf":
        return combine(p.policies.map((child, i) => visit(child, c, depth, path + "." + i, level + 1, false)), p.kind === "anyOf");
      case "requireSubject":
        if (p.logIds && !p.logIds.some((x) => equalBytes(x, s.logId))) return reject("UNRECOGNIZED_LOG_ID");
        if (p.domainIds && !p.domainIds.includes(s.domainId)) return reject("UNRECOGNIZED_DOMAIN_ID");
        if (p.contractHashes && !p.contractHashes.some((x) => same(x, s.contractHash))) return reject("UNRECOGNIZED_CONTRACT_HASH");
        if (p.programHashes && !p.programHashes.some((x) => equalBytes(x, s.programHash))) return reject("UNRECOGNIZED_PROGRAM_HASH");
        if (p.configHashes && !p.configHashes.some((x) => equalBytes(x, s.configHash))) return reject("UNRECOGNIZED_CONFIG_HASH");
        return p.requireBindingSealed && !s.bindingSealed ? reject("BINDING_UNSEALED") : accepted;
      case "requireOrdering": {
        if (p.allowedModes && !p.allowedModes.includes(o.mode)) return reject("ORDERING_MODE_MISMATCH");
        if (p.allowedFaultModels && !p.allowedFaultModels.includes(o.faultModel.kind)) return reject("FAULT_MODEL_MISMATCH");
        if (p.minAnchorQuorum !== void 0 && (o.faultModel.kind !== "anchor-quorum" || o.faultModel.quorumWeight < p.minAnchorQuorum)) return reject("FAULT_MODEL_MISMATCH");
        if (p.requireClosedEnvironment && !o.closedEnvironment) return reject("OPEN_ENVIRONMENT");
        const ranks = { provisional: 0, membership: 1, prefix: 2 };
        return p.minStability && ranks[o.stability] < ranks[p.minStability] ? wait("STABILITY_INSUFFICIENT") : accepted;
      }
      case "requireComputation":
        if ([...c.computationFacts].some((f) => matchesComputation(p, f, ctx))) return accepted;
        if (p.allowed.includes("validity-proven") && [...c.computationFacts].some((f) => f.kind === "validity-proven" && p.allowedSoundness && !p.allowedSoundness.includes(f.soundnessModel)))
          return reject("PROOF_SOUNDNESS_INSUFFICIENT");
        return !c.computationFacts.size || [...c.computationFacts].some((f) => f.kind === "challenged" && f.status === "challenge-window-open") ? wait("COMPUTATION_PENDING") : reject("COMPUTATION_DISALLOWED");
      case "requireDisclosure":
        return p.allowed.includes(c.verifiedDisclosure.kind) ? accepted : reject("DISCLOSURE_DISALLOWED");
      case "requireAvailability":
      case "requirePortableAvailability": {
        if (!local && p.kind === "requireAvailability") return reject("LOCAL_CLAUSE_FORBIDDEN");
        const facts = observations?.availabilityFacts ?? c.portableAvailabilityFacts;
        const allowed = p.allowed;
        for (const a of facts) {
          if (!allowed.includes(a.kind)) continue;
          if (a.kind === "externally-retained" && a.mechanism.subtype === "committee-retained") {
            const m = a.mechanism;
            if (m.retainedWeight < m.requiredWeight || m.retentionExpiresAtMs !== null && m.retentionExpiresAtMs <= now + (p.minRetentionLeadMs ?? 0n)) continue;
          }
          return accepted;
        }
        return wait("AVAILABILITY_INSUFFICIENT");
      }
      case "requireFreshWithin": {
        if (!local || !observations) return reject("LOCAL_CLAUSE_FORBIDDEN");
        const f = observations.freshness;
        if (f.freshnessSource === "local-verification-only" || f.frontierObservedAtMs === null || p.allowedFreshnessSources && !p.allowedFreshnessSources.includes(f.freshnessSource)) return wait("FRESHNESS_UNOBSERVED");
        if (now - f.frontierObservedAtMs > p.maxAgeMs) return wait("FRESHNESS_EXPIRED");
        if (p.maxCutLagMs !== void 0 && f.observedThroughMs !== null && o.throughMs !== null && f.observedThroughMs - o.throughMs > p.maxCutLagMs) return wait("CUT_LAG_EXCEEDED");
        const barrier = ctx.activeReadBarrier;
        if (p.requireReadBarrier && (!barrier || !f.readBarrier || f.readBarrier.kind !== barrier.kind || !equalBytes(f.readBarrier.barrierId, barrier.barrierId) || f.readBarrier.satisfiedAtMs < barrier.issuedAtMs || barrier.minRequiredThroughMs !== void 0 && (o.throughMs === null || o.throughMs < barrier.minRequiredThroughMs))) return wait("READ_BARRIER_STALE");
        return accepted;
      }
      case "requireDependenciesSatisfy": {
        const slots = c.bundle.requiredDependencies;
        if (p.requireAuthoritySlot !== false && s.domainId !== "authority" && !slots.some((x) => x.relation === "authority"))
          return reject("AUTHORITY_DEPENDENCY_OMITTED");
        const results = [];
        for (const slot of slots) {
          if (!slot.required && !p.includeOptional || p.relations && !p.relations.includes(slot.relation)) continue;
          const dep = c.verifiedDependencies.get(slot.slotId);
          if (!dep || !same(dep.slot, slot)) return reject("DEPENDENCY_REQUIRED_OMITTED");
          if (dep.status !== "verified" || !dep.claim) {
            results.push(wait(dep.status === "reconciling" ? "DEPENDENCY_RECONCILING" : "DEPENDENCY_MISSING"));
            continue;
          }
          const sub = dep.claim.bundle.subject;
          if (!equalBytes(sub.logId, slot.expectedLogId) || sub.domainId !== slot.expectedDomainId) return reject("DEPENDENCY_SUBJECT_MISMATCH");
          const next = p.target.kind === "self" ? Math.min(depth - 1, p.target.maxDepth) : depth - 1;
          if (next < 0 || !Number.isSafeInteger(next)) return reject("DEPENDENCY_DEPTH_EXCEEDED");
          results.push(visit(p.target.kind === "self" ? rootPolicy : p.target.policy, dep.claim, next, path + "." + slot.slotId, level + 1, true));
        }
        return combine(results, false);
      }
      default:
        return reject("UNKNOWN_POLICY");
    }
  }
  return visit(rootPolicy, claim, ctx.maxDependencyDepth, "$", 0, true);
}
function evaluateLocalAcceptancePolicy(p, claim, ctx) {
  const c = claimSnapshot(claim);
  return c ? evaluate(p, c, ctx, true) : issue("CLAIM_EVIDENCE_UNVERIFIED");
}
function evaluateClosedAdmissionPolicy(p, claim, ctx) {
  if ("localObservations" in claim || "verifierClockMs" in ctx) return issue("LOCAL_CLAUSE_FORBIDDEN");
  const stack = [p];
  let budget = 4096;
  while (stack.length) {
    if (--budget < 0) return issue("POLICY_LIMIT_EXCEEDED");
    const node = stack.pop();
    if (node.kind === "requireAvailability" || node.kind === "requireFreshWithin") return issue("LOCAL_CLAUSE_FORBIDDEN");
    if (node.kind === "allOf" || node.kind === "anyOf") {
      if (node.policies.length > budget) return issue("POLICY_LIMIT_EXCEEDED");
      stack.push(...node.policies);
    } else if (node.kind === "requireDependenciesSatisfy" && node.target.kind === "policy") stack.push(node.target.policy);
  }
  return evaluate(p, claim, ctx, false);
}
var ordered = {
  kind: "requireOrdering",
  allowedFaultModels: ["anchor-quorum", "bft-qc"],
  minStability: "prefix",
  requireClosedEnvironment: true
};
var deps = { kind: "requireDependenciesSatisfy", target: { kind: "self", maxDepth: 8 } };
var portable = { kind: "requirePortableAvailability", allowed: ["claim-witness-complete", "externally-retained"] };
var independent = { kind: "requireComputation", allowed: ["local-replay", "validity-proven"], allowedSoundness: ["transparent-pq-128"] };
var continuation = { kind: "requireAvailability", allowed: ["history-complete", "continuation-complete"] };
var draftComputation = { kind: "requireComputation", allowed: ["local-replay", "checkpoint-trusted"] };
var POLICY_DRAFT_LOCAL = { kind: "allOf", policies: [
  draftComputation,
  { kind: "requireAvailability", allowed: ["history-complete", "continuation-complete", "claim-witness-complete"] }
] };
var POLICY_COLLAB_CONVERGED = { kind: "allOf", policies: [draftComputation, continuation, deps] };
var POLICY_FINAL_CHECKPOINT_TRUSTED = { kind: "allOf", policies: [
  ordered,
  {
    kind: "requireComputation",
    allowed: ["local-replay", "validity-proven", "checkpoint-trusted"],
    allowedSoundness: ["transparent-pq-128"]
  },
  continuation,
  deps
] };
var POLICY_FINAL_PREFIX = { kind: "allOf", policies: [
  ordered,
  { kind: "anyOf", policies: [
    { kind: "requireComputation", allowed: ["local-replay"] },
    { kind: "allOf", policies: [
      { kind: "requireComputation", allowed: ["validity-proven"], allowedSoundness: ["transparent-pq-128"] },
      { kind: "requirePortableAvailability", allowed: ["claim-witness-complete"] },
      { kind: "requirePortableAvailability", allowed: ["externally-retained"] }
    ] }
  ] },
  deps
] };
var POLICY_COMMITTEE_ATTESTED = { kind: "allOf", policies: [
  ordered,
  {
    kind: "requireComputation",
    allowed: ["committee-attested", "local-replay", "validity-proven"],
    allowedSoundness: ["transparent-pq-128"],
    minCommitteeFraction: [2n, 3n]
  },
  portable,
  deps
] };
var POLICY_FOREIGN_EXPORT = { kind: "allOf", policies: [
  { kind: "requireSubject", requireBindingSealed: true },
  ordered,
  independent,
  portable,
  deps
] };
var POLICY_PARANOID_REPLAY = { kind: "allOf", policies: [
  { kind: "requireComputation", allowed: ["local-replay"], requireGenesisReplay: true },
  { kind: "requireAvailability", allowed: ["history-complete"] },
  deps
] };
var POLICY_SETTLED_EFFECT = { kind: "allOf", policies: [
  ordered,
  { kind: "requireComputation", allowed: ["local-replay", "checkpoint-trusted", "validity-proven"] },
  continuation,
  deps
] };
function freezePolicy(value2) {
  for (const child of Object.values(value2)) {
    if (child && typeof child === "object" && !Object.isFrozen(child)) freezePolicy(child);
  }
  Object.freeze(value2);
}
for (const preset of [
  POLICY_DRAFT_LOCAL,
  POLICY_COLLAB_CONVERGED,
  POLICY_FINAL_CHECKPOINT_TRUSTED,
  POLICY_FINAL_PREFIX,
  POLICY_COMMITTEE_ATTESTED,
  POLICY_FOREIGN_EXPORT,
  POLICY_PARANOID_REPLAY,
  POLICY_SETTLED_EFFECT
]) {
  freezePolicy(preset);
}
function decodeSettlementQC(raw2) {
  const r = asRecord(decodeLedgerCbor(raw2));
  const kind = expectTag(r.qcKind, "text").value;
  if (Object.keys(r).length !== 5 || expectTag(r.format, "text").value !== "chronolog-settlement-qc/v1" || kind !== "commit" && kind !== "execution") throw new TypeError("invalid QC");
  return {
    format: "chronolog-settlement-qc/v1",
    qcKind: kind,
    committeeConfigHash: fixedBytes(expectTag(r.committeeConfigHash, "bytes").value),
    signerBitmap: expectTag(r.signerBitmap, "bytes").value,
    signatures: expectTag(r.signatures, "array").items.map((x) => expectTag(x, "bytes").value)
  };
}
function verifyInputQC(f, raw2, committee, verifySignature) {
  const { logId, domainId, contractHash } = f;
  let cut;
  try {
    cut = finalCutOf(f);
  } catch {
    return fail("qc:context_mismatch");
  }
  if (contractHash === null) return fail("qc:context_mismatch");
  return verifySettlementQC({
    logId,
    domainId,
    contractHash,
    finalThroughMs: cut.finalThroughMs,
    statementHash: cut.statementHash,
    predecessorHash: cut.predecessorHash,
    committeeConfigHash: committeeConfigHash(committee),
    inputFrontierHash: inputFrontierHash(f)
  }, decodeSettlementQC(raw2), committee, { logId, domainId, contractHash, throughMs: cut.finalThroughMs, verifySignature });
}
function proofRecord(obj, ef, env) {
  const { stateProof, checkpointHeader } = obj.opening;
  const { core } = obj;
  const root = toHex(fixedBytes(ef.domainStateRoot));
  if (checkpointHeader !== void 0 && !checkpointNamesTables(checkpointHeader, core.sourceTopic, "cas:sha256-" + root))
    return fail("export:bad_opening_chain");
  if (stateProof.kind !== "inclusion") return fail("export:wrong_proof_kind");
  const verdict = verifyProllyProof(root, stateProof, {
    expectedKey: utf82("objects/" + toHex(core.stateKey)),
    expectedKeyMode: "order-keyed",
    expectedDomain: TABLES_DOMAIN
  });
  if (!verdict.valid) return fail("export:bad_prolly_proof");
  const value2 = decodeLedgerCbor(fromHex(new TextDecoder("utf-8", { fatal: true }).decode(stateProof.value)));
  const r = asRecord(value2);
  const field = (k) => expectTag(r[k], "bytes").value;
  let bound;
  {
    const object = decodeVersionedObject(value2);
    if (!equalBytes(object.objectId, core.stateKey) || object.domainId !== core.sourceDomainId)
      return fail("export:core_binding_mismatch");
    const datum = asRecord(decodeLedgerCbor(field("datum")));
    if (!datum.exportId) return fail("export:core_binding_mismatch");
    bound = expectTag(datum.exportId, "bytes").value;
  }
  if (!equalBytes(bound, obj.exportId) || env.checkRecord && !env.checkRecord(value2, obj)) return fail("export:core_binding_mismatch");
  return { ok: true, value: value2 };
}
function verifiedCut(f, verified2) {
  const v = verified2.get(finalityCertificateRef2(f.certificate));
  if (!v || !equalBytes(v.logId, f.logId) || v.domainId !== f.domainId || finalCutOf(f).finalThroughMs !== v.throughMs) return false;
  const authorityCut = v.authorityCutMs ?? (v.verdict.cut.lane === "authored-order" ? BigInt(v.verdict.cut.finalThroughMs) : null);
  return authorityCut === f.authorityLink.authorityCutMs;
}
var TABLES_DOMAIN = "chronolog-ledger/tables/v1";
function checkpointNamesTables(header, topic, tablesRoot) {
  try {
    const h = JSON.parse(header);
    const topics = h.state?.topics;
    return Array.isArray(topics) && topics.some((t) => Array.isArray(t) && t[0] === topic && t[2]?.tables === tablesRoot);
  } catch {
    return false;
  }
}
function explicitlyAttested(p) {
  if (p.kind === "requireComputation") return p.allowed.includes("committee-attested");
  if (p.kind === "allOf") return p.policies.some(explicitlyAttested);
  if (p.kind === "anyOf") return p.policies.length > 0 && p.policies.every(explicitlyAttested);
  return false;
}
function verifyCertifiedExport(obj, policy, env) {
  let code = "export:invalid_core_hash";
  try {
    const { core, claimBundle: b } = obj;
    if (core.format !== "chronolog-certified-export/v1" || core.sourceTable !== "objects" || !equalBytes(exportId(core), obj.exportId)) return fail(code);
    fixedBytes(core.sourceLogId);
    fixedBytes(core.payloadDigest);
    if (core.documentDigest !== null) fixedBytes(core.documentDigest);
    if (core.documentRef !== null) {
      if (core.documentRef[0] !== "cas" || core.documentRef.length !== 2) return fail(code);
      fixedBytes(core.documentRef[1]);
    }
    code = "export:invalid_payload_hash";
    if (obj.payload !== null && !equalBytes(exportPayloadDigest(decodeLedgerCbor(obj.payload, 16384)), core.payloadDigest)) return fail(code);
    const audience = core.targetAudience;
    if (audience && (audience.targetLogId !== null && !equalBytes(audience.targetLogId, env.targetLogId) || audience.targetDomainId !== null && audience.targetDomainId !== env.targetDomainId)) return fail("export:audience_mismatch");
    const now = env.closedEnvironment ? env.policyContext.committedTimeMs : env.policyContext.verifierClockMs;
    if (core.expiresAtMs !== null && now >= checkedUint(core.expiresAtMs)) return fail("export:expired");
    code = "export:unauthenticated_execution_root";
    const cf = b.artifacts.certifiedFrontier, e = b.execution, f = b.coverage, x = cf.execution;
    if (!e || !x || f.kind !== "final-cut" || !equalBytes(inputFrontierHash(x.executedInputFrontier), inputFrontierHash(f)) || !same(x.executionFrontier, e) || !equalBytes(e.inputFrontierHash, inputFrontierHash(f))) return fail(code);
    if (!env.replay && x.executionCert.kind !== "committee-exec-cert" && x.executionCert.kind !== "validity-proof")
      return fail(code);
    const anchor = [...env.policyContext.trustAnchors.recognizedLogs.values()].find((a) => equalBytes(a.logId, core.sourceLogId));
    const s = b.subject, ref = s.stateOrValueRef;
    if (!anchor || !equalBytes(core.sourceLogId, f.logId) || f.domainId !== core.sourceDomainId || !same(f.contractHash, env.contractHash) || !equalBytes(s.programHash, env.programHash) || !equalBytes(s.configHash, env.configHash) || anchor.pinnedAuthorityRoot && !equalBytes(anchor.pinnedAuthorityRoot, s.authorityRoot) || anchor.pinnedCommitteeKeys && !same(anchor.pinnedCommitteeKeys, env.committee.members.map((m) => m.pubKey)) || ref.kind !== "certified-export" || !equalBytes(ref.exportId, obj.exportId) || !equalBytes(ref.claimedOutputDigest, core.payloadDigest)) return fail("export:invalid_claim_bundle");
    if (x.executedInputCert.kind !== "committee-quorum" || cf.inputCert.kind !== "committee-quorum") return fail("export:invalid_claim_bundle");
    const cut = finalCutOf(f);
    if (!verifiedCut(f, env.finalCuts)) return fail("export:invalid_claim_bundle");
    const commit = verifyInputQC(f, x.executedInputCert.quorumCertCbor, env.committee, env.verifySignature);
    if (!commit.ok) return fail("export:invalid_claim_bundle");
    const tip = cf.inputFrontier;
    if (tip.kind !== "final-cut" || !equalBytes(tip.logId, f.logId) || tip.domainId !== f.domainId || !same(tip.contractHash, f.contractHash) || !verifiedCut(tip, env.finalCuts) || !verifyInputQC(tip, cf.inputCert.quorumCertCbor, env.committee, env.verifySignature).ok) return fail("export:invalid_claim_bundle");
    if (!equalBytes(inputFrontierHash(tip), inputFrontierHash(f)) && (finalCutOf(tip).finalThroughMs <= cut.finalThroughMs || !x.tipAncestry || !equalBytes(x.tipAncestry.fromInputFrontierHash, inputFrontierHash(f)) || !equalBytes(x.tipAncestry.toInputFrontierHash, inputFrontierHash(tip)) || !env.verifyAncestry?.(b))) return fail("export:invalid_claim_bundle");
    const binding = computationBinding(b);
    let fact;
    let validity;
    const cert = x.executionCert;
    if (cert.kind === "validity-proof") {
      const receipt = b.artifacts.proofReceipts?.find((r) => r.backendId === cert.backendId && equalBytes(r.relationId, cert.relationId) && equalBytes(r.receiptCbor, cert.receiptCbor));
      if (!receipt || !env.verifyValidityProof) return fail(code);
      const verified2 = env.verifyValidityProof(b, receipt);
      if (!verified2.ok) return verified2;
      validity = verified2.fact;
      if (!same(validity.binding, binding)) return fail("CORROBORATION_BINDING_MISMATCH");
      if (validity.backendId !== cert.backendId || !equalBytes(validity.relationId, cert.relationId) || !equalBytes(validity.verifierDigest, cert.verifierDigest) || !equalBytes(validity.imageDigest, cert.imageDigest) || !equalBytes(validity.publicJournalDigest, receipt.publicJournalDigest) || !equalBytes(validity.receiptDigest, receipt.receiptDigest) || !matchesComputation({ kind: "requireComputation", allowed: ["validity-proven"] }, validity, env.policyContext))
        return fail(code);
    }
    const replay = env.replay?.(b);
    if (replay) {
      if (!env.genesisRoot || !equalBytes(replay.genesisRoot, env.genesisRoot) || replay.computation !== "local-replay" || !same(replay.executionFrontier, e)) return fail(code);
      fact = { kind: "local-replay", binding, replayBasis: "genesis", runtimeProfile: "wasm-pure", fuelConsumed: e.statementFuelUsed };
    } else if (validity) {
      fact = validity;
    } else {
      const { logId, domainId, contractHash } = f;
      if (cert.kind !== "committee-exec-cert" || contractHash === null || cert.executedThroughMs !== cut.finalThroughMs || !explicitlyAttested(policy)) return fail(code);
      const config = committeeConfigHash(env.committee);
      const q = verifySettlementQC({
        logId,
        domainId,
        contractHash,
        committeeConfigHash: config,
        executedThroughMs: cert.executedThroughMs,
        executedInputFrontierHash: e.inputFrontierHash,
        executionFrontierHash: executionFrontierHash(e),
        domainStateRoot: e.domainStateRoot
      }, decodeSettlementQC(cert.quorumCertCbor), env.committee, {
        logId,
        domainId,
        contractHash,
        throughMs: cut.finalThroughMs,
        verifySignature: env.verifySignature
      });
      if (!q.ok) return fail(code);
      fact = {
        kind: "committee-attested",
        binding,
        committeeId: config,
        attestedWeight: q.signedWeight,
        totalWeight: q.totalWeight,
        executedThroughMs: cert.executedThroughMs,
        statementHash: cut.statementHash
      };
    }
    code = "export:bad_opening_chain";
    const proof = proofRecord(obj, e, env);
    if (!proof.ok) return proof;
    code = "export:invalid_claim_bundle";
    const witness = { kind: "claim-witness-complete", witnessDigest: sha256(encoded(obj.opening)) };
    const retention = env.verifyRetention?.(b);
    const portableAvailabilityFacts = /* @__PURE__ */ new Set([witness, ...retention ? [retention] : []]);
    const closed = {
      bundle: b,
      bundleDigest: sha256(encodeLedgerCbor(encodeClaimBundle(b))),
      inputFrontierHash: binding.inputFrontierHash,
      executionFrontierHash: binding.executionFrontierHash,
      verifiedComputation: fact,
      computationFacts: new Set(validity ? [fact, validity] : [fact]),
      contradicted: null,
      verifiedDisclosure: { kind: "public" },
      portableAvailabilityFacts,
      verifiedDependencies: env.verifiedDependencies ?? /* @__PURE__ */ new Map(),
      verifiedOrdering: {
        mode: f.orderingMode,
        contractHash: f.contractHash,
        throughMs: cut.finalThroughMs,
        statementHash: cut.statementHash,
        authorityCutMs: f.authorityLink.authorityCutMs,
        authorityRoot: f.authorityLink.authorityRoot,
        closedEnvironment: f.closedEnvironment,
        stability: f.closedEnvironment ? "prefix" : "membership",
        halted: false,
        faultModel: {
          kind: "bft-qc",
          committeeConfigHash: committeeConfigHash(env.committee),
          quorumWeight: commit.signedWeight,
          totalWeight: commit.totalWeight
        }
      }
    };
    if (integrity(closed, env.policyContext, true)) return fail(code);
    let claim, verdict;
    if (env.closedEnvironment) {
      claim = closed;
      verdict = evaluateClosedAdmissionPolicy(policy, closed, env.policyContext);
    } else {
      const { portableAvailabilityFacts: portableAvailabilityFacts2, verifiedDependencies, ...common } = closed;
      const observations = env.observations ?? {
        availabilityFacts: portableAvailabilityFacts2,
        availabilityDiagnostic: { kind: "complete" },
        localHalt: null,
        freshness: {
          freshnessSource: "local-verification-only",
          verifiedAtClockMs: now,
          frontierObservedAtMs: null,
          observedFrontierHash: null,
          observedThroughMs: null
        }
      };
      claim = localHandle({ ...common, verifiedDependencies: env.localDependencies ?? /* @__PURE__ */ new Map(), localObservations: observations });
      verdict = evaluateLocalAcceptancePolicy(policy, claim, env.policyContext);
    }
    if (verdict.status !== "accepted") return fail("export:policy_rejected");
    return { ok: true, claim, computation: fact.kind, record: proof.value };
  } catch (error) {
    if (error instanceof HostFaultError) throw error;
    if (error instanceof TypeError || error instanceof RangeError) return fail(code);
    throw error;
  }
}
function encodeClaimBundle(b, depth = 0) {
  if (depth > 32) throw new RangeError("claim depth");
  const { execution, artifacts, ...fields2 } = b;
  const { dependencyBundles, certifiedFrontier: cf, ...other } = artifacts;
  const { execution: executed, ...tip } = cf;
  const entries = (obj) => Object.fromEntries(Object.entries(obj).map(([k, v]) => [k, toCbor(v)]));
  return record({
    ...entries(fields2),
    ...execution && { execution: encodeExecutionFrontier(execution) },
    artifacts: record({
      ...entries(other),
      ...dependencyBundles && { dependencyBundles: array(dependencyBundles.map((d) => encodeClaimBundle(d, depth + 1))) },
      certifiedFrontier: record({ ...entries(tip), ...executed && {
        execution: record({ ...entries(executed), executionFrontier: encodeExecutionFrontier(executed.executionFrontier) })
      } })
    })
  });
}

// packages/core/src/imports.ts
var IMPORT = "chronolog-ledger/import/v2";
var id32 = (b) => fixedBytes(b);
function rowName(row, throughMs) {
  switch (row.kind) {
    case "object":
      return ["Object", { objectId: id32(row.object.objectId), version: checkedUint(row.object.version) }];
    case "account":
      return ["Account", { owner: id32(row.principalId), resourceId: id32(row.resourceId), throughMs: checkedUint(throughMs) }];
    case "unused":
      return ["Unused", { actor: id32(row.actor), importId: id32(row.importId) }];
  }
}
var importId = (sourceLogId, sourceDomainId, row, throughMs) => sha256(encodeLedgerCbor(toCbor({
  [IMPORT]: { row: rowName(row, throughMs), sourceDomainIdHash: sha256(utf82(sourceDomainId)), sourceLogId: id32(sourceLogId) }
})));
var importIdOf = (x) => importId(x.attestation.logId, x.attestation.domainId, x.row, x.attestation.executedThroughMs);
function wireRow(row) {
  switch (row.kind) {
    case "object":
      return record({ kind: toCbor(row.kind), object: encodeVersionedObject(row.object) });
    case "account":
      return toCbor({ kind: row.kind, principalId: id32(row.principalId), resourceId: id32(row.resourceId), balance: u256ToBytes(row.balance) });
    case "unused":
      return toCbor({ kind: row.kind, actor: id32(row.actor), importId: id32(row.importId) });
  }
}
var encodeLedgerImport = (x) => record({
  attestation: toCbor(x.attestation),
  certificate: toCbor(x.certificate),
  committee: toCbor(x.committee.members.map((m) => ({ pubKey: fixedBytes(m.pubKey, 1952), weight: checkedUint(m.weight) }))),
  row: wireRow(x.row),
  proof: toCbor(x.proof)
});
var readAttestation = fields({
  logId: digest,
  domainId: str,
  contractHash: digest,
  committeeConfigHash: digest,
  executedThroughMs: u64,
  executedInputFrontierHash: digest,
  executionFrontierHash: digest,
  domainStateRoot: digest
});
var readCertificate = fields({
  format: oneOf("chronolog-settlement-qc/v1"),
  qcKind: oneOf("execution"),
  committeeConfigHash: digest,
  signerBitmap: raw,
  signatures: list(signature)
});
var readMember = (v) => {
  const { pubKey, weight } = fields({ pubKey: (x) => fixedBytes(raw(x), 1952), weight: u64 })(v);
  return { pubKey, principalId: principalId(pubKey), weight };
};
var members = list(readMember);
var decodeLedgerImport = (v) => readPart(v, fields({
  attestation: readAttestation,
  certificate: readCertificate,
  committee: (x) => ({ members: members(x) }),
  row: byKind({
    object: fields({ kind: oneOf("object"), object: (x) => decodeVersionedObject(x) }),
    account: fields({ kind: oneOf("account"), principalId: digest, resourceId: digest, balance: amount }),
    unused: fields({ kind: oneOf("unused"), actor: digest, importId: digest })
  }),
  proof: raw
}));

// packages/core/src/domains.ts
import {
  AnchorBook,
  decideDomain,
  resolveSettlement,
  settlementPolicyProblem,
  staticSignerSegments
} from "@chronolog/peer-session";
import { committeePolicy, notaryPolicy, signAnchorStatement, verifyAnchorStatement, anchorStatementHash } from "@chronolog/peer-session";
function anchorPolicyProblem(p) {
  if (p === null || typeof p !== "object") return "policy";
  const problem = settlementPolicyProblem(p);
  if (problem) return problem;
  if (p.signers.roles?.length || !p.signers.keys?.length) return "signers must be keys";
  return null;
}
function resolved(p) {
  const problem = anchorPolicyProblem(p);
  if (problem) throw new TypeError("ANCHOR_POLICY_INVALID: " + problem);
  return resolveSettlement(p);
}
function decideAnchorFinality(input) {
  let policy;
  try {
    policy = resolved(input.policy);
  } catch {
    return { ok: false, code: "anchor:policy_invalid" };
  }
  const book = new AnchorBook(input.logId, input.domain);
  for (const s of input.statements) {
    if (!policy.keys.includes(s.signer)) return { ok: false, code: "anchor:unknown_signer" };
    if (book.add(s) === "invalid") return { ok: false, code: "anchor:invalid" };
  }
  const { decisions, finalThroughMs } = decideDomain({
    book,
    policy,
    segments: staticSignerSegments(policy),
    signersKnownThrough: Number.POSITIVE_INFINITY,
    facts: input.facts.map((f) => ({ id: f.id, aliases: [f.id], t: f.authorTime }))
  });
  const finalFacts = finalThroughMs === null ? [] : input.facts.filter((f) => f.authorTime <= finalThroughMs && decisions.get(f.id) === "accepted").sort((a, b) => a.authorTime - b.authorTime || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0));
  const tips = /* @__PURE__ */ new Map();
  for (const key of policy.keys) {
    const tip = book.tip(key);
    if (tip) tips.set(key, tip.hash);
  }
  return { ok: true, value: { decisions, finalThroughMs, finalFacts, tips } };
}

// packages/core/src/findings.ts
var KERNEL = "chronolog-ledger/kernel/v1";
var id322 = (b) => bytes(fixedBytes(b));
var encodeLedgerRules = (r) => encodeLedgerCbor(record({
  kernel: text(r.kernel),
  logId: id322(r.logId),
  domainId: text(r.domainId),
  crl: id322(r.crl),
  authorityCutMs: uint(r.authorityCutMs),
  maxFuel: uint(r.maxFuel),
  programs: text(r.programs),
  revokedPrincipals: array(r.revokedPrincipals.map(id322)),
  sources: array(r.sources.map((s) => record({ logId: id322(s.logId), domainId: text(s.domainId), committeeConfigHash: id322(s.committeeConfigHash) }))),
  holders: array(r.holders.map((h) => record({ principalId: id322(h.principalId), role: text(h.role) }))),
  home: record({ logId: id322(r.home.logId), domainId: text(r.home.domainId) })
}));
var decodeLedgerRules = (b) => readValue(b, fields({
  kernel: oneOf(KERNEL),
  logId: digest,
  domainId: str,
  crl: digest,
  authorityCutMs: u64,
  maxFuel: u64,
  programs: oneOf("open", "genesis"),
  revokedPrincipals: list(digest),
  sources: list(fields({ logId: digest, domainId: str, committeeConfigHash: digest })),
  holders: list(fields({ principalId: digest, role: str })),
  home: fields({ logId: digest, domainId: str })
}));
var rulesHash = (r) => prefixedHash("chronolog-ledger/rules/v1", encodeLedgerRules(r));
var encodeTransaction = (t) => encodeLedgerCbor(record({
  intent: encodeTransitionIntent(t.intent),
  keys: array(t.keys.map((k) => bytes(fixedBytes(k, 1952)))),
  statements: array(t.statements.map(encodeSignedStatement)),
  imports: array(t.imports.map(encodeLedgerImport))
}));
var decodeTransaction = (b) => readValue(b, fields({
  intent: (x) => decodeTransitionIntent(x),
  keys: list((x) => fixedBytes(raw(x), 1952)),
  statements: list((x) => decodeSignedStatement(x)),
  imports: list((x) => decodeLedgerImport(x))
}));
var transactionHash = (encoded2) => prefixedHash("chronolog-ledger/transaction/v1", encoded2);
var encodeStepInput = (s) => encodeLedgerCbor(record({
  transaction: bytes(s.transaction),
  atMs: uint(s.atMs),
  factId: id322(s.factId),
  author: text(s.author),
  commandId: text(s.commandId),
  partition: text(s.partition)
}));
var decodeStepInput = (b) => readValue(b, fields({ transaction: raw, atMs: u64, factId: digest, author: str, commandId: str, partition: str }));
function stepEffectId(logId, { author, commandId, partition }, slot) {
  const commit = (kind, value2) => toHex(prefixedHash("", encodeUtf8LenPrefixed("chronolog/interpretation/v1"), Uint8Array.of(0), encodeLedgerCbor(toCbor({ kind, value: value2 }))));
  return commit("effect", { request: commit("request", { logId: toHex(logId), topic: "application", partition, author, commandId }), slot, generation: 0n });
}
var stepInputHash = (encoded2) => prefixedHash("chronolog-ledger/step-input/v1", encoded2);
var NOTHING = new Uint8Array(32);
var leafHash = (l) => prefixedHash("chronolog-ledger/step/v1", fixedBytes(l.input), fixedBytes(l.after), encodeLedgerCbor(uint(l.clockMs)));
var nodeHash = (a, b) => prefixedHash("chronolog-ledger/steps/v1", a, b);
function levels(leaves) {
  const all = [leaves.map(leafHash)];
  let empty = NOTHING;
  for (let row = all[0]; row.length > 1; all.push(row)) {
    const below = row, filler = empty;
    row = Array.from({ length: Math.ceil(below.length / 2) }, (_, i) => nodeHash(below[2 * i], below[2 * i + 1] ?? filler));
    empty = nodeHash(filler, filler);
  }
  return all;
}
var stepsRoot = (leaves) => levels(leaves).at(-1)[0] ?? NOTHING;
function stepPath(leaves, index) {
  let empty = NOTHING;
  return levels(leaves).slice(0, -1).map((row, h) => {
    const sibling = row[index >> h ^ 1] ?? empty;
    empty = nodeHash(empty, empty);
    return sibling;
  });
}
function isStep(root, count, index, leaf, path) {
  if (index >= count || path.length > 63 || 1n << BigInt(path.length) < count || path.length > 0 && 1n << BigInt(path.length - 1) >= count) return false;
  let at = leafHash(leaf);
  path.forEach((sibling, h) => {
    at = index >> BigInt(h) & 1n ? nodeHash(fixedBytes(sibling), at) : nodeHash(at, fixedBytes(sibling));
  });
  return equalBytes(at, root);
}
var FINDING = sha256(utf82("chronolog-ledger/finding/v1"));
function encodeFinding(f) {
  const { kind, ...rest } = f;
  return encodeLedgerCbor(toCbor([{ carried: "Carried", data: "Data", refused: "Refused", signed: "Signed", step: "Step" }[kind], kind === "carried" ? f.input : kind === "data" ? f.claim : rest]));
}
var readClaim = fields({ rules: digest, from: digest, fromMs: u64, to: digest, toMs: u64, throughMs: u64, count: u64, steps: digest });
var FINDINGS = {
  Carried: (v) => ({ kind: "carried", input: digest(v) }),
  Data: (v) => ({ kind: "data", claim: readClaim(v) }),
  Refused: (v) => ({ kind: "refused", ...fields({ rules: digest, root: digest, atMs: u64, input: digest })(v) }),
  Signed: (v) => ({ kind: "signed", ...fields({ log: digest, domain: digest, committee: digest, root: digest, throughMs: u64 })(v) }),
  Step: (v) => ({ kind: "step", ...fields({ claim: readClaim, index: u64 })(v) })
};
var decodeFinding = (b) => readValue(b, (v) => {
  const [name, value2, ...more] = expectTag(v, "array").items, read = Object.hasOwn(FINDINGS, str(name)) ? FINDINGS[str(name)] : void 0;
  if (!read || !value2 || more.length) throw new TypeError("finding");
  return read(value2);
});
function encodeEvidence(e) {
  switch (e.kind) {
    case "signed": {
      const x = asRecord(encodeLedgerImport({ ...e.certified, row: { kind: "unused", actor: NOTHING, importId: NOTHING }, proof: new Uint8Array() }));
      return encodeLedgerCbor(record({ kind: text(e.kind), certified: record(x) }));
    }
    case "step":
      return encodeLedgerCbor(toCbor({ ...e, before: e.before && { ...e.before.leaf, path: e.before.path } }));
    default:
      return encodeLedgerCbor(toCbor(e));
  }
}
var BEFORE = fields({ input: digest, after: digest, clockMs: u64, path: list(digest) });
var EVIDENCE = {
  carried: fields({ kind: oneOf("carried"), transaction: raw }),
  data: fields({ kind: oneOf("data"), steps: list(fields({ input: raw, after: digest, clockMs: u64 })) }),
  refused: fields({ kind: oneOf("refused"), rules: raw, transaction: raw, witness: raw }),
  signed: fields({ kind: oneOf("signed"), certified: (x) => decodeLedgerImport(x) }),
  step: fields({
    kind: oneOf("step"),
    rules: raw,
    input: raw,
    after: digest,
    clockMs: u64,
    path: list(digest),
    witness: raw,
    before: (x) => {
      if (x.tag === "null") return null;
      const { path, ...leaf } = BEFORE(x);
      return { leaf, path };
    }
  })
};
var decodeEvidence = (b) => readPart(b, (v) => {
  const kind = str(asRecord(v).kind);
  if (!Object.hasOwn(EVIDENCE, kind)) throw new TypeError("evidence");
  return EVIDENCE[kind](v);
});

// packages/crl-ref/src/ast.ts
var MAX_TYPE_DEPTH = 8;
var MAX_SERIALIZED_TYPE_BYTES = 16384;
var MAX_DATUM_BYTES = 4096;
var MAX_ENCODE_CANONICAL_BYTES = 4096;
var MAX_ENCODED_CONTEXT_BYTES = 65536;
var MAX_SCRATCH_BYTES = 1048576;
var MAX_AST_NODES = 4096;
var MAX_AST_DEPTH = 64;
var MAX_FOLD_NESTING = 3;
var MAX_CAPS_SNAPSHOT = 256;
var MAX_ENCODED_PROGRAM_BYTES = 32768;
var MAX_TX_INPUTS = 32;
var MAX_TX_REFS = 32;
var MAX_TX_OUTPUTS = 32;
var MAX_TX_DELTAS = 16;
var MAX_TX_SIGNERS = 16;
var MAX_TX_IMPORTS = 8;
var MAX_TX_STATEMENTS = 16;
var MAX_TX_ACTS = 16;
var MAX_TX_WITHDRAWALS = 32;
var MAX_TX_ACCOUNTS = 64;
var MAX_ENTRY_UNITS = 16;
var Bool = { tag: "bool" };
var U64Ty = { tag: "u64" };
var U256Ty = { tag: "u256" };
var Bytes32Ty = { tag: "bytes32" };
var OutcomeTy = { tag: "outcome" };
var bytesTy = (maxLen) => ({ tag: "bytes", maxLen });
var option = (inner) => ({ tag: "option", inner });
var vec = (elem, maxLen) => ({ tag: "vec", elem, maxLen });
var ordered2 = (fields2) => Object.entries(fields2).sort(([a], [b]) => compareBytes(utf82(a), utf82(b)));
var recordTy = (fields2) => ({ tag: "record", fields: ordered2(fields2) });
var variantTy = (cases) => ({ tag: "variant", cases: ordered2(cases) });
var UnitTy = recordTy({ _unit: Bool });
var ResourceEntryView = recordTy({ amount: U256Ty, resourceId: Bytes32Ty, units: vec(Bytes32Ty, MAX_ENTRY_UNITS) });
var OwnershipView = variantTy({
  Immutable: UnitTy,
  OwnedByPredicate: recordTy({ checkOnInit: Bool, paramsDigest: Bytes32Ty, predicateRef: Bytes32Ty }),
  OwnedByPrincipal: Bytes32Ty,
  SharedByPredicate: recordTy({ domainIdHash: Bytes32Ty, paramsDigest: Bytes32Ty, predicateRef: Bytes32Ty })
});
var ProposedIdentityView = variantTy({ Fresh: UnitTy, Successor: U64Ty });
var TargetView = variantTy({ Grant: U64Ty, Input: U64Ty, OutputInit: U64Ty, ResourceDelta: U64Ty, Revocation: U64Ty, Withdrawal: U64Ty });
var ProvenanceView = recordTy({ createdTxId: Bytes32Ty, originDomainIdHash: Bytes32Ty, originLogId: Bytes32Ty });
var objectFields = {
  datumBytes: bytesTy(MAX_DATUM_BYTES),
  datumHash: Bytes32Ty,
  hasCapability: Bool,
  objectId: Bytes32Ty,
  ownership: OwnershipView,
  resources: vec(ResourceEntryView, 16),
  version: U64Ty
};
var ObjectView = recordTy({ ...objectFields, provenance: ProvenanceView });
var OutputView = recordTy({ ...objectFields, allocatedTo: option(U64Ty), identity: ProposedIdentityView });
var ResourceDeltaView = recordTy({
  authorizingCapObjectId: option(Bytes32Ty),
  direction: variantTy({ Burn: UnitTy, Mint: UnitTy }),
  entry: ResourceEntryView
});
var StatementView = recordTy({
  digest: Bytes32Ty,
  payload: bytesTy(MAX_DATUM_BYTES),
  signers: vec(Bytes32Ty, MAX_TX_SIGNERS),
  typeId: Bytes32Ty
});
var ActView = recordTy({
  amount: U256Ty,
  boundDigest: option(Bytes32Ty),
  grantor: Bytes32Ty,
  holder: option(Bytes32Ty),
  scope: bytesTy(64),
  target: TargetView,
  targetObjectId: option(Bytes32Ty)
});
var AccountView = recordTy({ balance: U256Ty, object: option(Bytes32Ty), owner: Bytes32Ty, paidIn: U256Ty, resourceId: Bytes32Ty, takenOut: U256Ty });
var ImportNameTy = recordTy({
  row: variantTy({
    Account: recordTy({ owner: Bytes32Ty, resourceId: Bytes32Ty, throughMs: U64Ty }),
    Object: recordTy({ objectId: Bytes32Ty, version: U64Ty }),
    Unused: recordTy({ actor: Bytes32Ty, importId: Bytes32Ty })
  }),
  sourceDomainIdHash: Bytes32Ty,
  sourceLogId: Bytes32Ty
});
var ImportView = recordTy({
  committee: Bytes32Ty,
  configured: Bool,
  importId: Bytes32Ty,
  row: variantTy({
    Account: recordTy({ balance: U256Ty, owner: Bytes32Ty, resourceId: Bytes32Ty }),
    Object: recordTy(objectFields),
    Unused: recordTy({ actor: Bytes32Ty, importId: Bytes32Ty })
  }),
  sourceDomainIdHash: Bytes32Ty,
  sourceLogId: Bytes32Ty,
  stateRoot: Bytes32Ty,
  target: TargetView,
  throughMs: U64Ty
});
var contextTypes = {
  ctxTarget: TargetView,
  ctxInputs: vec(ObjectView, MAX_TX_INPUTS),
  ctxRefInputs: vec(ObjectView, MAX_TX_REFS),
  ctxOutputs: vec(OutputView, MAX_TX_OUTPUTS),
  ctxResourceDeltas: vec(ResourceDeltaView, MAX_TX_DELTAS),
  ctxSigners: vec(Bytes32Ty, MAX_TX_SIGNERS),
  ctxEffectiveTimeMs: U64Ty,
  ctxAuthorityCutMs: U64Ty,
  ctxLogId: Bytes32Ty,
  ctxDomainIdHash: Bytes32Ty,
  ctxTxId: Bytes32Ty,
  ctxPlanId: Bytes32Ty,
  ctxProgramRef: Bytes32Ty,
  ctxImports: vec(ImportView, MAX_TX_IMPORTS),
  ctxStatements: vec(StatementView, MAX_TX_STATEMENTS),
  ctxActs: vec(ActView, MAX_TX_ACTS),
  ctxAccounts: vec(AccountView, MAX_TX_ACCOUNTS)
};
function requireType(ok2, detail = "type mismatch") {
  if (!ok2) throw new TypeError("CRL: " + detail);
}
function natural(n, max2 = 4294967295) {
  requireType(Number.isInteger(n) && n >= 0 && n <= max2, "integer bounds");
  return n;
}
function measure(t, depth = 0) {
  requireType(depth <= MAX_TYPE_DEPTH, "type depth");
  switch (t.tag) {
    case "outcome":
      requireType(depth === 0);
      return { depth, size: 0 };
    case "bool":
      return { depth, size: 1 };
    case "u64":
      return { depth, size: 9 };
    case "u256":
    case "bytes32":
      return { depth, size: 34 };
    case "bytes":
      requireType(natural(t.maxLen, 4096) > 0);
      return { depth, size: 5 + t.maxLen };
    case "option":
    case "vec": {
      const m = measure(t.tag === "option" ? t.inner : t.elem, depth + 1);
      if (t.tag === "option") return { depth: m.depth, size: 3 + m.size };
      requireType(natural(t.maxLen, 256) > 0);
      const size = 5 + m.size * t.maxLen;
      requireType(Number.isSafeInteger(size));
      return { depth: m.depth, size };
    }
    case "record":
    case "variant": {
      const fs = t.tag === "record" ? t.fields : t.cases;
      requireType(fs.length > 0 && fs.length <= 32);
      let previous;
      let maxDepth = depth, total = 0;
      for (const [k, ty] of fs) {
        const name = utf82(k);
        requireType(!previous || compareBytes(previous, name) < 0, "field order");
        previous = name;
        const part = measure(ty, depth + 1);
        maxDepth = Math.max(maxDepth, part.depth);
        const size = 5 + name.length + part.size;
        total = t.tag === "record" ? total + size : Math.max(total, size);
        requireType(Number.isSafeInteger(total));
      }
      return { depth: maxDepth, size: 5 + total };
    }
    default:
      throw new TypeError("CRL: invalid type");
  }
}
var maxSerializedSize = (t) => measure(t).size;
function checkType(t) {
  requireType(maxSerializedSize(t) <= MAX_SERIALIZED_TYPE_BYTES, "type expansion");
  return t;
}
function value(t) {
  requireType(t.tag !== "outcome", "outcome used as data");
  return t;
}
var PLAIN = /* @__PURE__ */ new Set(["outcome", "bool", "u64", "u256", "bytes32"]);
function same2(a, b) {
  if (a === b || a.tag === b.tag && PLAIN.has(a.tag)) return a;
  requireType(a.tag === b.tag && equalBytes(encodeLedgerCbor(toCbor(a)), encodeLedgerCbor(toCbor(b))));
  return a;
}
var max = (x, y) => x > y ? x : y;
function analyze(p, root, initial) {
  let nodes = 0, depth = 0, foldNesting = 0;
  function visit(e, env, level, folds) {
    depth = Math.max(depth, level);
    foldNesting = Math.max(foldNesting, folds);
    requireType(++nodes <= MAX_AST_NODES && level <= MAX_AST_DEPTH && folds <= MAX_FOLD_NESTING, "AST bounds");
    const child = (x, bindings = []) => visit(x, [...bindings, ...env], level + 1, folds);
    const result = (ty2, args = [], extra = 0n, allocation = 0) => ({
      ty: ty2,
      steps: args.reduce((s, a) => s + a.steps, 1n + extra),
      scratch: 32 + allocation + args.reduce((s, a) => s + a.scratch, 0)
    });
    function branch(test, arms) {
      const ty2 = arms[0].ty;
      for (const arm of arms) same2(arm.ty, ty2);
      return result(ty2, [test], arms.reduce((s, a) => max(s, a.steps), 0n), Math.max(...arms.map((a) => a.scratch)));
    }
    switch (e.tag) {
      case "litBool":
        requireType(typeof e.b === "boolean");
        return result(Bool);
      case "litU64":
        checkedUint(e.n);
        return result(U64Ty);
      case "litU256":
        checkedU256(e.n);
        return result(U256Ty);
      case "litBytes32":
        fixedBytes(e.b);
        return result(Bytes32Ty);
      case "litBytes":
        requireType(e.b instanceof Uint8Array && e.b.length <= e.maxLen);
        return result(checkType(bytesTy(e.maxLen)));
      case "var": {
        const t = env[natural(e.idx)];
        requireType(t, "unbound variable");
        return result(value(t));
      }
      case "letBind": {
        const a = child(e.e1), b = child(e.body, [value(a.ty)]);
        return result(b.ty, [a, b]);
      }
      case "ite": {
        const c = child(e.cond);
        same2(c.ty, Bool);
        return branch(c, [child(e.thenE), child(e.elseE)]);
      }
      case "matchOption": {
        const s = child(e.scrutinee);
        requireType(s.ty.tag === "option");
        return branch(s, [child(e.noneE), child(e.someBody, [s.ty.inner])]);
      }
      case "matchVariant": {
        const s = child(e.scrutinee);
        requireType(s.ty.tag === "variant" && s.ty.cases.length === e.branches.length);
        return branch(s, s.ty.cases.map(([, t], i) => child(e.branches[i], [t])));
      }
      case "noneOf":
        return result(checkType(option(e.innerTy)));
      case "someOf": {
        const a = child(e.e);
        return result(checkType(option(value(a.ty))), [a]);
      }
      case "mkRecord": {
        checkType(e.ty);
        requireType(e.ty.tag === "record" && e.fields.length === e.ty.fields.length);
        const fields2 = e.ty.fields.map(([, t], i) => {
          const a = child(e.fields[i]);
          same2(t, a.ty);
          return a;
        });
        return result(e.ty, fields2, 0n, maxSerializedSize(e.ty));
      }
      case "getField": {
        const a = child(e.recE);
        requireType(a.ty.tag === "record");
        const f = a.ty.fields[natural(e.fieldIdx)];
        requireType(f);
        return result(f[1], [a]);
      }
      case "mkVariant": {
        checkType(e.variantTy);
        requireType(e.variantTy.tag === "variant");
        const c = e.variantTy.cases[natural(e.tagIdx)];
        requireType(c);
        const a = child(e.payloadE);
        same2(a.ty, c[1]);
        return result(e.variantTy, [a]);
      }
      case "emptyVec":
        return result(checkType(vec(e.elemTy, e.maxLen)));
      case "vecLen":
      case "vecGet":
      case "fold": {
        const v = child(e.vecE);
        requireType(v.ty.tag === "vec");
        if (e.tag === "vecLen") return result(U64Ty, [v]);
        if (e.tag === "vecGet") {
          const i = child(e.idxE);
          same2(i.ty, U64Ty);
          return result(checkType(option(v.ty.elem)), [v, i]);
        }
        const init = child(e.initE);
        const step = visit(e.stepBody, [v.ty.elem, value(init.ty), ...env], level + 1, folds + 1);
        same2(step.ty, init.ty);
        return result(init.ty, [v, init], BigInt(v.ty.maxLen) * (2n + step.steps), step.scratch + maxSerializedSize(init.ty));
      }
      case "not": {
        const a = child(e.a);
        return result(same2(a.ty, Bool), [a]);
      }
      case "widenU64ToU256": {
        const a = child(e.e);
        same2(a.ty, U64Ty);
        return result(U256Ty, [a]);
      }
      case "and":
      case "or":
      case "eq":
      case "le":
      case "lt":
      case "mulDivFloor":
      case "addChecked":
      case "subChecked":
      case "mulChecked":
      case "divFloor": {
        const a = child(e.a), b = child(e.b);
        const t = value(same2(a.ty, b.ty));
        if (e.tag === "eq") return result(Bool, [a, b], BigInt(maxSerializedSize(t)));
        if (e.tag === "and" || e.tag === "or") return result(same2(t, Bool), [a, b]);
        requireType(t.tag === "u64" || t.tag === "u256");
        if (e.tag === "lt" || e.tag === "le") return result(Bool, [a, b]);
        if (e.tag === "mulDivFloor") {
          const d = child(e.denom);
          same2(t, d.ty);
          return result(option(t), [a, b, d], 3n);
        }
        return result(option(t), [a, b]);
      }
      case "sha256":
      case "decodeDatum": {
        const a = child(e.bytesE);
        if (e.tag === "sha256") {
          if (a.ty.tag !== "bytes" && a.ty.tag !== "bytes32") throw new Error("CRL_TYPE_ERROR");
          const blocks = a.ty.tag === "bytes" ? Math.ceil(a.ty.maxLen / 64) + 1 : 1;
          return result(Bytes32Ty, [a], 16n * BigInt(blocks));
        }
        if (a.ty.tag !== "bytes") throw new Error("CRL_TYPE_ERROR");
        const size = maxSerializedSize(value(checkType(e.targetTy)));
        requireType(size <= MAX_DATUM_BYTES);
        return result(checkType(option(e.targetTy)), [a], BigInt(a.ty.maxLen) * 2n, size);
      }
      case "encodeCanonical": {
        const a = child(e.e), size = maxSerializedSize(value(a.ty));
        requireType(size <= MAX_ENCODE_CANONICAL_BYTES);
        return result(bytesTy(size), [a], BigInt(size), size);
      }
      case "ctxHasCap": {
        const a = child(e.principalE), b = child(e.capTagE);
        same2(a.ty, Bytes32Ty);
        same2(b.ty, bytesTy(64));
        return result(Bool, [a, b], BigInt(MAX_CAPS_SNAPSHOT));
      }
      case "ctxRedeemer":
        return result(p.redeemerTy);
      case "reject":
        natural(e.code);
        return result(OutcomeTy);
      case "accept":
        return result(OutcomeTy);
      default:
        requireType(Object.hasOwn(contextTypes, e.tag), "unknown opcode");
        return result(contextTypes[e.tag]);
    }
  }
  const { ty, steps, scratch } = visit(root, initial, 1, 0);
  return { ty, bounds: { nodes, depth, foldNesting, maxSteps: steps, maxScratchBytes: scratch } };
}
function checkProgram(p) {
  return checkedProgram(p).bounds;
}
function checkedProgram(p) {
  requireType(p.version === 1, "version");
  value(checkType(p.datumTy));
  value(checkType(p.redeemerTy));
  const { ty, bounds } = analyze(p, p.body, [p.redeemerTy, p.datumTy]);
  same2(ty, OutcomeTy);
  requireType(bounds.maxScratchBytes <= MAX_SCRATCH_BYTES, "scratch limit");
  const wire = wireProgram(p);
  requireType(wire.length <= MAX_ENCODED_PROGRAM_BYTES, "program size");
  return { bounds, wire };
}
var operands = {
  litBool: ["b"],
  litU64: ["n"],
  litU256: ["n"],
  litBytes32: ["b"],
  litBytes: ["b", "maxLen"],
  var: ["idx"],
  letBind: ["e1", "body"],
  ite: ["cond", "thenE", "elseE"],
  matchOption: ["scrutinee", "noneE", "someBody"],
  matchVariant: ["scrutinee", "branches"],
  noneOf: ["innerTy"],
  someOf: ["e"],
  mkRecord: ["ty", "fields"],
  getField: ["recE", "fieldIdx"],
  mkVariant: ["variantTy", "tagIdx", "payloadE"],
  emptyVec: ["elemTy", "maxLen"],
  vecLen: ["vecE"],
  vecGet: ["vecE", "idxE"],
  fold: ["vecE", "initE", "stepBody"],
  eq: ["a", "b"],
  lt: ["a", "b"],
  le: ["a", "b"],
  not: ["a"],
  and: ["a", "b"],
  or: ["a", "b"],
  addChecked: ["a", "b"],
  subChecked: ["a", "b"],
  mulChecked: ["a", "b"],
  divFloor: ["a", "b"],
  mulDivFloor: ["a", "b", "denom"],
  widenU64ToU256: ["e"],
  sha256: ["bytesE"],
  encodeCanonical: ["e"],
  decodeDatum: ["targetTy", "bytesE"],
  ctxHasCap: ["principalE", "capTagE"],
  ctxTarget: [],
  ctxRedeemer: [],
  ctxInputs: [],
  ctxRefInputs: [],
  ctxOutputs: [],
  ctxResourceDeltas: [],
  ctxSigners: [],
  ctxEffectiveTimeMs: [],
  ctxAuthorityCutMs: [],
  ctxLogId: [],
  ctxDomainIdHash: [],
  ctxTxId: [],
  ctxPlanId: [],
  ctxProgramRef: [],
  ctxImports: [],
  ctxStatements: [],
  ctxActs: [],
  ctxAccounts: [],
  accept: [],
  reject: ["code"]
};
function writeExpr(e, stream) {
  stream.push(text(e.tag));
  for (const key of operands[e.tag]) {
    const item = Reflect.get(e, key);
    if (key === "fields" || key === "branches") {
      const children = item;
      stream.push(toCbor(children.length));
      for (const x of children) writeExpr(x, stream);
    } else if (e.tag === "litU256") stream.push(bytes(u256ToBytes(e.n)));
    else if (key === "ty" || key.endsWith("Ty") || typeof item !== "object" || item instanceof Uint8Array) {
      stream.push(toCbor(item));
    } else writeExpr(item, stream);
  }
}
function encodeProgram(p) {
  return checkedProgram(p).wire;
}
function wireProgram(p) {
  const stream = [];
  writeExpr(p.body, stream);
  return encodeLedgerCbor(array([
    text("chronolog-crl-ast/v2"),
    toCbor(p.version),
    toCbor(p.datumTy),
    toCbor(p.redeemerTy),
    array(stream)
  ]));
}
function readType(v) {
  const r = asRecord(v);
  const tag = expectTag(r.tag, "text").value;
  const len = () => natural(Number(expectTag(r.maxLen, "uint").value));
  function fields2(key) {
    return expectTag(r[key], "array").items.map((pair) => {
      const [k, t] = expectTag(pair, "array").items;
      return [expectTag(k, "text").value, readType(t)];
    });
  }
  switch (tag) {
    case "bool":
    case "bytes32":
    case "u64":
    case "u256":
    case "outcome":
      return { tag };
    case "bytes":
      return bytesTy(len());
    case "option":
      return option(readType(r.inner));
    case "record":
      return { tag, fields: fields2("fields") };
    case "variant":
      return { tag, cases: fields2("cases") };
    case "vec":
      return vec(readType(r.elem), len());
    default:
      throw new TypeError("invalid CRL type");
  }
}
function decodeProgram(data) {
  const [fmt, version, datum, redeemer, body] = expectTag(decodeLedgerCbor(data), "array").items;
  requireType(expectTag(fmt, "text").value === "chronolog-crl-ast/v2" && expectTag(version, "uint").value === 1n);
  const stream = expectTag(body, "array").items;
  let i = 0, count = 0;
  const index = () => natural(Number(expectTag(stream[i++], "uint").value));
  function read(depth) {
    requireType(depth <= MAX_AST_DEPTH && ++count <= MAX_AST_NODES);
    const tag = expectTag(stream[i++], "text").value;
    requireType(Object.hasOwn(operands, tag));
    const result = { tag };
    for (const key of operands[tag]) {
      if (key === "fields" || key === "branches") {
        result[key] = Array.from({ length: natural(index(), 32) }, () => read(depth + 1));
      } else if (key === "ty" || key.endsWith("Ty")) result[key] = readType(stream[i++]);
      else if (key === "n") result[key] = tag === "litU64" ? expectTag(stream[i++], "uint").value : bytesToU256(expectTag(stream[i++], "bytes").value);
      else if (key === "b" && tag.startsWith("lit")) result[key] = tag === "litBool" ? expectTag(stream[i++], "bool").value : expectTag(stream[i++], "bytes").value;
      else if (["code", "maxLen", "idx", "fieldIdx", "tagIdx"].includes(key)) result[key] = index();
      else result[key] = read(depth + 1);
    }
    return result;
  }
  const p = { version: 1, datumTy: readType(datum), redeemerTy: readType(redeemer), body: read(1) };
  requireType(i === stream.length && equalBytes(data, encodeProgram(p)), "noncanonical program");
  return p;
}
function programRef(p) {
  const node = encodeLedgerCbor(array([bytes(encodeProgram(p)), array([])]));
  return ["cas", sha256(concatBytes2(encodeUtf8LenPrefixed("chronolog/cas/v1"), Uint8Array.of(0), node))];
}

// packages/crl-ref/src/eval.ts
var none = { tag: "none" };
var some = (value2) => ({ tag: "some", value: value2 });
var truth = (b) => ({ tag: "bool", b });
var u642 = (n) => ({ tag: "u64", n });
var digest2 = (b) => ({ tag: "bytes32", b });
var vector = (elems) => ({ tag: "vec", elems });
function invalid() {
  throw new TypeError("CRL value mismatch");
}
function encodeVal(v) {
  switch (v.tag) {
    case "bool":
      return bool(v.b);
    case "bytes":
      return bytes(v.b);
    case "bytes32":
      return bytes(fixedBytes(v.b));
    case "u64":
      return uint(v.n);
    case "u256":
      return bytes(u256ToBytes(v.n));
    case "none":
      return nil;
    case "some":
      return array([uint(1n), encodeVal(v.value)]);
    case "vec":
      return array(v.elems.map(encodeVal));
    case "record":
      return map(v.fields.map((x, i) => [text(v.names[i]), encodeVal(x)]));
    case "variant":
      return array([text(v.name), encodeVal(v.payload)]);
  }
}
function decodeVal(t, c) {
  switch (t.tag) {
    case "bool":
      return truth(expectTag(c, "bool").value);
    case "u64":
      return u642(expectTag(c, "uint").value);
    case "u256":
      return { tag: "u256", n: bytesToU256(expectTag(c, "bytes").value) };
    case "bytes32":
      return digest2(fixedBytes(expectTag(c, "bytes").value));
    case "bytes": {
      const b = expectTag(c, "bytes").value;
      return b.length <= t.maxLen ? { tag: "bytes", b } : invalid();
    }
    case "option": {
      if (c.tag === "null") return none;
      const a = expectTag(c, "array").items;
      if (a.length !== 2 || expectTag(a[0], "uint").value !== 1n) invalid();
      return some(decodeVal(t.inner, a[1]));
    }
    case "vec": {
      const a = expectTag(c, "array").items;
      if (a.length > t.maxLen) invalid();
      return vector(a.map((x) => decodeVal(t.elem, x)));
    }
    case "record": {
      const fields2 = asRecord(c);
      if (Object.keys(fields2).length !== t.fields.length) invalid();
      return { tag: "record", names: t.fields.map(([k]) => k), fields: t.fields.map(([k, ty]) => decodeVal(ty, fields2[k])) };
    }
    case "variant": {
      const items = expectTag(c, "array").items;
      const name = expectTag(items[0], "text").value;
      const tagIdx = t.cases.findIndex(([k]) => k === name);
      if (items.length !== 2 || tagIdx < 0) invalid();
      return { tag: "variant", name, tagIdx, payload: decodeVal(t.cases[tagIdx][1], items[1]) };
    }
    case "outcome":
      return invalid();
  }
}
function decodeDatum(t, raw2) {
  try {
    return decodeVal(t, decodeLedgerCbor(raw2, 4096));
  } catch {
    return null;
  }
}
function targetValue(ctx) {
  const name = { input: "Input", outputInit: "OutputInit", resourceDelta: "ResourceDelta", withdrawal: "Withdrawal", grant: "Grant", revocation: "Revocation" }[ctx.target.tag];
  return decodeVal(TargetView, array([text(name), uint(ctx.target.idx)]));
}
function encodeTransitionContext(ctx) {
  const views = [
    [ctx.inputs, ObjectView, 32],
    [ctx.refInputs, ObjectView, 32],
    [ctx.outputs, OutputView, 32],
    [ctx.resourceDeltas, ResourceDeltaView, 16],
    [ctx.imports, ImportView, 8],
    [ctx.statements, StatementView, MAX_TX_STATEMENTS],
    [ctx.acts, ActView, MAX_TX_ACTS],
    [ctx.accounts, AccountView, MAX_TX_ACCOUNTS]
  ];
  if (ctx.signers.length > 16 || ctx.caps.length > MAX_CAPS_SNAPSHOT) invalid();
  const collections = views.map(([xs, t, n]) => {
    if (xs.length > n) invalid();
    return array(xs.map((x) => {
      const encoded2 = encodeVal(x);
      decodeVal(t, encoded2);
      return encoded2;
    }));
  });
  return encodeLedgerCbor(array([
    encodeVal(targetValue(ctx)),
    encodeVal(ctx.redeemerVal),
    encodeVal(ctx.targetDatumVal),
    ...[ctx.logId, ctx.domainIdHash, ctx.txId, ctx.planId, ctx.programRef].map((b) => bytes(fixedBytes(b))),
    uint(ctx.authorityCutMs),
    uint(ctx.effectiveTimeMs),
    ...collections,
    array(ctx.signers.map((id) => bytes(fixedBytes(id)))),
    array(ctx.caps.map(([id, tag]) => {
      if (tag.length > 64) invalid();
      return array([bytes(fixedBytes(id)), bytes(tag)]);
    }))
  ]), MAX_ENCODED_CONTEXT_BYTES);
}
function valEqWork(a, b) {
  return BigInt(Math.max(encodeLedgerCbor(encodeVal(a)).length, encodeLedgerCbor(encodeVal(b)).length));
}
var ok = (value2) => ({ tag: "ok", value: value2 });
var typeErr = { tag: "typeErr" };
function interpret(ctx, env, e, charge) {
  charge?.(e.tag === "mulDivFloor" ? 4n : 1n);
  const run = (x, ...bindings) => interpret(ctx, bindings.length ? [...bindings, ...env] : env, x, charge);
  function read(x) {
    const r = run(x);
    return r.tag === "ok" ? r.value : invalid();
  }
  switch (e.tag) {
    case "litBool":
      return ok(truth(e.b));
    case "litU64":
      return ok(u642(e.n));
    case "litU256":
      return ok({ tag: "u256", n: e.n });
    case "litBytes32":
      return ok(digest2(e.b));
    case "litBytes":
      return ok({ tag: "bytes", b: e.b });
    case "var":
      return env[e.idx] ? ok(env[e.idx]) : typeErr;
    case "letBind": {
      const v = run(e.e1);
      return v.tag === "ok" ? run(e.body, v.value) : v;
    }
    case "ite": {
      const c = read(e.cond);
      return c.tag === "bool" ? run(c.b ? e.thenE : e.elseE) : typeErr;
    }
    case "matchOption": {
      const v = read(e.scrutinee);
      return v.tag === "none" ? run(e.noneE) : v.tag === "some" ? run(e.someBody, v.value) : typeErr;
    }
    case "matchVariant": {
      const v = read(e.scrutinee);
      if (v.tag !== "variant") return typeErr;
      const branch = e.branches[v.tagIdx];
      return branch ? run(branch, v.payload) : typeErr;
    }
    case "noneOf":
      return ok(none);
    case "someOf":
      return ok(some(read(e.e)));
    case "mkRecord":
      return e.ty.tag === "record" ? ok({ tag: "record", names: e.ty.fields.map(([k]) => k), fields: e.fields.map(read) }) : typeErr;
    case "getField": {
      const v = read(e.recE);
      return v.tag === "record" && v.fields[e.fieldIdx] ? ok(v.fields[e.fieldIdx]) : typeErr;
    }
    case "mkVariant": {
      if (e.variantTy.tag !== "variant") return typeErr;
      const c = e.variantTy.cases[e.tagIdx];
      return c ? ok({ tag: "variant", name: c[0], tagIdx: e.tagIdx, payload: read(e.payloadE) }) : typeErr;
    }
    case "emptyVec":
      return ok(vector([]));
    case "vecLen":
    case "vecGet":
    case "fold": {
      const v = read(e.vecE);
      if (v.tag !== "vec") return typeErr;
      if (e.tag === "vecLen") return ok(u642(BigInt(v.elems.length)));
      if (e.tag === "vecGet") {
        const i = read(e.idxE);
        if (i.tag !== "u64") return typeErr;
        const x = v.elems[Number(i.n)];
        return ok(x ? some(x) : none);
      }
      let acc = read(e.initE);
      for (const item of v.elems) {
        charge?.(2n);
        const step = run(e.stepBody, item, acc);
        if (step.tag !== "ok") return step;
        acc = step.value;
      }
      return ok(acc);
    }
    case "not":
    case "and":
    case "or": {
      const a = read(e.a);
      if (a.tag !== "bool") return typeErr;
      if (e.tag === "not") return ok(truth(!a.b));
      return e.tag === "and" === a.b ? run(e.b) : ok(a);
    }
    case "eq": {
      const a = read(e.a), b = read(e.b);
      charge?.(valEqWork(a, b));
      return ok(truth(a.tag === b.tag && equalBytes(encodeLedgerCbor(encodeVal(a)), encodeLedgerCbor(encodeVal(b)))));
    }
    case "widenU64ToU256": {
      const a = read(e.e);
      return a.tag === "u64" ? ok({ tag: "u256", n: a.n }) : typeErr;
    }
    case "lt":
    case "le":
    case "addChecked":
    case "subChecked":
    case "mulChecked":
    case "divFloor":
    case "mulDivFloor": {
      const a = read(e.a), b = read(e.b);
      if (!("n" in a) || !("n" in b) || a.tag !== b.tag) return typeErr;
      let n;
      switch (e.tag) {
        case "lt":
          return ok(truth(a.n < b.n));
        case "le":
          return ok(truth(a.n <= b.n));
        case "addChecked":
          n = a.n + b.n;
          break;
        case "subChecked":
          n = a.n - b.n;
          break;
        case "mulChecked":
          n = a.n * b.n;
          break;
        case "divFloor":
          if (b.n === 0n) return ok(none);
          n = a.n / b.n;
          break;
        case "mulDivFloor": {
          const d = read(e.denom);
          if (!("n" in d) || d.tag !== a.tag) return typeErr;
          if (d.n === 0n) return ok(none);
          n = a.n * b.n / d.n;
          break;
        }
      }
      return ok(n < 0n || n > (a.tag === "u64" ? U64_MAX : U256_MAX) ? none : some({ tag: a.tag, n }));
    }
    case "sha256": {
      const v = read(e.bytesE);
      if (v.tag !== "bytes" && v.tag !== "bytes32") return typeErr;
      charge?.(16n * BigInt(v.tag === "bytes32" ? 1 : Math.ceil(v.b.length / 64) + 1));
      return ok(digest2(sha256(v.b)));
    }
    case "encodeCanonical": {
      const b = encodeLedgerCbor(encodeVal(read(e.e)), 4096);
      charge?.(BigInt(b.length));
      return ok({ tag: "bytes", b });
    }
    case "decodeDatum": {
      const v = read(e.bytesE);
      if (v.tag !== "bytes") return typeErr;
      charge?.(2n * BigInt(v.b.length));
      const x = decodeDatum(e.targetTy, v.b);
      return ok(x ? some(x) : none);
    }
    case "ctxTarget":
      return ok(targetValue(ctx));
    case "ctxRedeemer":
      return ok(ctx.redeemerVal);
    case "ctxInputs":
      return ok(vector(ctx.inputs));
    case "ctxRefInputs":
      return ok(vector(ctx.refInputs));
    case "ctxOutputs":
      return ok(vector(ctx.outputs));
    case "ctxSigners":
      return ok(vector(ctx.signers.map(digest2)));
    case "ctxResourceDeltas":
      return ok(vector(ctx.resourceDeltas));
    case "ctxImports":
      return ok(vector(ctx.imports));
    case "ctxStatements":
      return ok(vector(ctx.statements));
    case "ctxActs":
      return ok(vector(ctx.acts));
    case "ctxAccounts":
      return ok(vector(ctx.accounts));
    case "ctxEffectiveTimeMs":
      return ok(u642(ctx.effectiveTimeMs));
    case "ctxAuthorityCutMs":
      return ok(u642(ctx.authorityCutMs));
    case "ctxTxId":
      return ok(digest2(ctx.txId));
    case "ctxPlanId":
      return ok(digest2(ctx.planId));
    case "ctxProgramRef":
      return ok(digest2(ctx.programRef));
    case "ctxDomainIdHash":
      return ok(digest2(ctx.domainIdHash));
    case "ctxLogId":
      return ok(digest2(ctx.logId));
    case "ctxHasCap": {
      const id = read(e.principalE), tag = read(e.capTagE);
      if (id.tag !== "bytes32" || tag.tag !== "bytes") return typeErr;
      charge?.(BigInt(ctx.caps.length));
      return ok(truth(ctx.caps.some(([p, t]) => equalBytes(id.b, p) && equalBytes(tag.b, t))));
    }
    case "accept":
      return { tag: "done", outcome: { tag: "accept" } };
    case "reject":
      return { tag: "done", outcome: { tag: "reject", code: e.code } };
  }
}
function runProgram(p, ctx, limit2 = U64_MAX) {
  checkProgram(p);
  encodeTransitionContext(ctx);
  let steps = 0n;
  const exhausted = /* @__PURE__ */ Symbol();
  try {
    const result = interpret(ctx, [ctx.redeemerVal, ctx.targetDatumVal], p.body, (n) => {
      steps += n;
      if (steps > limit2) throw exhausted;
    });
    return { result, steps };
  } catch (error) {
    if (error !== exhausted) throw error;
    return { result: { tag: "fuelExhausted" }, steps: limit2 };
  }
}

export {
  sha256,
  toHex,
  fromHex,
  fixedBytes,
  uint32be,
  encodeUtf8LenPrefixed,
  hashDomain,
  prefixedHash,
  principalId,
  resourceId,
  freshObjectId,
  sigPayload,
  effectId,
  effectPayloadDigest,
  compareBytes,
  concatBytes2 as concatBytes,
  equalBytes,
  utf82 as utf8,
  U256_MAX,
  U64_MAX,
  checkedUint,
  checkedU256,
  addU256,
  subU256,
  cmpU256,
  u256ToBytes,
  bytesToU256,
  MAX_CBOR_DEPTH,
  MAX_CBOR_BYTES,
  MAX_PART_BYTES,
  uint,
  bytes,
  text,
  bool,
  nil,
  array,
  map,
  record,
  toCbor,
  asRecord,
  expectTag,
  encodeLedgerCbor,
  decodeLedgerCbor,
  isUnits,
  quantity,
  MAX_DELEGATION_DEPTH,
  MAX_SCOPE_BYTES,
  encodeResourceDescriptor,
  encodeSupplyRecord,
  encodeGrantRecord,
  encodeAccountRecord,
  encodeCapability,
  encodeVersionedObject,
  encodeIntentBody,
  encodeTransitionIntent,
  encodeStatementCore,
  encodeSignedStatement,
  OBJECT_PRINCIPAL,
  objectPrincipal,
  txId,
  planId,
  statementType,
  statementDigest,
  requestKey,
  decodeIntentBody,
  decodeTransitionIntent,
  decodeVersionedObject,
  decodeSignedStatement,
  decodeResourceDescriptor,
  decodeSupplyRecord,
  decodeConsumedMarker,
  decodeGrantRecord,
  decodeAccountRecord,
  decodeUnitMarker,
  certificateRefBytes,
  finalCutOf,
  verifyFinalCuts,
  HostFaultError,
  encodeExecutionFrontier,
  encodeInputFrontier,
  executionFrontierHash,
  inputFrontierHash,
  exportPayloadDigest,
  exportId,
  COMMITTEE,
  MAX_COMMITTEE,
  committeeConfigHash,
  settlementCommitPreimage,
  executionAttestationPreimage,
  isVerifiedClaim,
  verifyMLDSA65Sync,
  validateCommitteeConfig,
  verifySettlementQC,
  settlementQC,
  committeeOf,
  computationBinding,
  evaluateLocalAcceptancePolicy,
  evaluateClosedAdmissionPolicy,
  POLICY_DRAFT_LOCAL,
  POLICY_COLLAB_CONVERGED,
  POLICY_FINAL_CHECKPOINT_TRUSTED,
  POLICY_FINAL_PREFIX,
  POLICY_COMMITTEE_ATTESTED,
  POLICY_FOREIGN_EXPORT,
  POLICY_PARANOID_REPLAY,
  POLICY_SETTLED_EFFECT,
  decodeSettlementQC,
  verifyInputQC,
  verifyCertifiedExport,
  encodeClaimBundle,
  installMLDSA65Module,
  mldsa65PublicKeyFromSeedSync,
  signMLDSA65Sync,
  IMPORT,
  importId,
  importIdOf,
  encodeLedgerImport,
  decodeLedgerImport,
  anchorPolicyProblem,
  decideAnchorFinality,
  committeePolicy,
  notaryPolicy,
  signAnchorStatement,
  verifyAnchorStatement,
  anchorStatementHash,
  KERNEL,
  encodeLedgerRules,
  decodeLedgerRules,
  rulesHash,
  encodeTransaction,
  decodeTransaction,
  transactionHash,
  encodeStepInput,
  decodeStepInput,
  stepEffectId,
  stepInputHash,
  stepsRoot,
  stepPath,
  isStep,
  FINDING,
  encodeFinding,
  decodeFinding,
  encodeEvidence,
  decodeEvidence,
  MAX_DATUM_BYTES,
  MAX_TX_INPUTS,
  MAX_TX_REFS,
  MAX_TX_OUTPUTS,
  MAX_TX_DELTAS,
  MAX_TX_SIGNERS,
  MAX_TX_IMPORTS,
  MAX_TX_STATEMENTS,
  MAX_TX_ACTS,
  MAX_TX_WITHDRAWALS,
  MAX_TX_ACCOUNTS,
  MAX_ENTRY_UNITS,
  Bool,
  U64Ty,
  U256Ty,
  Bytes32Ty,
  OutcomeTy,
  bytesTy,
  option,
  vec,
  recordTy,
  variantTy,
  UnitTy,
  ResourceEntryView,
  ObjectView,
  OutputView,
  ResourceDeltaView,
  StatementView,
  ActView,
  AccountView,
  ImportNameTy,
  ImportView,
  contextTypes,
  maxSerializedSize,
  checkProgram,
  encodeProgram,
  decodeProgram,
  programRef,
  decodeVal,
  decodeDatum,
  encodeTransitionContext,
  runProgram
};
