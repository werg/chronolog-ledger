import {
  CRL_INTERPRETER_REF,
  CRL_INTERPRETER_SHA256,
  CRL_PROFILE,
  CRL_REGISTRY_NAME,
  CrlWasmInterpreter,
  GATED,
  LEDGER_BUILTINS,
  LEDGER_FACT_FUEL,
  LedgerSession,
  MAX_GENESIS_BYTES,
  VOTERS,
  assertFloatFreeWasm,
  changeVoters,
  handToVoters,
  intentMessage,
  ledgerRegistration,
  loadDefaultCrlInterpreter,
  putContent,
  transitionPayload,
  voterGroup,
  votersNeeded
} from "./chunks/chunk-WDUZ5YVW.mjs";
import {
  LEDGER_DOMAIN,
  ledgerPageTopics
} from "./chunks/chunk-EO3KQU3G.mjs";
import {
  CRL_ARENA_EXHAUSTED,
  LEDGER_STATE_FORMAT,
  LedgerState,
  MissingTableNode,
  Rejection,
  encodeCrlRequest,
  executeTransition,
  ledgerStateRoot,
  recordReads,
  witnessTables
} from "./chunks/chunk-HDNAO7TP.mjs";
import {
  MAX_CBOR_BYTES,
  U64_MAX,
  array,
  asRecord,
  checkedUint,
  committeeConfigHash,
  committeeOf,
  decideAnchorFinality,
  decodeLedgerCbor,
  encodeLedgerCbor,
  encodeProgram,
  encodeTransitionContext,
  equalBytes,
  executionAttestationPreimage,
  executionFrontierHash,
  expectTag,
  fixedBytes,
  fromHex,
  prefixedHash,
  principalId,
  settlementQC,
  sha256,
  signMLDSA65Sync,
  text,
  toCbor,
  toHex,
  uint
} from "./chunks/chunk-NFRWPEOV.mjs";

// packages/runtime/src/witness.ts
import { commandRequestKey } from "@chronolog/peer-session/effects";
var encode = (x) => encodeLedgerCbor(toCbor(x));
var format = "chronolog-ledger-witness/v4";
var ref = (root) => "cas:sha256-" + toHex(root);
var witnessStateDigest = (w) => w.root;
var effectRequestKey = (request) => fromHex(commandRequestKey(request));
var effectsDigest = (effects) => prefixedHash("chronolog-ledger/effects/v3", encode(effects.map((e) => [fromHex(e.id), e.topic, e.payload])));
function encodeLedgerWitness(witness) {
  return encode(witness);
}
function unpack(v) {
  switch (v.tag) {
    case "null":
      return null;
    case "array":
      return v.items.map(unpack);
    case "map":
      return Object.fromEntries(Object.entries(asRecord(v)).map(([k, x]) => [k, unpack(x)]));
    default:
      return v.value;
  }
}
function decodeLedgerWitness(raw) {
  const w = unpack(decodeLedgerCbor(raw));
  if (w === null || typeof w !== "object" || w.format !== format || !(w.root instanceof Uint8Array) || !Array.isArray(w.nodes) || !w.nodes.every((n) => n !== null && typeof n === "object" && n.bytes instanceof Uint8Array && Array.isArray(n.links) && n.links.every((l) => l instanceof Uint8Array)) || !equalBytes(encodeLedgerWitness(w), raw))
    throw new TypeError("invalid ledger witness");
  return w;
}
function witnessReads(state, read) {
  const nodes = recordReads(state, read);
  return { format, root: ledgerStateRoot(state.fork()), nodes };
}
var generateTransitionWitness = (state, intent, ctx) => witnessReads(state, (tables) => {
  const result = executeTransition(tables, intent, ctx);
  if (result.ok) result.state.tablesRoot();
});
function openWitness(pre, w) {
  check(w.format === format && equalBytes(fixedBytes(w.root), fixedBytes(pre.stateDigest)), "ERR_PRESTATE_HEADER_MISMATCH");
  check(Array.isArray(w.nodes));
  return new LedgerState(fixedBytes(pre.logId), pre.domainId, { format: LEDGER_STATE_FORMAT, tables: ref(w.root) }, witnessTables(w.nodes));
}
function check(condition, code = "WITNESS_INCOMPLETE") {
  if (!condition) throw new Rejection(code);
}
function verify(pre, w, intent, ctx) {
  let witnessBytes;
  try {
    witnessBytes = encodeLedgerWitness(w).length;
  } catch (error) {
    if (error instanceof RangeError && error.message === "CBOR byte cap") throw new Rejection("WITNESS_BUDGET_EXCEEDED");
    throw error;
  }
  check(witnessBytes <= (ctx.maxWitnessBytes ?? MAX_CBOR_BYTES), "WITNESS_BUDGET_EXCEEDED");
  const state = openWitness(pre, w);
  const result = executeTransition(state, intent, ctx);
  if (!result.ok) return { ok: false, code: result.code, stage: result.stage };
  return {
    ok: true,
    postStateDigest: ledgerStateRoot(result.state),
    txId: result.txId,
    effects: result.effects,
    fuelUsed: result.fuelUsed,
    witnessBytes
  };
}
function verifyStep(pre, witness, intent, ctx) {
  try {
    return verify(pre, witness, intent, ctx);
  } catch (error) {
    if (error instanceof Rejection) return { ok: false, code: error.code, stage: 0 };
    if (error instanceof MissingTableNode || error instanceof TypeError || error instanceof RangeError)
      return { ok: false, code: "WITNESS_INCOMPLETE", stage: 0 };
    throw error;
  }
}

// packages/runtime/src/proof-backend.ts
import { applicationEffectId } from "@chronolog/peer-session/effects";
var encode2 = (x) => encodeLedgerCbor(toCbor(x));
var digest = (x) => sha256(encode2(x));
function requireRule(condition, code) {
  if (!condition) throw new Rejection(code);
}
var fail = (code) => ({ ok: false, code });
var mismatch = "CORROBORATION_BINDING_MISMATCH";
var soundness = /* @__PURE__ */ new Set([
  "transparent-pq-128",
  "transparent-pq-conjectured",
  "transparent-classical-96",
  "custom-qualified"
]);
var isDigest = (x) => x instanceof Uint8Array && x.length === 32;
var fuelValid = (n) => typeof n === "bigint" && n >= 0n && n <= U64_MAX;
function matches(a, b) {
  return a.backendId === b.backendId && a.securityProfile === b.securityProfile && a.soundnessModel === b.soundnessModel && isDigest(b.relationId) && equalBytes(a.relationId, b.relationId) && isDigest(b.verifierDigest) && equalBytes(a.verifierDigest, b.verifierDigest) && isDigest(b.imageDigest) && equalBytes(a.imageDigest, b.imageDigest);
}
function copyDescriptor(d) {
  const { backendId, securityProfile, soundnessModel, relationId, verifierDigest, imageDigest } = d;
  return {
    backendId,
    securityProfile,
    soundnessModel,
    relationId: new Uint8Array(relationId),
    verifierDigest: new Uint8Array(verifierDigest),
    imageDigest: new Uint8Array(imageDigest)
  };
}
var bytes32 = (x) => new Uint8Array(fixedBytes(x));
function copyStatement(s) {
  if (typeof s.domainId !== "string") throw new TypeError("ledger step statement");
  let cut = null;
  if (s.cut !== null) {
    if (typeof s.cut.domain !== "string") throw new TypeError("ledger step cut");
    cut = { logId: bytes32(s.cut.logId), domain: s.cut.domain, throughMs: checkedUint(s.cut.throughMs) };
  }
  return {
    logId: bytes32(s.logId),
    domainId: s.domainId,
    factId: bytes32(s.factId),
    txId: bytes32(s.txId),
    preStateDigest: bytes32(s.preStateDigest),
    postStateDigest: bytes32(s.postStateDigest),
    statementFuelUsed: checkedUint(s.statementFuelUsed),
    interpreterDigest: bytes32(s.interpreterDigest),
    effectRequestKey: bytes32(s.effectRequestKey),
    effectsDigest: bytes32(s.effectsDigest),
    cut
  };
}
function ledgerStepBinding(statement) {
  const s = copyStatement(statement);
  const inputFrontierHash = prefixedHash(
    "chronolog-ledger/step-input/v3",
    encode2([s.cut, s.factId, s.txId, s.preStateDigest, s.effectRequestKey])
  );
  return {
    logId: s.logId,
    domainId: s.domainId,
    contractHash: null,
    programHash: prefixedHash("chronolog-ledger/step-program/v2", s.interpreterDigest),
    configHash: digest([]),
    inputFrontierHash,
    executionFrontierHash: executionFrontierHash({
      inputFrontierHash,
      domainStateRoot: s.postStateDigest,
      statementFuelUsed: s.statementFuelUsed
    }),
    claimedOutputDigest: s.effectsDigest,
    dependencyCommitmentsDigest: digest([])
  };
}
function ledgerProofPublicInputs(descriptor, statement) {
  const s = copyStatement(statement);
  return encode2([copyDescriptor(descriptor), s, ledgerStepBinding(s)]);
}
var LedgerProofBackendRegistry = class {
  #backends = /* @__PURE__ */ new Map();
  register(backend) {
    const d = backend.descriptor;
    if (typeof d.backendId !== "string" || !d.backendId.trim() || typeof d.securityProfile !== "string" || !d.securityProfile.trim() || !soundness.has(d.soundnessModel) || !isDigest(d.relationId) || !isDigest(d.verifierDigest) || !isDigest(d.imageDigest) || typeof backend.verify !== "function")
      throw new TypeError("PROOF_BACKEND_INVALID");
    if (this.#backends.has(d.backendId)) throw new TypeError("PROOF_BACKEND_ALREADY_REGISTERED");
    const descriptor = copyDescriptor(d);
    const verify2 = backend.verify.bind(backend);
    this.#backends.set(d.backendId, {
      descriptor,
      verify: (...args) => matches(descriptor, backend.descriptor) ? verify2(...args) : fail("PROOF_BACKEND_MISMATCH")
    });
  }
  get(backendId) {
    const backend = this.#backends.get(backendId);
    return backend && { descriptor: copyDescriptor(backend.descriptor), verify: backend.verify };
  }
  qualifiedDescriptors() {
    return new Map(Array.from(this.#backends, ([id, backend]) => [id, copyDescriptor(backend.descriptor)]));
  }
  /** Verifies computation only. The caller separately verifies ordering, authority,
   * availability and the provenance of the pre-state. */
  verifyValidityProofExecution(statement, receipt, pins) {
    const { expected, preStateDigest, fuelBudget } = pins;
    const backend = this.#backends.get(receipt.backendId);
    if (!backend) return fail("PROOF_BACKEND_UNKNOWN");
    const d = backend.descriptor;
    if (!matches(d, expected)) return fail("PROOF_BACKEND_MISMATCH");
    if (!isDigest(receipt.relationId) || !equalBytes(d.relationId, receipt.relationId)) return fail("PROOF_RELATION_MISMATCH");
    if (!fuelValid(fuelBudget)) return fail("PROOF_FUEL_INVALID");
    if (Object.keys(receipt).length !== 5 || !isDigest(receipt.publicJournalDigest) || !isDigest(receipt.receiptDigest) || !(receipt.receiptCbor instanceof Uint8Array) || receipt.receiptCbor.length > MAX_CBOR_BYTES || !equalBytes(sha256(receipt.receiptCbor), receipt.receiptDigest)) return fail("PROOF_RECEIPT_INVALID");
    let binding, inputs;
    try {
      const s = copyStatement(statement);
      if (!isDigest(preStateDigest) || !equalBytes(s.preStateDigest, preStateDigest)) return fail(mismatch);
      binding = ledgerStepBinding(s);
      inputs = ledgerProofPublicInputs(d, s);
    } catch (error) {
      if (error instanceof TypeError || error instanceof RangeError) return fail(mismatch);
      throw error;
    }
    const publicJournalDigest = sha256(inputs);
    if (!equalBytes(publicJournalDigest, receipt.publicJournalDigest)) return fail(mismatch);
    const receiptDigest = new Uint8Array(receipt.receiptDigest);
    const result = backend.verify(structuredClone(receipt), new Uint8Array(d.relationId), inputs, fuelBudget);
    if (!result.ok) return result;
    if (!fuelValid(result.fuelUsed) || result.fuelUsed > fuelBudget) return fail("PROOF_FUEL_INVALID");
    if (!isDigest(result.publicJournalDigest) || !equalBytes(result.publicJournalDigest, publicJournalDigest)) return fail(mismatch);
    return { ok: true, fuelUsed: result.fuelUsed, fact: {
      kind: "validity-proven",
      ...copyDescriptor(d),
      binding,
      publicJournalDigest,
      receiptDigest
    } };
  }
};
function createReferenceStepProofBackend(options) {
  const { wasmBytes, domainId, simulatedSoundness } = options;
  const logId = bytes32(options.logId), intent = structuredClone(options.intent), cut = options.cut ?? null;
  const c = options.context;
  const context = {
    ...c,
    factId: bytes32(c.factId),
    authority: structuredClone(c.authority),
    ...c.statements && { statements: structuredClone(c.statements) }
  };
  const request = {
    logId: options.request.logId,
    topic: options.request.topic,
    partition: options.request.partition,
    author: options.request.author,
    commandId: options.request.commandId
  };
  let requestKey;
  try {
    requestKey = effectRequestKey(request);
  } catch {
    throw new Rejection("PROOF_STEP_INVALID");
  }
  requireRule(equalBytes(intent.body.logId, logId) && intent.body.domainId === domainId && request.logId === toHex(logId) && checkedUint(context.remainingStatementFuel) > 0n, "PROOF_STEP_INVALID");
  const interpreter = new CrlWasmInterpreter(wasmBytes, CRL_INTERPRETER_SHA256);
  const interpreterDigest = fromHex(CRL_INTERPRETER_SHA256);
  const descriptor = {
    backendId: "reference-step",
    securityProfile: "test-only-witness-reexecution",
    soundnessModel: simulatedSoundness,
    relationId: digest(["chronolog-ledger/step/v4"]),
    verifierDigest: interpreterDigest.slice(),
    imageDigest: interpreterDigest.slice()
  };
  function run(witness, budget) {
    requireRule(fuelValid(budget) && budget > 0n, "PROOF_FUEL_INVALID");
    const pre = { logId, domainId, stateDigest: witnessStateDigest(witness) };
    let remaining = budget, budgetExceeded = false;
    const wasmInterpreter = {
      runProgram(program, view, redeemer, limit) {
        const cap = limit < remaining ? limit : remaining;
        const result = interpreter.runProgram(program, view, redeemer, cap);
        if (result.result.tag === "fuelExhausted" && remaining < limit) budgetExceeded = true;
        remaining -= result.steps;
        return result;
      }
    };
    let step;
    try {
      step = verifyStep(pre, witness, intent, { ...context, wasmInterpreter, effectId: (slot) => applicationEffectId(request, slot) });
    } catch (err) {
      if (budgetExceeded) throw new Rejection("PROOF_FUEL_INVALID");
      throw err;
    }
    if (budgetExceeded) throw new Rejection("PROOF_FUEL_INVALID");
    if (!step.ok) throw new Rejection(step.code === "predicate:fuel_exhausted" ? "PROOF_FUEL_INVALID" : step.code);
    const statement = {
      logId,
      domainId,
      factId: context.factId,
      txId: step.txId,
      preStateDigest: pre.stateDigest,
      postStateDigest: step.postStateDigest,
      statementFuelUsed: step.fuelUsed,
      interpreterDigest,
      effectRequestKey: requestKey,
      effectsDigest: effectsDigest(step.effects),
      cut
    };
    return { statement, inputs: ledgerProofPublicInputs(descriptor, statement), fuelUsed: step.fuelUsed };
  }
  return {
    get descriptor() {
      return copyDescriptor(descriptor);
    },
    prove(witness) {
      const { statement, inputs } = run(witness, U64_MAX);
      const publicJournalDigest = sha256(inputs);
      const receiptCbor = encode2([publicJournalDigest, encodeLedgerWitness(witness)]);
      return { statement, receipt: {
        backendId: descriptor.backendId,
        relationId: descriptor.relationId.slice(),
        publicJournalDigest,
        receiptCbor,
        receiptDigest: sha256(receiptCbor)
      } };
    },
    verify(receipt, relation, publicInputs, fuelBudget) {
      try {
        if (receipt.backendId !== descriptor.backendId || !equalBytes(relation, descriptor.relationId) || !equalBytes(receipt.relationId, relation)) return fail("PROOF_RELATION_MISMATCH");
        if (!equalBytes(sha256(receipt.receiptCbor), receipt.receiptDigest)) return fail("PROOF_RECEIPT_INVALID");
        const tuple = expectTag(decodeLedgerCbor(receipt.receiptCbor), "array").items;
        if (tuple.length !== 2) return fail("PROOF_RECEIPT_INVALID");
        const publicJournalDigest = sha256(publicInputs);
        if (!equalBytes(expectTag(tuple[0], "bytes").value, publicJournalDigest) || !equalBytes(receipt.publicJournalDigest, publicJournalDigest)) return fail(mismatch);
        const witness = decodeLedgerWitness(expectTag(tuple[1], "bytes").value);
        const result = run(witness, fuelBudget);
        if (!equalBytes(result.inputs, publicInputs)) return fail(mismatch);
        return { ok: true, publicJournalDigest, fuelUsed: result.fuelUsed };
      } catch (error) {
        if (error instanceof Rejection) return fail(error.code);
        if (error instanceof TypeError || error instanceof RangeError) return fail("PROOF_RECEIPT_INVALID");
        throw error;
      }
    }
  };
}

// packages/runtime/src/content.packaged.ts
import { readFile } from "node:fs/promises";
var content;
function loadLedgerContent() {
  content ??= (async () => {
    const [program, interpreter] = await Promise.all(["ledger-program.mjs", "crl_interpreter.wasm"].map(async (name) => new Uint8Array(await readFile(new URL("./content/" + name, import.meta.url)))));
    if (toHex(sha256(interpreter)) !== CRL_INTERPRETER_SHA256) throw new Error("CRL interpreter digest mismatch");
    return { program, interpreter };
  })();
  return content;
}

// packages/runtime/src/replica.ts
import {
  buildLogGenesis,
  createBuiltinRuntime,
  encodeCheckpointBundle,
  isSequencePolicy,
  LogSession,
  signCheckpointClaim,
  sqliteProvider,
  STANDARD_USES
} from "@chronolog/peer-session";
import { ContentAddressedStore, decodeCasNode, MemoryBytesStore, QuickJsSandbox } from "@chronolog/peer-session/kernel";
import {
  admitAs,
  checkpointStateRoot,
  createLogIdentity,
  decodeCheckpointBundle,
  encodeCheckpointBundle as encodeCheckpointBundle2,
  reconcilePeerSessions,
  signCheckpointClaim as signCheckpointClaim2,
  verifyCheckpointClaim
} from "@chronolog/peer-session";
function createLedgerLog(options) {
  const domain = options.domain ?? LEDGER_DOMAIN, ledgerFinality = options.ledgerFinality ?? options.finality;
  const uses = isSequencePolicy(ledgerFinality) ? [...STANDARD_USES, ledgerFinality.kind] : STANDARD_USES;
  return buildLogGenesis({
    creator: options.creator,
    createdAtMs: options.createdAtMs,
    finality: options.authorityFinality ?? options.finality,
    grants: options.grants ?? [],
    domains: [
      {
        domain,
        topics: ["ledger", "effects"],
        isDefaultDomain: true,
        factFuel: options.factFuel ?? LEDGER_FACT_FUEL,
        finality: ledgerFinality
      },
      ...(options.domains ?? []).map((d) => ({ finality: options.finality, ...d, isDefaultDomain: false }))
    ],
    initialAuthority: [
      ...ledgerRegistration(domain, { uses, seal: options.seal ?? true }),
      ...options.initialAuthority ?? [],
      ...voterGroup(options.voters ?? [])
    ]
  });
}
var hostless = (session, genesis, cas, domain) => ({
  session,
  genesis,
  cas,
  async preview(part, write) {
    const { outcomes, topicStates } = await session.simulateCommand({ domain, parts: [part], ...write });
    return outcomes[0]?.status === "accepted" ? topicStates[part.topic] : null;
  },
  async write([first, ...more], write) {
    return (await session.authorCommand({ domain, ...first, ...write, ...more.length ? { more } : {} })).factId;
  }
});
async function openLedger(options) {
  const domain = options.domain ?? LEDGER_DOMAIN;
  const cas = new ContentAddressedStore({ store: options.store ?? new MemoryBytesStore() });
  const content2 = options.content ?? await loadLedgerContent();
  await putContent(cas, content2);
  const sandbox = new QuickJsSandbox({ builtins: createBuiltinRuntime({ providers: [sqliteProvider()] }) });
  const session = await LogSession.open({
    logId: options.genesis.logId,
    genesis: options.genesis,
    identity: options.identity,
    domains: options.genesis.domains,
    modules: { cas, sandbox },
    ...options.now !== void 0 ? { now: options.now } : {},
    ...options.store !== void 0 ? { store: options.store } : {}
  });
  return LedgerSession.over(hostless(session, options.genesis, cas, domain), { domain, content: content2 });
}
async function installLedgerCheckpoint(source, target, signer) {
  const bundle = await source.exportCheckpoint();
  if (!bundle) throw new Error("CHECKPOINT_NOT_FINAL");
  const claim = signCheckpointClaim(signer, {
    logId: source.session.logId,
    domain: source.domain,
    throughMs: bundle.header.throughMs,
    stateRoot: bundle.stateRoot
  });
  const bytes = encodeCheckpointBundle(bundle);
  const authority = source.session.heldFacts("authority");
  if (!authority) throw new Error("CHECKPOINT_AUTHORITY_HISTORY_MISSING");
  await target.session.ingestPeerFacts("authority", authority);
  await target.session.ingestPeerAnchors("authority", source.session.anchorStatements("authority"));
  target.requireRegistered();
  target.requireRegistered(Math.max(claim.throughMs, bundle.header.sequence?.authorityMs ?? claim.throughMs));
  const result = await target.session.installCheckpoints([{ checkpoint: { throughMs: claim.throughMs, stateRoot: claim.stateRoot, claim }, bundle: bytes }]);
  if (result.installed.includes(source.domain)) await copyContent(source.cas, target.cas, bundle.externalPublicRoots);
  return { ...result, claim, bundle: bytes };
}
async function copyContent(from, to, roots) {
  const nodes = await from.collectSubgraph(roots, { allowedPartition: "public", maxNodes: CONTENT_MAX_NODES, maxBytes: CONTENT_MAX_BYTES });
  const held = new Set(nodes.map((n) => n.hash));
  if (![...roots, ...nodes.flatMap((n) => decodeCasNode(n.bytes).links)].every((h) => held.has(h))) throw new Error("CHECKPOINT_CONTENT_INCOMPLETE");
  await to.putManyVerified(nodes);
}
var CONTENT_MAX_NODES = 1 << 20;
var CONTENT_MAX_BYTES = 256 << 20;

// packages/runtime/src/profiles.ts
import { bftPolicy, committeePolicy, crashQuorumPolicy, notaryPolicy, sequencerPolicy } from "@chronolog/peer-session";
var personal = (notary) => ({ finality: notaryPolicy(notary) });
var team = () => ({ finality: OWNERS });
var OWNERS = { signers: { roles: ["owner", "admin"] }, quorum: "majority" };
function market(members) {
  const { signers, quorum } = byzantine(members);
  return { finality: OWNERS, ledgerFinality: committeePolicy(signers, quorum), voters: members.map((m) => m.key) };
}
function byzantine(members) {
  const signers = distinct(members), total = signers.reduce((n, m) => n + m.weight, 0), tolerated = Math.floor((total - 1) / 3);
  if (signers.length < 4 || signers.some((m) => m.weight > tolerated)) throw new Error("COMMITTEE_INVALID: one member could break it");
  return { signers, quorum: Math.floor(2 * total / 3) + 1 };
}
function distinct(members) {
  if (new Set(members.map((m) => m.key)).size !== members.length) throw new Error("COMMITTEE_INVALID: a member is listed twice");
  return members.map((m) => ({ key: m.key, weight: m.weight ?? 1 }));
}
var times = ({ slackMs = 1e3, intervalMs = 250 }) => ({ authority: { slackMs, intervalMs }, batches: { intervalMs, maxFutureSkewMs: 2e3 } });
function ordered(orderer, options = {}) {
  const { authority, batches } = times({ slackMs: 400, ...options });
  return { finality: OWNERS, authorityFinality: notaryPolicy(orderer, authority), ledgerFinality: sequencerPolicy(orderer, batches) };
}
function replicated(members, options = {}) {
  const signers = distinct(members.map((key) => ({ key }))), { authority, batches } = times(options);
  if (signers.length < 3) throw new Error("COMMITTEE_INVALID: one member away would stop it");
  return { finality: OWNERS, authorityFinality: committeePolicy(signers, "majority", authority), ledgerFinality: crashQuorumPolicy(members, batches) };
}
function consensus(members, options = {}) {
  const { signers, quorum } = byzantine(members), { authority, batches } = times(options);
  return { finality: OWNERS, authorityFinality: committeePolicy(signers, quorum, authority), ledgerFinality: bftPolicy(signers, batches), voters: members.map((m) => m.key) };
}

// packages/runtime/src/attest.ts
import { encodeCheckpointBundle as encodeCheckpointBundle3, sequenceMembers } from "@chronolog/peer-session";
function cutHash(logId, domain, throughMs, facts) {
  return prefixedHash("chronolog-ledger/page-log-cut/v1", encodeLedgerCbor(array([
    text(logId),
    text(domain),
    uint(BigInt(throughMs)),
    array(facts.map((f) => array([text(f.id), uint(BigInt(f.authorTime))])))
  ])));
}
var sequenceCommittee = (policy) => committeeOf(sequenceMembers(policy).map((m) => ({ publicKey: fromHex(m.key), weight: BigInt(m.weight) })));
async function finalState(replica, committee, policy) {
  const bundle = await replica.exportCheckpoint(), final = await replica.readFinal();
  if (!bundle || final.kind !== "final" || final.cut.throughMs !== bundle.header.throughMs) return null;
  const { session, domain } = replica, { logId } = session, { sequence } = bundle.header;
  let cut;
  if (sequence) {
    if (sequence.atMs === null || final.cut.sequence?.head !== sequence.head) return null;
    cut = { throughMs: sequence.atMs, hash: fromHex(sequence.head), facts: [] };
  } else {
    if (!policy) throw new TypeError("a domain final by anchors needs its policy");
    const { throughMs } = final.cut, facts = session.peerItems(domain).map((i) => ({ id: i.id, authorTime: i.timestamp }));
    const decided = decideAnchorFinality({ logId, domain, policy, statements: session.anchorStatements(domain), facts });
    if (!decided.ok || decided.value.finalThroughMs !== throughMs) return null;
    cut = { throughMs, hash: cutHash(logId, domain, throughMs, decided.value.finalFacts), facts };
  }
  const state = replica.tables(final.value);
  return { state, facts: cut.facts, checkpoint: encodeCheckpointBundle3(bundle), attestation: {
    logId: fromHex(logId),
    domainId: domain,
    contractHash: fromHex(final.binding.programHash),
    committeeConfigHash: committeeConfigHash(committee),
    executedThroughMs: BigInt(cut.throughMs),
    executedInputFrontierHash: cut.hash,
    executionFrontierHash: fromHex(bundle.stateRoot),
    domainStateRoot: ledgerStateRoot(state)
  } };
}
var signAttestation = (key, attestation) => ({ signer: key.publicKey, signature: signMLDSA65Sync(key.signingSeed, executionAttestationPreimage(attestation)) });
var certifyState = (committee, attestation, signatures) => ({ attestation, committee, certificate: settlementQC(committee, "execution", (m) => signatures.find((s) => equalBytes(principalId(s.signer), m.principalId))?.signature) });

// packages/runtime/src/committee.ts
import { readFile as readFile2 } from "node:fs/promises";
import { createRequire } from "node:module";
import { joinCommittee } from "@chronolog/peer-session";
import { PROTOCOL_ENGINE_MANIFESTS } from "@chronolog/materializer/protocol-artifacts";
import { createWasiProtocolEngine } from "@chronolog/materializer/protocol-wasi";
var takeSeat = (ledger, options) => joinCommittee(ledger.session, { ...options, domain: ledger.domain, engine: committeeEngine });
var engines = /* @__PURE__ */ new Map();
function committeeEngine(kind) {
  let engine = engines.get(kind);
  if (!engine) {
    engine = readFile2(createRequire(import.meta.url).resolve("@chronolog/materializer/engine.wasm")).then((bytes) => createWasiProtocolEngine({ bytes: new Uint8Array(bytes), manifest: PROTOCOL_ENGINE_MANIFESTS[kind === "bft-qc" ? "bft" : "raft"] }));
    engines.set(kind, engine);
  }
  return engine;
}
function runMember(ledger, options = {}) {
  const { session } = ledger, now = options.now ?? Date.now;
  let timer, stopped = false, running = null, again = false;
  const run = async () => {
    try {
      await session.publishAnchors();
      await session.publishBatches();
    } catch (error) {
      if (!stopped) options.onError?.(error);
    }
  };
  const work = () => {
    clearTimeout(timer);
    if (stopped) return;
    if (running) {
      again = true;
      return;
    }
    running = run().finally(() => {
      running = null;
      if (again) {
        again = false;
        work();
      } else plan();
    });
  };
  const plan = () => {
    clearTimeout(timer);
    if (stopped || running) return;
    const due = session.nextAnchorDueAt();
    if (due !== null) timer = setTimeout(work, Math.min(Math.max(due - now(), MIN_WAIT_MS), 2 ** 31 - 1));
  };
  const off = [session.onChange(plan), session.onSequence(plan)];
  plan();
  return async () => {
    stopped = true;
    clearTimeout(timer);
    for (const f of off) f();
    await running;
  };
}
var MIN_WAIT_MS = 5;
export {
  CRL_ARENA_EXHAUSTED,
  CRL_INTERPRETER_REF,
  CRL_INTERPRETER_SHA256,
  CRL_PROFILE,
  CRL_REGISTRY_NAME,
  CrlWasmInterpreter,
  GATED,
  LEDGER_BUILTINS,
  LEDGER_DOMAIN,
  LEDGER_FACT_FUEL,
  LedgerProofBackendRegistry,
  LedgerSession,
  MAX_GENESIS_BYTES,
  VOTERS,
  admitAs,
  assertFloatFreeWasm,
  certifyState,
  changeVoters,
  checkpointStateRoot,
  consensus,
  createLedgerLog,
  createLogIdentity,
  createReferenceStepProofBackend,
  cutHash,
  decodeCheckpointBundle,
  decodeLedgerWitness,
  effectRequestKey,
  effectsDigest,
  encodeCheckpointBundle2 as encodeCheckpointBundle,
  encodeProgram as encodeCrlProgram,
  encodeCrlRequest,
  encodeLedgerWitness,
  encodeTransitionContext,
  finalState,
  generateTransitionWitness,
  handToVoters,
  installLedgerCheckpoint,
  intentMessage,
  ledgerPageTopics,
  ledgerProofPublicInputs,
  ledgerRegistration,
  ledgerStepBinding,
  loadDefaultCrlInterpreter,
  loadLedgerContent,
  market,
  openLedger,
  openWitness,
  ordered,
  personal,
  putContent,
  reconcilePeerSessions,
  replicated,
  runMember,
  sequenceCommittee,
  signAttestation,
  signCheckpointClaim2 as signCheckpointClaim,
  takeSeat,
  team,
  transitionPayload,
  verifyCheckpointClaim,
  verifyStep,
  voterGroup,
  votersNeeded,
  witnessReads,
  witnessStateDigest
};
