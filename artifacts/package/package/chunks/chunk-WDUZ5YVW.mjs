import {
  LEDGER_DOMAIN
} from "./chunk-EO3KQU3G.mjs";
import {
  CRL_ARENA_EXHAUSTED,
  EMPTY_TABLES_ROOT,
  LEDGER_PROGRAM_FORMAT,
  LedgerState,
  checkableRules,
  consumptionSlot,
  decodeCrlResponse,
  encodeCrlRequest,
  genesisState,
  isGenesisState,
  prollyTablesBackend,
  readConfig,
  tableKey,
  toRunResult
} from "./chunk-HDNAO7TP.mjs";
import {
  HostFaultError,
  MAX_PART_BYTES,
  U64_MAX,
  decodeGrantRecord,
  decodeVersionedObject,
  encodeLedgerCbor,
  encodeLedgerImport,
  encodeSignedStatement,
  encodeTransitionIntent,
  equalBytes,
  fromHex,
  rulesHash,
  sha256,
  sigPayload,
  toHex,
  txId
} from "./chunk-NFRWPEOV.mjs";

// packages/runtime/src/voters.ts
import { deviceSubjectOf, groupSubject } from "@chronolog/peer-session";
var VOTERS = groupSubject("ledger-voters");
var voterGroup = (keys) => {
  if (new Set(keys).size !== keys.length) throw new Error("VOTERS_INVALID: a voter is listed twice");
  return keys.map((key) => ({ relation: "group_member", group: VOTERS, member: deviceSubjectOf(key) }));
};
var votersNeeded = (n) => Math.floor(2 * n / 3) + 1;
var GATED = ["admit", "bind", "govern", "moderate", "seal", "write"];
function handToVoters(regs) {
  const members = votersOf(regs);
  return members.length && regs.quorum === null ? [votersRule(members.map((m) => {
    const key = regs.devices.get(m);
    if (key === void 0) throw new Error("VOTERS_INVALID: a voter does not belong to the log");
    return key;
  }), regs)] : [];
}
function changeVoters(regs, keys) {
  const next = voterGroup(keys), before = new Set(votersOf(regs)), after = new Set(keys.map(deviceSubjectOf));
  return [
    ...next.filter((a) => a.relation === "group_member" && !before.has(a.member)),
    ...[...before].filter((member) => !after.has(member)).map((member) => ({ relation: "group_member", group: VOTERS, member, remove: true })),
    votersRule(keys, regs)
  ];
}
var votersOf = (regs) => [...regs.groupMembers.values()].filter((m) => m.group === VOTERS).map((m) => m.member);
var votersRule = (keys, regs) => ({ relation: "quorum", quorum: { gated: GATED, threshold: votersNeeded(new Set(keys.map((key) => regs.accounts.get(key) ?? key)).size), approvers: VOTERS } });

// packages/runtime/src/wasm-interpreter.ts
function forbidden() {
  throw new TypeError("float_forbidden");
}
function unsupported() {
  throw new TypeError("invalid or unsupported strict WASM");
}
var Reader = class _Reader {
  constructor(data) {
    this.data = data;
  }
  data;
  pos = 0;
  byte() {
    return this.data[this.pos++] ?? unsupported();
  }
  leb() {
    let n = 0;
    for (let shift = 0; shift < 70; shift += 7) {
      const b = this.byte();
      n += (b & 127) * 2 ** shift;
      if (b < 128) return n;
    }
    return unsupported();
  }
  section() {
    const n = this.leb(), start = this.pos;
    this.pos += n;
    if (this.pos > this.data.length) unsupported();
    return new _Reader(this.data.subarray(start, this.pos));
  }
  many(fn) {
    for (let n = this.leb(); n > 0; n--) fn();
  }
  valueType() {
    const v = this.byte();
    if (v === 125 || v === 124 || v === 123) forbidden();
    if (![127, 126, 112, 111].includes(v)) unsupported();
  }
  expression() {
    let depth = 1;
    while (depth) {
      const op = this.byte();
      if (op === 11) {
        depth--;
        continue;
      }
      if (op >= 2 && op <= 4) {
        const type = this.data[this.pos];
        if (type === 64) this.pos++;
        else if (type !== void 0 && type >= 64 && type < 128) this.valueType();
        else this.leb();
        depth++;
        continue;
      }
      if ([42, 43, 56, 57, 67, 68, 253].includes(op) || op >= 91 && op <= 102 || op >= 139 && op <= 166 || op >= 168 && op <= 171 || op >= 174 && op <= 191) forbidden();
      if (op === 252) {
        const sub = this.leb();
        if (sub < 8) forbidden();
        if (sub > 17) unsupported();
        if ([8, 10, 12, 14].includes(sub)) this.leb();
        this.leb();
      } else if (op === 14) {
        this.many(() => this.leb());
        this.leb();
      } else if (op === 28) this.many(() => this.valueType());
      else if (op >= 40 && op <= 62 || op === 17 || op === 19) {
        this.leb();
        this.leb();
      } else if ([12, 13, 16, 18, 63, 64, 65, 66, 208, 210].includes(op) || op >= 32 && op <= 38) this.leb();
      else if (![0, 1, 5, 15, 26, 27, 209].includes(op) && !(op >= 69 && op <= 196)) unsupported();
    }
  }
  end() {
    if (this.pos !== this.data.length) unsupported();
  }
};
function assertFloatFreeWasm(bytes) {
  if (!WebAssembly.validate(new Uint8Array(bytes))) unsupported();
  const file = new Reader(bytes);
  file.pos = 8;
  while (file.pos < bytes.length) {
    const id = file.byte(), s = file.section();
    switch (id) {
      case 0:
      case 3:
      case 5:
      case 7:
      case 8:
      case 12:
      case 13:
        continue;
      case 1:
        s.many(() => {
          if (s.byte() !== 96) unsupported();
          s.many(() => s.valueType());
          s.many(() => s.valueType());
        });
        break;
      case 2:
        if (s.leb()) throw new TypeError("WASM imports forbidden");
        break;
      case 4:
        s.many(() => {
          s.valueType();
          const flags = s.byte();
          if (flags > 1) unsupported();
          s.leb();
          if (flags) s.leb();
        });
        break;
      case 6:
        s.many(() => {
          s.valueType();
          s.byte();
          s.expression();
        });
        break;
      case 9:
        s.many(() => {
          const flags = s.leb();
          if (flags > 7) unsupported();
          if ((flags & 3) === 2) s.leb();
          if (!(flags & 1)) s.expression();
          if (flags & 3) flags & 4 ? s.valueType() : s.byte();
          s.many(() => flags & 4 ? s.expression() : s.leb());
        });
        break;
      case 10:
        s.many(() => {
          const body = s.section();
          body.many(() => {
            body.leb();
            body.valueType();
          });
          body.expression();
          body.end();
        });
        break;
      case 11:
        s.many(() => {
          const mode = s.leb();
          if (mode > 2) unsupported();
          if (mode === 2) s.leb();
          if (mode !== 1) s.expression();
          s.section();
        });
        break;
      default:
        unsupported();
    }
    s.end();
  }
}
var CrlWasmInterpreter = class {
  abi;
  /** Static imports are pinned and scanned at bundle time. A module handle
   * does not expose the original bytes for runtime digest verification. */
  constructor(source, expectedSha256) {
    const pin = typeof expectedSha256 === "object" && !(expectedSha256 instanceof Uint8Array) ? expectedSha256.expectedSha256 : expectedSha256;
    let module;
    if (source instanceof Uint8Array) {
      const data = new Uint8Array(source);
      if (pin !== void 0 && !equalBytes(sha256(data), typeof pin === "string" ? fromHex(pin) : pin))
        throw new TypeError("WASM SHA-256 mismatch");
      assertFloatFreeWasm(data);
      module = new WebAssembly.Module(data);
    } else {
      if (pin !== void 0) throw new TypeError("WASM digest requires raw bytes");
      module = source;
    }
    if (WebAssembly.Module.imports(module).length) throw new TypeError("WASM imports forbidden");
    const abi = new WebAssembly.Instance(module).exports;
    if (!(abi.memory instanceof WebAssembly.Memory) || typeof abi.alloc !== "function" || typeof abi.reset !== "function" || typeof abi.eval_crl !== "function" || typeof abi.arena_status !== "function") unsupported();
    this.abi = abi;
  }
  evalProgram(program, ctx, redeemerBytes, fuelLimit = U64_MAX) {
    let input;
    try {
      input = encodeCrlRequest(program, ctx, redeemerBytes, fuelLimit);
    } catch (error) {
      if (!(error instanceof TypeError || error instanceof RangeError || error instanceof Error && error.message === "CRL_TYPE_ERROR")) throw error;
      return { ok: false, code: "type:mismatch", fuelUsed: 0n };
    }
    return this.evalRequest(input, fuelLimit);
  }
  /** Evaluate an encoded `eval_crl` request (`encodeCrlRequest`) whose fuel limit is `fuelLimit`. */
  evalRequest(input, fuelLimit) {
    const { memory, alloc, reset, eval_crl } = this.abi;
    const exhausted = { ok: false, code: CRL_ARENA_EXHAUSTED, fuelUsed: fuelLimit };
    try {
      reset();
      const ptr = alloc(input.length) >>> 0;
      if (!ptr) {
        if (this.arenaStatus().exhausted) return exhausted;
        throw new Error("request allocation refused");
      }
      new Uint8Array(memory.buffer, ptr, input.length).set(input);
      const packed = BigInt.asUintN(64, eval_crl(ptr, input.length));
      return decodeCrlResponse(new Uint8Array(memory.buffer, Number(packed >> 32n), Number(packed & 0xffffffffn)), fuelLimit);
    } catch (cause) {
      if (cause instanceof WebAssembly.RuntimeError && this.arenaStatus().exhausted) return exhausted;
      throw new HostFaultError("CRL WASM invocation failed", { cause });
    }
  }
  /** The arena state left by the last invocation: whether an allocation was refused, and the high-water mark. */
  arenaStatus() {
    const status = BigInt.asUintN(64, this.abi.arena_status());
    return { exhausted: status >> 32n !== 0n, highWaterBytes: Number(status & 0xffffffffn) };
  }
  /** Preserve the kernel's existing numeric rejection and cumulative step interface. */
  runProgram(p, ctx, redeemer, limit) {
    return toRunResult(this.evalProgram(p, ctx, redeemer, limit), limit);
  }
};
var CRL_INTERPRETER_SHA256 = "7ac93bed52b520c402b859e96713ea6eb7a24774705ac9ad9aacab8182585111";
var CRL_INTERPRETER_REF = "cas:sha256-50e36ded58ad6aa29f103aa9e1618682dc2c764c60c450e71913ffd11323b104";
async function loadDefaultCrlInterpreter(wasmPathOrBytes, expectedSha256) {
  if (wasmPathOrBytes === void 0) expectedSha256 ??= CRL_INTERPRETER_SHA256;
  const source = wasmPathOrBytes ?? new URL(
    "../../../crates/crl-interpreter/target/wasm32-unknown-unknown/release/crl_interpreter.wasm",
    import.meta.url
  );
  if (typeof source !== "string" && !(source instanceof URL)) return new CrlWasmInterpreter(source, expectedSha256);
  const isNode = typeof process !== "undefined" && !!process.versions?.node;
  if (isNode && !/^https?:/.test(String(source))) {
    const { readFile } = process.getBuiltinModule("node:fs/promises");
    const path = typeof source === "string" && source.startsWith("file:") ? new URL(source) : source;
    return new CrlWasmInterpreter(await readFile(path), expectedSha256);
  }
  const response = await fetch(source);
  if (!response.ok) throw new Error("could not load CRL interpreter");
  return new CrlWasmInterpreter(new Uint8Array(await response.arrayBuffer()), expectedSha256);
}

// packages/runtime/src/ledger-session.ts
import {
  DEFAULT_RUNTIME_MANIFEST,
  domainLabel,
  domainPrivacyAt,
  domainUsesAt,
  isSequencePolicy,
  LOG_BATCH_BYTES,
  proposalIdOf,
  registryAt,
  sequenceBatchDigest,
  STANDARD_USES
} from "@chronolog/peer-session";
import {
  applicationEffectId,
  EFFECTS_PROGRAM_REF,
  EFFECTS_PROGRAM_SOURCE,
  effectPayloadDigest,
  readSessionEffects
} from "@chronolog/peer-session/effects";

// packages/runtime/src/object-index.ts
import { diffProllyTrees } from "@chronolog/peer-session";

// packages/runtime/src/table-reads.ts
import { getProllyEntry, rangeProllyEntries } from "@chronolog/peer-session";
var utf8 = (s) => new TextEncoder().encode(s);
var text = (b) => new TextDecoder().decode(b);
var bareHash = (ref) => ref.slice("cas:sha256-".length);
async function readEntries(cas, state, wanted) {
  const pending = state.pending ?? {}, root = bareHash(state.tables), found = {};
  const empty = state.tables === EMPTY_TABLES_ROOT;
  await Promise.all(wanted.map(async (key) => {
    if (key.endsWith("/")) {
      if (!empty) for (const e of await rangeProllyEntries(cas, root, { start: utf8(key), end: utf8(key.slice(0, -1) + "0") })) found[text(e.key)] = text(e.value);
      return;
    }
    const value = empty ? null : await getProllyEntry(cas, root, utf8(key));
    if (value) found[key] = text(value);
  }));
  for (const [key, value] of Object.entries(pending)) if (wanted.some((w) => w === key || w.endsWith("/") && key.startsWith(w))) found[key] = value;
  return found;
}

// packages/runtime/src/object-index.ts
var labels = (f) => [f.owner && "owner/" + toHex(f.owner), f.guard && "guard/" + toHex(f.guard[1]), f.grantor && "grantor/" + toHex(f.grantor)].filter((x) => x !== void 0);
function filed({ ownership, capability }) {
  const spec = capability?.spec;
  return labels({
    ...ownership.kind === "ownedByPrincipal" ? { owner: ownership.principalId } : "predicateRef" in ownership ? { guard: ownership.predicateRef } : {},
    ...spec && "grantor" in spec ? { grantor: spec.grantor } : {}
  });
}
var PREFIX = tableKey("objects", "");
var ObjectIndex = class {
  constructor(cas) {
    this.cas = cas;
  }
  cas;
  at = null;
  objects = /* @__PURE__ */ new Map();
  by = /* @__PURE__ */ new Map();
  turn = Promise.resolve();
  /** The objects of `state` that match, by id. */
  find(state, filter = {}) {
    const found = this.turn.then(async () => {
      await this.follow(state);
      return this.match(filter);
    });
    this.turn = found.catch(() => {
    });
    return found;
  }
  match(filter) {
    const [first, ...rest] = labels(filter).map((l) => this.by.get(l) ?? /* @__PURE__ */ new Set()).sort((a, b) => a.size - b.size);
    return [...first ?? this.objects.keys()].filter((id) => rest.every((s) => s.has(id))).sort().map((id) => structuredClone(this.objects.get(id)));
  }
  async follow(state) {
    const from = this.at;
    if (from && from.tables === state.tables && !from.pending && !state.pending) return;
    if (from && !from.pending && !state.pending && from.tables !== EMPTY_TABLES_ROOT && state.tables !== EMPTY_TABLES_ROOT) {
      const changes = await this.changes(from.tables, state.tables);
      if (changes) {
        this.at = null;
        for (const [key, value] of changes) this.put(key, value);
        this.at = state;
        return;
      }
    }
    const all = await readEntries(this.cas, state, [PREFIX]);
    this.at = null;
    this.objects = /* @__PURE__ */ new Map();
    this.by = /* @__PURE__ */ new Map();
    for (const [key, value] of Object.entries(all)) this.put(key, value);
    this.at = state;
  }
  /** What differs between two trees, or null when this device no longer holds the older one. */
  async changes(from, to) {
    const text2 = (b) => new TextDecoder().decode(b);
    try {
      const { added, removed, changed } = await diffProllyTrees(this.cas, bareHash(from), bareHash(to));
      return [
        ...removed.map((e) => [text2(e.key), null]),
        ...added.map((e) => [text2(e.key), text2(e.value)]),
        ...changed.map((e) => [text2(e.key), text2(e.newValue)])
      ];
    } catch {
      return null;
    }
  }
  put(key, value) {
    if (!key.startsWith(PREFIX)) return;
    const id = key.slice(PREFIX.length), old = this.objects.get(id);
    if (old) for (const l of filed(old)) {
      const s = this.by.get(l);
      s.delete(id);
      if (!s.size) this.by.delete(l);
    }
    this.objects.delete(id);
    if (value === null) return;
    const object = decodeVersionedObject(fromHex(value));
    this.objects.set(id, object);
    for (const l of filed(object)) {
      const s = this.by.get(l);
      if (s) s.add(id);
      else this.by.set(l, /* @__PURE__ */ new Set([id]));
    }
  }
};

// packages/runtime/src/ledger-session.ts
var LEDGER_FACT_FUEL = 5e6;
var PROPOSAL_MS = 7 * 24 * 60 * 60 * 1e3;
var utf82 = (s) => new TextEncoder().encode(s);
var LEDGER_BUILTINS = Object.freeze(Object.fromEntries(
  // prolly: the ledger tables tree (state.ts); cas: its nodes; sqlite: the effects program keeps its releases there.
  ["chronolog:wasm", "chronolog:crypto", "chronolog:prolly", "chronolog:cas", "chronolog:sqlite"].map((name) => {
    const version = DEFAULT_RUNTIME_MANIFEST.builtins[name];
    if (version === void 0) throw new Error("Chronolog runtime lacks " + name);
    return [name, version];
  })
));
var CRL_REGISTRY_NAME = "crl";
var CRL_PROFILE = "chronolog-ledger/crl/v1";
function ledgerRegistration(domain, options = {}) {
  return [
    { relation: "registry_entry", registry: "interpreter", name: CRL_REGISTRY_NAME, ref: options.ref ?? CRL_INTERPRETER_REF, profile: CRL_PROFILE },
    { relation: "domain_uses", domain, uses: [.../* @__PURE__ */ new Set([...options.uses ?? STANDARD_USES, CRL_REGISTRY_NAME])].sort() },
    ...options.seal ?? true ? [
      { relation: "seal", action: `registry:${CRL_REGISTRY_NAME}`, resource: "authority" },
      { relation: "seal", action: "uses", resource: domain }
    ] : []
  ];
}
var MAX_GENESIS_BYTES = LOG_BATCH_BYTES - 64 * 1024;
var part = (x) => {
  const bytes = x instanceof Uint8Array ? x : encodeLedgerCbor(x);
  if (bytes.length > MAX_PART_BYTES) throw new RangeError(`LEDGER_PART_TOO_LARGE:${bytes.length}>${MAX_PART_BYTES}`);
  return toHex(bytes);
};
function transitionPayload(t) {
  return {
    intent: part(encodeTransitionIntent(t.intent)),
    keys: t.keys.map(toHex),
    ...t.statements?.length ? { statements: t.statements.map((s) => part(encodeSignedStatement(s))) } : {},
    ...t.imports?.length ? { imports: t.imports.map((x) => part(encodeLedgerImport(x))) } : {},
    ...t.evidence?.length ? { evidence: t.evidence.map(part) } : {}
  };
}
var intentMessage = (body) => sigPayload(body.logId, body.domainId, txId(body));
var onPage = (app) => ({
  session: app.session,
  genesis: app.genesis,
  cas: app.cas,
  async preview(part2, { commandId, ...at }) {
    const { outcomes, states } = await app.simulate({ updates: [part2], operationId: commandId, ...at });
    return outcomes[0]?.outcome === "accepted" ? states[part2.topic] : null;
  },
  async write(parts, { commandId, ...at }) {
    const operation = await app.submit({ updates: parts, operationId: commandId, ...at });
    await operation.materialized();
    return operation.id;
  }
});
var LedgerSession = class _LedgerSession {
  constructor(host, domain, refs) {
    this.host = host;
    this.domain = domain;
    this.refs = refs;
    this.session = host.session;
    this.cas = host.cas;
    this.index = new ObjectIndex(host.cas);
  }
  host;
  domain;
  refs;
  session;
  cas;
  index;
  /**
   * Why this replica must not follow the ledger domain, or null. Chronolog itself refuses a domain
   * whose lane or finality verifier it does not implement; what is left is the ledger's: the log's
   * registry must name the interpreter this replica runs, the domain must list it, and the `ledger`
   * topic must be, and always have been, bound to this ledger program for this log and domain, from
   * a genesis the program's own rules accept. Whoever may bind can therefore start a ledger, but not
   * one with value nobody issued. Checked on what the authority domain holds now, or held at `cutMs`.
   * A replica without the authority facts refuses too: it never follows a domain unchecked. One that
   * started from an authority checkpoint checks the bindings from there on. Codes:
   * `INTERPRETER_UNREGISTERED`, `INTERPRETER_UNLISTED`, `INTERPRETER_UNSUPPORTED`,
   * `LEDGER_PROGRAM_UNSUPPORTED`, `LEDGER_CONFIG_INVALID`, `LEDGER_GENESIS_INVALID`.
   */
  registrationRefusal(cutMs) {
    const authority = this.session.authority;
    if (!authority) return "INTERPRETER_UNREGISTERED";
    const at = cutMs ?? Number.MAX_SAFE_INTEGER;
    const registers = authority.registersAt(at);
    const entry = registryAt(registers, CRL_REGISTRY_NAME, at);
    if (entry === void 0 || entry.registry !== "interpreter") return "INTERPRETER_UNREGISTERED";
    if (!domainUsesAt(registers, this.domain, at)?.includes(CRL_REGISTRY_NAME)) return "INTERPRETER_UNLISTED";
    if (entry.ref !== this.refs.interpreter || entry.profile !== CRL_PROFILE) return "INTERPRETER_UNSUPPORTED";
    return this.bindingRefusals(authority).find((b) => b.fromMs <= at)?.refusal ?? null;
  }
  judged;
  /** Every binding of the ledger topic in the authority domain's history that this replica refuses, oldest first. */
  bindingRefusals(authority) {
    if (this.judged?.version === authority.version) return this.judged.refusals;
    const refusals = [], seen = /* @__PURE__ */ new Set();
    const times = new Set([...authority.facts().values()].flatMap((f) => f.authorTime ?? [])).add(authority.base?.throughMs ?? this.host.genesis.createdAtMs);
    for (const fromMs of [...times].sort((a, b) => a - b)) {
      const binding = authority.bindings(fromMs).get("ledger");
      if (!binding || seen.has(binding.revision + binding.programHash)) continue;
      seen.add(binding.revision + binding.programHash);
      const refusal = this.bindingRefusal(binding);
      if (refusal) refusals.push({ fromMs, refusal });
    }
    this.judged = { version: authority.version, refusals };
    return refusals;
  }
  bindingRefusal(b) {
    if (b.domain !== this.domain || b.module !== this.refs.program || b.exportName !== "default") return "LEDGER_PROGRAM_UNSUPPORTED";
    try {
      const c = readConfig(b.config);
      if (c.logId !== this.session.logId || c.domainId !== this.domain || c.crl !== this.refs.interpreter) return "LEDGER_CONFIG_INVALID";
    } catch {
      return "LEDGER_CONFIG_INVALID";
    }
    return isGenesisState(b.initialState, fromHex(this.session.logId), this.domain) ? null : "LEDGER_GENESIS_INVALID";
  }
  /** Throw the refusal unless this replica can follow the ledger domain (at `cutMs`). */
  requireRegistered(cutMs) {
    const refusal = this.registrationRefusal(cutMs);
    if (refusal) throw new Error(refusal);
  }
  /** Register the ledger's interpreter on a log not made by `createLedgerLog` (`ledgerRegistration`; needs `govern`). */
  async register(options = {}) {
    const uses = this.session.authority && domainUsesAt(this.session.authority.latest().registers, this.domain, Number.MAX_SAFE_INTEGER);
    await this.act("registration", ledgerRegistration(this.domain, { ref: this.refs.interpreter, ...uses ? { uses } : {}, ...options }));
  }
  /** An authority act. Where the log has a service, that must hold what the act names first. */
  async act(what, assertions, content = []) {
    if (this.session.host && content.length) await this.session.publishContent(content.map((ref) => ref.slice("cas:sha256-".length)));
    const result = await this.session.submitAuthority(assertions);
    if (!result.ok) throw new Error(`${what} refused: ${result.code}` + (result.reason ? `: ${result.reason}` : ""));
  }
  /**
   * The ledger of an app's page. The page's log reserves a domain for it (`ledgerPageTopics`); an
   * owner then registers the interpreter and binds the ledger once (`register`, `bind`). Every
   * device needs the content: it is what its replica checks the binding against.
   */
  static on(app, options) {
    return _LedgerSession.over(onPage(app), options);
  }
  /** The ledger of any replica; `openLedger` makes the ones this process holds itself. */
  static async over(host, options) {
    return new _LedgerSession(host, options.domain ?? LEDGER_DOMAIN, await putContent(host.cas, options.content));
  }
  /**
   * Put a program module (an ES module source) into this replica's CAS and return its ref. Each
   * replica that folds the topic needs it.
   * TODO(upstream: peer CAS fetch over the fact protocol; then fetch bound modules from peers).
   */
  async putModule(source) {
    return "cas:sha256-" + await this.cas.put(utf82(source), [], "public");
  }
  /** Bind `topic` of `domain` to a pinned module (an authority act: `bind`, owner or admin). */
  async bindModule(params) {
    const module = await this.putModule(params.source);
    await this.act("bind", [{
      relation: "bind",
      domain: params.domain,
      topic: params.topic,
      module,
      exportName: params.exportName ?? "default",
      imports: {},
      builtins: params.builtins ?? {},
      initialState: params.initialState ?? null,
      ...params.config !== void 0 ? { config: params.config } : {}
    }], [module]);
    return module;
  }
  /** What an intent for this ledger names, by the binding in force. */
  get ref() {
    this.requireRegistered();
    const config = readConfig(this.session.authority.latest().registers.bindings.get("ledger").config);
    return { logId: fromHex(config.logId), domainId: config.domainId, authorityCutMs: BigInt(config.authorityCutMs) };
  }
  /** The program config a binding signs; `logId` defaults to the page log's id. */
  config(overrides = {}) {
    return {
      format: LEDGER_PROGRAM_FORMAT,
      crl: this.refs.interpreter,
      predicates: "wasm",
      logId: this.session.logId,
      domainId: this.domain,
      authorityCutMs: "1",
      maxFuel: "4000000",
      revokedPrincipals: [],
      roles: [],
      programs: "genesis",
      sources: [],
      ...overrides
    };
  }
  /**
   * Bind the ledger program (initial state from `genesis`) and the effects program, and seal the
   * second. An authority act: the caller needs `bind` (owner or admin). Where the log names voters
   * (`LedgerLogOptions.voters`) the same act hands it to them, and it is the last the owner does alone.
   */
  async bind(genesis, options = {}) {
    const config = options.config ?? this.config();
    if (!equalBytes(fromHex(config.logId), genesis.logId) || config.domainId !== genesis.domainId) throw new Error("ledger genesis does not match its config");
    const initialState = genesisState(genesis), bytes = JSON.stringify(initialState).length;
    if (bytes > MAX_GENESIS_BYTES) throw new Error(`LEDGER_GENESIS_TOO_LARGE:${bytes}>${MAX_GENESIS_BYTES} (bind it with less, and add the rest by transitions)`);
    const effects = {
      format: "chronolog-effect-program/v1",
      source: { topic: "ledger", query: "intention" },
      capability: "writer",
      destinations: [...options.destinations ?? ["payouts"]].sort()
    };
    await this.act("ledger bind", [
      {
        relation: "bind",
        domain: this.domain,
        topic: "ledger",
        module: this.refs.program,
        exportName: "default",
        imports: {},
        builtins: LEDGER_BUILTINS,
        initialState,
        config
      },
      {
        relation: "bind",
        domain: this.domain,
        topic: "effects",
        module: EFFECTS_PROGRAM_REF,
        exportName: "effects",
        imports: {},
        builtins: LEDGER_BUILTINS,
        initialState: {},
        config: effects
      },
      { relation: "seal", action: "bind", resource: "effects" },
      ...handToVoters(this.session.authority.latest().registers)
    ], [this.refs.program, this.refs.interpreter, EFFECTS_PROGRAM_REF, EMPTY_TABLES_ROOT]);
  }
  /**
   * Propose acts that need the voters (`VOTERS`), as one of them: they apply together, once more than
   * two thirds agree. Returns what `endorse` takes. Acts that leave a vault only to close
   * (`strandsVault`) are refused unless the caller says it knows (`closesVault`).
   */
  async propose(assertions, options = {}) {
    this.requireNoVaultCloses(assertions, options);
    const nonce = toHex(crypto.getRandomValues(new Uint8Array(16)));
    await this.act("proposal", [{ relation: "propose", nonce, expiresAtMs: this.session.nowMs() + (options.forMs ?? PROPOSAL_MS), assertions }]);
    return proposalIdOf(this.session.logId, nonce, assertions);
  }
  /**
   * The ledger whose vaults check this one, when these acts change the rules they know it by; null when
   * they do not. No later state could stand there, so a vault only closes, by the last that did (Spec 07
   * §8). Whether there is a vault yet cannot be seen from here: that its config allows for one is enough.
   */
  strandsVault(acts) {
    const config = readConfig(this.session.authority.latest().registers.bindings.get("ledger").config);
    if (!config.checkable) return null;
    const known = rulesHash(checkableRules(config));
    const same = (a) => {
      if (a.module !== this.refs.program) return false;
      try {
        return equalBytes(rulesHash(checkableRules(readConfig(a.config))), known);
      } catch {
        return false;
      }
    };
    return acts.some((a) => a.relation === "rebind" && a.topic === "ledger" && !same(a)) ? config.checkable.home : null;
  }
  /**
   * Agree to a proposal, as one of the voters. The one that completes the number puts it into force.
   * Like `propose`, it refuses what leaves a vault only to close, unless the caller says it knows.
   */
  async endorse(proposalId, options = {}) {
    this.requireNoVaultCloses(this.session.authority.latest().registers.proposals.get(proposalId)?.assertions ?? [], options);
    await this.act("endorsement", [{ relation: "endorse", proposalId }]);
  }
  requireNoVaultCloses(acts, options) {
    if (!options.closesVault && this.strandsVault(acts)) throw new Error("VAULT_WOULD_CLOSE: vaults know this ledger by the rules this changes, and could only close");
  }
  /**
   * Write one transition. The fact applies provisionally at once. For each guarded object it consumes,
   * the same fact releases the effect the transition writes (the author reads them from a simulation;
   * the effects program refuses a release whose intention or digest does not match, which refuses the
   * whole fact). `commandId` makes the request retryable and names its effect ids.
   */
  async submit(transition, options) {
    this.requireRegistered();
    const part2 = { topic: "ledger", command: "transition", input: transitionPayload(transition) };
    const write = { commandId: options.commandId, ...options.authorTimeMs !== void 0 ? { authorTimeMs: options.authorTimeMs } : {} };
    const after = transition.intent.body.consumedInputs.length ? await this.host.preview(part2, write) : null;
    const written = after ? await this.intentionsOf(transition, after, options.commandId) : [];
    const factId = await this.host.write([part2, ...written.map((e) => ({ topic: "effects", command: "release", input: { command: "release", arguments: {
      effectId: e.id,
      payloadDigest: effectPayloadDigest(e.payload),
      destination: options.destination ?? "payouts"
    } } }))], write);
    const outcome = this.outcome(factId) ?? { outcome: "pending" };
    return { factId, ...outcome, effects: outcome.outcome === "accepted" ? written.map((e) => e.id) : [] };
  }
  /** The effect intentions `transition` wrote into `state`, read from this replica's CAS. */
  async intentionsOf(transition, state, commandId) {
    const privacy = domainPrivacyAt(this.session.authority.latest().registers, this.domain, Number.MAX_SAFE_INTEGER);
    const label = privacy ? domainLabel({ privacy }) : "public";
    const request = {
      logId: this.session.logId,
      topic: "application",
      partition: label === "public" ? label : `encrypted/${label}`,
      author: this.session.identity.publicKeyHex,
      commandId
    };
    const ids = transition.intent.body.consumedInputs.map((r) => applicationEffectId(request, consumptionSlot(r)));
    const { intentions } = await this.part(state, ids.map((id) => tableKey("intentions", id)));
    return ids.flatMap((id) => intentions.get(id) ?? []);
  }
  /** The tables of a ledger state whose content is in this replica's memory, such as one it just exported or folded. */
  tables(state) {
    return new LedgerState(fromHex(this.session.logId), this.domain, state, prollyTablesBackend(this.cas));
  }
  /** An effect intention this replica has folded (provisional), or null. */
  async intention(effectId) {
    this.requireRegistered();
    return await this.session.query(this.domain, "ledger", { query: "intention", arguments: { effectId } });
  }
  /** The ledger topic as this replica has folded it (provisional). */
  async read() {
    this.requireRegistered();
    return await this.session.query(this.domain, "ledger", null);
  }
  /** The ledger's live objects, or those that match `filter`, as this replica has folded them (provisional), by id. */
  async objects(filter) {
    return this.index.find(await this.read(), filter);
  }
  /**
   * The allowances over what a principal, or an object's account, owns, and the powers to act for it,
   * with what is left of each (provisional). `ended` ones, which were revoked or came from one that
   * was, are of no use to anyone but still exist.
   */
  async allowances(grantor) {
    const state = await this.read(), found = await this.index.find(state, { grantor }), chain = (o) => [o.objectId, ...o.capability.lineage];
    const { grants } = await this.part(state, [...new Set(found.flatMap(chain).map((id) => tableKey("grants", toHex(id))))]);
    return found.map((object) => ({ object, record: grants.get(toHex(object.objectId)), ended: chain(object).some((id) => grants.get(toHex(id)).revoked) }));
  }
  /** Every resource defined here, and how much of it there is (provisional). */
  async assets() {
    const { definitions, supply } = await this.part(await this.read(), [tableKey("definitions", ""), tableKey("supply", "")]);
    return definitions.keys().map((id) => ({ definition: definitions.get(id), circulating: supply.get(id)?.circulating ?? 0n }));
  }
  /** `state` with only the entries `wanted` (`readEntries`), all in memory. */
  async part(state, wanted) {
    return this.tables({ format: state.format, tables: EMPTY_TABLES_ROOT, pending: await readEntries(this.cas, state, wanted) });
  }
  /** A live object by id (hex), or null. */
  async object(objectId) {
    this.requireRegistered();
    const cbor = await this.session.query(this.domain, "ledger", { query: "object", arguments: { objectId } });
    return cbor === null ? null : decodeVersionedObject(fromHex(cbor));
  }
  /** A principal's balances as this replica has folded them (provisional), by resource id. Ids are hex. */
  async balances(principalId) {
    this.requireRegistered();
    const found = await this.session.query(this.domain, "ledger", { query: "balances", arguments: { principalId } });
    return new Map(Object.entries(found).map(([resource, n]) => [resource, BigInt(n)]));
  }
  /** What is left of a capability this replica has folded (provisional), by its object id (hex), or null. */
  async grant(objectId) {
    this.requireRegistered();
    const cbor = await this.session.query(this.domain, "ledger", { query: "grant", arguments: { objectId } });
    return cbor === null ? null : decodeGrantRecord(fromHex(cbor));
  }
  /**
   * The ledger topic at the domain's final cut, or `pending`. A final read checks the registration in
   * force at that cut too: a cut before the ledger was registered is not final for this replica
   * (`pending`, reason `unregistered-at-cut`), and nothing is while the history is disputed (`dispute`).
   */
  async readFinal() {
    if (!this.registeredAtFinalCut()) return { kind: "pending", reason: "unregistered-at-cut" };
    if (this.dispute()) return { kind: "pending", reason: "disputed" };
    return await this.session.queryFinal(this.domain, "ledger", null);
  }
  /** A fact's standing; a decision at a final cut from before the registration, or a disputed one, is only `provisional`. */
  status(factId) {
    const registered = this.registeredAtFinalCut();
    const status = this.session.factStatus(this.domain, factId);
    if (status !== "final" && status !== "accepted") return status;
    return registered && !this.dispute()?.facts.some((f) => f.factId === factId) ? status : "provisional";
  }
  /**
   * Whether the committee certified another history than the one this replica settled, or null (as
   * always while members with less than a third of the weight lie). An app tells its person: what
   * `facts` names was shown as final and is not. While there is a dispute nothing new turns final here.
   */
  dispute() {
    const { session, domain } = this, sequence = session.finality(domain).sequence;
    const kind = sequence?.waiting?.kind;
    if (!sequence || kind !== "conflict" && kind !== "start") return null;
    const start = session.authority?.latest().registers.domainFinality.get(domain)?.flatMap(({ verifier: { policy } }) => isSequencePolicy(policy) && policy.start ? [policy.start] : []).at(-1);
    const lost = kind === "start";
    const held = new Map([...session.sequenceCertificates(domain), ...sequence.conflicts.flatMap((c) => [c.a, c.b])].map((c) => [sequenceBatchDigest(session.logId, domain, c.batch), c.batch]));
    const back = function* (head) {
      for (let b = held.get(head); b; b = held.get(head)) {
        yield [head, b];
        head = b.prev;
      }
    };
    const open = sequence.conflicts.filter((c) => lost || !start || c.height > start.height);
    const from = Math.min(...open.map((c) => c.height), ...lost && start ? [start.height] : []);
    const theirs = new Set(lost ? [...back(start?.head)].map(([digest]) => digest) : []), mine = [];
    for (const [digest, batch] of back(sequence.head)) {
      if (batch.height < from || theirs.has(digest)) break;
      mine.unshift(batch);
    }
    return {
      lost,
      fromHeight: mine[0]?.height ?? from,
      signers: [...new Set(open.flatMap((c) => c.signers))].sort(),
      facts: mine.flatMap((b) => b.ids).map((factId) => ({ factId, outcome: this.outcome(factId)?.outcome ?? "refused" }))
    };
  }
  /**
   * Whether the domain's final cut is one this replica follows: `requireRegistered` now, then the
   * registration in force at the cut. Another interpreter in force there throws; none makes the cut
   * not final here (false). On the `settled-sequence` lane what is settled folds under the authority
   * its last batch names, which can be later than the time before which nothing more can enter.
   */
  registeredAtFinalCut() {
    this.requireRegistered();
    const { finalThroughMs, sequence } = this.session.finality(this.domain);
    if (finalThroughMs === null) return true;
    const refusal = this.registrationRefusal(Math.max(finalThroughMs, sequence?.authorityMs ?? finalThroughMs));
    if (refusal === null) return true;
    if (refusal === "INTERPRETER_UNSUPPORTED") throw new Error(refusal);
    return false;
  }
  /**
   * A ledger fact's outcome on this replica now: `accepted` or the refusal code, final once
   * `status(factId)` is `final`; until then an earlier-authored fact arriving later can change it, or
   * on the `settled-sequence` lane a batch that settles others before it.
   */
  outcome(factId) {
    this.requireRegistered();
    const command = this.session.finalCommand(this.domain, factId) ?? this.session.provisionalCommands(this.domain).find((c) => c.factId === factId);
    if (!command || command.parts.some((p) => p.outcome === void 0)) return void 0;
    if (command.parts.every((p) => p.outcome === "accepted")) return { outcome: "accepted" };
    const refused = command.parts.find((p) => p.outcome !== "accepted" && p.reason !== "ATOMIC_FACT_ROLLED_BACK") ?? command.parts[0];
    return { outcome: refusalCode(refused.reason), ...refused.reason !== void 0 ? { detail: refused.reason } : {} };
  }
  refusal(factId) {
    return this.session.refusalOf(factId);
  }
  /**
   * An effect's release once it is final, else null. Chronolog verifies it against this replica's own
   * final prefix (`isVerifiedEffectRelease`), so whoever delivers the effect can demand one.
   */
  async finalRelease(effectId) {
    if (!this.registeredAtFinalCut() || this.dispute()) return null;
    const read = await readSessionEffects(this.session).release(effectId);
    return read.kind === "released" ? read.release : null;
  }
  async provisionalRelease(effectId) {
    this.requireRegistered();
    return await this.session.query(this.domain, "effects", { query: "release", arguments: { effectId } });
  }
  /** Chronolog's checkpoint of the ledger domain (`chronolog-checkpoint/v4`). */
  async exportCheckpoint() {
    if (!this.registeredAtFinalCut() || this.dispute()) return null;
    return await this.session.exportCheckpoint(this.domain);
  }
};
async function putContent(cas, content) {
  const program = await cas.put(content.program, [], "public"), interpreter = await cas.put(content.interpreter, [], "public");
  if ("cas:sha256-" + await cas.put(utf82(EFFECTS_PROGRAM_SOURCE), [], "public") !== EFFECTS_PROGRAM_REF) throw new Error("effects program ref mismatch");
  prollyTablesBackend(cas).empty();
  return { program: "cas:sha256-" + program, interpreter: "cas:sha256-" + interpreter };
}
function refusalCode(reason) {
  if (reason === void 0) return "refused";
  return reason.split(": ")[0];
}

export {
  VOTERS,
  voterGroup,
  votersNeeded,
  GATED,
  handToVoters,
  changeVoters,
  assertFloatFreeWasm,
  CrlWasmInterpreter,
  CRL_INTERPRETER_SHA256,
  CRL_INTERPRETER_REF,
  loadDefaultCrlInterpreter,
  LEDGER_FACT_FUEL,
  LEDGER_BUILTINS,
  CRL_REGISTRY_NAME,
  CRL_PROFILE,
  ledgerRegistration,
  MAX_GENESIS_BYTES,
  transitionPayload,
  intentMessage,
  LedgerSession,
  putContent
};
