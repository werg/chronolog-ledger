export interface BundleOptions {
    /**
     * Replace the entry's `chronolog:crypto` signature check with a module exporting
     * `verifyMLDSA65(publicKeyHex, message, signatureHex)`. Only Lean-parity tests use it, to run the
     * production reducer on the Lean oracle's fixture keys; every other bundle verifies ML-DSA-65.
     */
    readonly cryptoModule?: string;
}
/**
 * Bundle the ledger reducer into one ES module for Chronolog's QuickJS sandbox. The build is
 * deterministic (pinned esbuild, paths relative to the repository root), so the module's CAS hash
 * is the program pin a binding names.
 *
 * The module's top level only defines functions: the kernel (core, CRL, transition) is an IIFE run on
 * the first `reduce` or kernel query. Another program's `ctx.query` (the effects program reading an
 * intention) loads this module on a nested QuickJS stack of an eighth of its length, at most 32 KiB
 * (`quickjsNestedStackBytes`): 20 KiB here, too small to evaluate the kernel's module initialisers
 * (`Maximum call stack size exceeded`). The `intention` query needs none of them.
 * TODO(upstream: a nested ctx.query stack that admits any module the outer budget admits; then bundle
 * the kernel as an ordinary ES module).
 */
export declare function bundleLedgerReducer(options?: BundleOptions): Promise<string>;
