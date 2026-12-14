import { defineConfig } from 'vitest/config'
import { fileURLToPath } from 'node:url'
import { dirname, resolve } from 'node:path'

const root = dirname(fileURLToPath(import.meta.url))

export default defineConfig({
  resolve: {
    alias: {
      // Subpaths first: an alias matches as a prefix.
      '@chronolog-ledger/core/prolly': resolve(root, 'packages/core/src/chronolog-prolly/index.ts'),
      '@chronolog-ledger/core/kernel-cbor': resolve(root, 'packages/core/src/chronolog-kernel/cbor-helper.ts'),
      '@chronolog-ledger/core/finality': resolve(root, 'packages/core/src/chronolog-finality/finality-certificate.ts'),
      '@chronolog-ledger/core': resolve(root, 'packages/core/src/index.ts'),
      '@chronolog-ledger/crl-ref': resolve(root, 'packages/crl-ref/src/index.ts'),
      '@chronolog-ledger/ledger-program': resolve(root, 'packages/ledger-program/src/index.ts'),
      '@chronolog-ledger/runtime': resolve(root, 'packages/runtime/src/index.ts'),
      // The vendored Chronolog copies (packages/core/src/chronolog-*) import these package names.
      '@chronolog/canonical': resolve(root, 'packages/core/src/chronolog-canonical/index.ts'),
      '@chronolog/records': resolve(root, 'packages/core/src/chronolog-records.ts'),
    },
  },
  test: {
    include: ['packages/**/*.test.ts', 'conformance/**/*.test.ts', 'examples/**/*.test.ts'],
    environment: 'node',
    testTimeout: 60000,
  },
})
