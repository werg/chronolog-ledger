import { defineConfig } from 'vitest/config'
import { fileURLToPath } from 'node:url'
import { dirname, resolve } from 'node:path'

const root = dirname(fileURLToPath(import.meta.url))

export default defineConfig({
  resolve: {
    alias: {
      '@chronolog-ledger/core': resolve(root, 'packages/core/src/index.ts'),
      '@chronolog-ledger/ledger-program/rust': resolve(root, 'packages/ledger-program/src/rust.ts'),
      '@chronolog-ledger/ledger-program/world': resolve(root, 'packages/ledger-program/src/world.ts'),
      '@chronolog-ledger/ledger-program/wasm': resolve(root, 'packages/ledger-program/src/wasm.ts'),
      '@chronolog-ledger/ledger-program': resolve(root, 'packages/ledger-program/src/index.ts'),
      '@chronolog-ledger/kit/testing': resolve(root, 'packages/kit/src/testing.ts'),
      '@chronolog-ledger/kit': resolve(root, 'packages/kit/src/index.ts'),
      '@chronolog-ledger/runtime/page': resolve(root, 'packages/runtime/src/ledger-session.ts'),
      '@chronolog-ledger/runtime/topics': resolve(root, 'packages/runtime/src/topics.ts'),
      '@chronolog-ledger/runtime/testing': resolve(root, 'packages/runtime/src/testing.ts'),
      '@chronolog-ledger/ui': resolve(root, 'packages/ui/src'),
      '@chronolog-ledger/runtime/fixture': resolve(root, 'packages/runtime/src/ordered.fixture.ts'),
      '@chronolog-ledger/page/worker': resolve(root, 'packages/page/src/worker.ts'),
      '@chronolog-ledger/page/build': resolve(root, 'packages/page/src/build.ts'),
      '@chronolog-ledger/page': resolve(root, 'packages/page/src/client.ts'),
      '@chronolog-ledger/runtime': resolve(root, 'packages/runtime/src/index.ts'),
    },
  },
  test: {
    include: ['scripts/**/*.test.ts', 'packages/**/*.test.ts', 'conformance/**/*.test.ts', 'examples/**/*.test.ts'],
    environment: 'node',
    globalSetup: ['scripts/build-rust.ts'],
    setupFiles: ['conformance/turn.ts'],
    // Against a test that hangs, and not one on a busy machine
    testTimeout: 300_000,
  },
})
