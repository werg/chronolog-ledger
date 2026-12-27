/** The two checkers of a release for Node.js, and what else `lean-program` does for whoever makes an app. */
import { readFile } from 'node:fs/promises'
import { run } from './check.js'
import type { Checkers } from './release.js'

const bytesOf = async (name: string): Promise<Uint8Array> => new Uint8Array(await readFile(new URL(`../wasm/${name}.wasm`, import.meta.url)))
export const checkers = async (): Promise<Checkers> => ({ checker: await bytesOf('lean-program'), second: await bytesOf('lean-second') })
/** `spec` and `take`. They ask nothing of the app. */
export const leanProgram = async (args: readonly string[], exported: Uint8Array): Promise<Uint8Array> => run((await checkers()).checker, ['lean-program', ...args], exported)
