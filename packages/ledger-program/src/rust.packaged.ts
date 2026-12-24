import { readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

/** `rust.ts` as the released package has it (`scripts/package.ts`): the modules it ships, instead of a build of the sources. */
export const buildModules = (...names: string[]): string[] => names.map(name => fileURLToPath(new URL(`./content/${name}.wasm`, import.meta.url)))
export const contract = (name: string): Uint8Array => new Uint8Array(readFileSync(new URL(`./content/contracts/${name}.wasm`, import.meta.url)))
