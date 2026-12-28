import { readdirSync, readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'

/** `rust.ts` as the released package has it (`scripts/package.ts`): the modules it ships, instead of a build of the sources. */
export const buildModule = (kind: 'rules' | 'contracts', name: string): string => fileURLToPath(new URL(`./content/${kind === 'rules' ? '' : 'contracts/'}${name}.wasm`, import.meta.url))
export const contract = (name: string): Uint8Array => new Uint8Array(readFileSync(buildModule('contracts', name)))
export const contracts = (): string[] => readdirSync(new URL('./content/contracts/', import.meta.url)).flatMap(file => file.endsWith('.wasm') ? [file.slice(0, -5)] : [])
