import { fileURLToPath } from 'node:url'

/** `rust.ts` as the released package has it (`scripts/package.ts`): the modules it ships, instead of a build of the sources. */
export const buildModules = (...names: string[]): string[] => names.map(name => fileURLToPath(new URL(`./content/${name}.wasm`, import.meta.url)))
