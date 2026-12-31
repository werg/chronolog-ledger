/**
 * Assemble the demo into a directory Tendriller can use as a page's sources:
 * `pnpm --filter @chronolog-ledger/page-demo build <directory>`, default `examples/page-demo/dist`.
 */
import { stripTypeScriptTypes } from 'node:module'
import { cp, mkdir, readdir, readFile, writeFile } from 'node:fs/promises'
import { join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { buildPageFiles } from '@chronolog-ledger/page/build'

export async function buildDemo(out: string): Promise<void> {
  await mkdir(out, { recursive: true })
  const pageDir = fileURLToPath(new URL('./page/', import.meta.url))
  for (const name of await readdir(pageDir)) {
    if (name.endsWith('.d.ts') || name.endsWith('.d.mts')) continue
    const src = join(pageDir, name)
    if (name.endsWith('.ts')) {
      const code = await readFile(src, 'utf8')
      await writeFile(join(out, name.replace(/\.ts$/, '.mjs')), stripTypeScriptTypes(code, { mode: 'strip' }))
    } else {
      await cp(src, join(out, name), { recursive: true })
    }
  }
  for (const [name, content] of Object.entries(await buildPageFiles())) await writeFile(join(out, name), content)
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const out = resolve(process.argv[2] ?? fileURLToPath(new URL('./dist/', import.meta.url)))
  await buildDemo(out)
  console.log(out)
}
