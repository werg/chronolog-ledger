/**
 * Assemble the demo into a directory Tendriller can use as a page's sources:
 * `pnpm --filter page-demo build <directory>`, default `examples/page-demo/dist`.
 */
import { cp, mkdir, writeFile } from 'node:fs/promises'
import { join, resolve } from 'node:path'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { buildPageFiles } from '@chronolog-ledger/page/build'

export async function buildDemo(out: string): Promise<void> {
  await mkdir(out, { recursive: true })
  await cp(fileURLToPath(new URL('./page/', import.meta.url)), out, { recursive: true })
  for (const [name, content] of Object.entries(await buildPageFiles())) await writeFile(join(out, name), content)
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const out = resolve(process.argv[2] ?? fileURLToPath(new URL('./dist/', import.meta.url)))
  await buildDemo(out)
  console.log(out)
}
