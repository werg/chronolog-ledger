/** Writes src/catalogue.ts, after formal/ui/run/lists.sh: node_modules/.bin/tsx packages/ui/scripts/catalogue.ts */
import { readFile, writeFile } from 'node:fs/promises'
import { catalogueOf, typesOf } from '../src/app.js'

const at = (path: string) => new URL(`../${path}`, import.meta.url)
await writeFile(at('src/catalogue.ts'), typesOf(catalogueOf(await readFile(at('../../formal/ui/out/Ui.export'), 'utf8'))))
