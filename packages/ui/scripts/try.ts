/** Try an app: `node_modules/.bin/tsx packages/ui/scripts/try.ts Board Board.app Board.rules "Tasks"`, after `formal/ui/run/export.sh Board Board.app …`. Then open the address. */
import { readFile } from 'node:fs/promises'
import { createServer } from 'node:http'
import { buildTry } from '../src/build.js'

const [module = 'Board', app = 'Board.app', rules = 'Board.rules', title = 'Tasks'] = process.argv.slice(2)
const files = await buildTry({ export: await readFile(new URL(`../../../formal/ui/out/${module}.export`, import.meta.url), 'utf8'), app, rules, title, topic: 'app' })
const server = createServer((request, response) => {
  const name = (request.url ?? '/').slice(1) || 'index.html', body = Object.hasOwn(files, name) ? files[name as keyof typeof files] : undefined
  response.writeHead(body === undefined ? 404 : 200, { 'content-type': name.endsWith('.html') ? 'text/html' : 'text/javascript', 'cache-control': 'no-store' }).end(body ?? '')
})
server.listen(Number(process.env['PORT'] ?? 0), '127.0.0.1', () => { const at = server.address(); console.log(`http://127.0.0.1:${typeof at === 'object' ? at!.port : ''}/`) })
