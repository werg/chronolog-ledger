/**
 * The same proofs before a second proof checker, nanoda (https://github.com/ammkrn/nanoda_lib): another program in another language, by other people. A log goes by `lean-program`. This
 * is for whoever makes an app or relies on one and doesn't want to go by a single kernel. It says whether the proofs are proofs; that they are of what an owner asks for is
 * `lean-program check`'s to say.
 */
import { spawn } from 'node:child_process'
import { mkdtemp, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

const AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
interface LeanNamePart { readonly pre: number; readonly str?: string; readonly i?: number }
interface LeanThm { readonly name: number; readonly type: number; readonly value: number; readonly levelParams: readonly number[] }
interface LeanRow { readonly in?: number; readonly str?: LeanNamePart; readonly num?: LeanNamePart; readonly thm?: LeanThm }

/** A release leaves out the proofs of the theorems that its spec has pinned (`pack.ts`), so here they are axioms. `ui second` looks at these proofs too, in the whole export. */
export function assuming(release: string, { pins }: { readonly pins: Readonly<Record<string, string | null>> }): { readonly exported: string; readonly axioms: readonly string[] } {
  const names = [''], axioms: string[] = []
  const rows = release.split('\n').filter(Boolean).map(line => {
    const row = JSON.parse(line) as LeanRow, { thm } = row
    if (row.in !== undefined) { const part = row.str ?? row.num!; names[row.in] = (part.pre === 0 ? '' : `${names[part.pre]}.`) + (part.str ?? part.i) }
    if (!thm || thm.value !== thm.type || !pins[names[thm.name]!]) return line
    axioms.push(names[thm.name]!)
    return JSON.stringify({ axiom: { name: thm.name, type: thm.type, levelParams: thm.levelParams, isUnsafe: false } })
  })
  return { exported: rows.join('\n') + '\n', axioms }
}

/** `binary`: where nanoda is. Throws what it says if one of the proofs isn't one, or if anything rests on an axiom that is neither Lean's own three nor one of `axioms`. */
export async function second(binary: string, exported: string | Uint8Array, axioms: readonly string[] = []): Promise<void> {
  const dir = await mkdtemp(join(tmpdir(), 'second-'))
  try {
    await writeFile(join(dir, 'config.json'), JSON.stringify({
      use_stdin: true, num_threads: 4, stack_size_bytes: 2 ** 28, permitted_axioms: [...AXIOMS, ...axioms], unpermitted_axiom_hard_error: true, nat_extension: true, string_extension: true, print_success_message: true,
    }))
    await new Promise<void>((resolve, reject) => {
      const it = spawn(binary, [join(dir, 'config.json')], { stdio: ['pipe', 'pipe', 'pipe'] }), said: string[] = []
      for (const from of [it.stdout, it.stderr]) from.setEncoding('utf8').on('data', (text: string) => { said.push(text) })
      it.on('error', reject)
      // It may refuse before it has read everything
      it.stdin.on('error', () => {})
      it.on('close', code => { if (code === 0) resolve(); else reject(new Error(`The second checker refuses this: ${said.join('').trim().slice(0, 600)}`)) })
      it.stdin.end(exported)
    })
  } finally { await rm(dir, { recursive: true, force: true }) }
}
