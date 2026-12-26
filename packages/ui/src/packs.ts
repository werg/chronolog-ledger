/**
 * Pluggable, hash-pinned Library Packs (Spec 19 §6–§7).
 *
 * Each Library Pack pins its exact component contract hash (`libraryPackHash`) so alternative UIs
 * and custom frontends can choose between Material UI (`mui`), Radix+Tailwind (`radix-tailwind`),
 * or zero-library `safe-mode` over the exact same verified Lean `App` and `CommandGuard`.
 */
import { createHash } from 'node:crypto'
import elementsJson from '../../../formal/ui/Ui/elements.json' with { type: 'json' }

export type PackId = 'mui' | 'radix-tailwind' | 'safe-mode'

export interface LibraryPackManifest {
  readonly id: PackId
  readonly title: string
  readonly elements: readonly string[]
  readonly sha256: string
}

const hashOf = (id: string, names: readonly string[], extra = ''): string =>
  createHash('sha256').update(`${id}\0${[...names].sort().join(',')}\0${extra}`).digest('hex')

const MUI_ELEMENTS = Object.keys(elementsJson.elements).sort()
const RADIX_ELEMENTS = [
  'Alert', 'AlertTitle', 'Box', 'Button', 'ButtonGroup', 'Card', 'CardActionArea', 'CardContent', 'CardHeader',
  'Checkbox', 'Chip', 'Container', 'Dialog', 'DialogActions', 'DialogContent', 'DialogTitle', 'Divider',
  'Icon', 'IconButton', 'Img', 'Link', 'Paper', 'Stack', 'Switch', 'Tab', 'Tabs', 'TextField', 'Typography',
] as const

export const LIBRARY_PACKS: Readonly<Record<PackId, LibraryPackManifest>> = {
  mui: {
    id: 'mui',
    title: 'Material UI + MUI X + CodeMirror',
    elements: MUI_ELEMENTS,
    sha256: hashOf('mui', MUI_ELEMENTS, JSON.stringify(elementsJson)),
  },
  'radix-tailwind': {
    id: 'radix-tailwind',
    title: 'Radix Semantics + Design Tokens (Zero-MUI)',
    elements: RADIX_ELEMENTS,
    sha256: hashOf('radix-tailwind', RADIX_ELEMENTS, 'radix-tailwind/v1'),
  },
  'safe-mode': {
    id: 'safe-mode',
    title: 'Zero-Library Safe Mode (Guard-direct HTML)',
    elements: [],
    sha256: hashOf('safe-mode', [], 'safe-mode/v1'),
  },
}

/** Verify that a user-pinned pack hash matches the installed pack manifest. */
export function verifyPackPin(id: PackId, expectedSha256: string): boolean {
  return LIBRARY_PACKS[id].sha256 === expectedSha256
}
