/**
 * Pluggable, hash-pinned Library Packs (Spec 19 §6–§7).
 *
 * Zero-dependency browser- and Worker-safe manifest (`packs.test.ts` verifies these pinned SHA-256
 * digests against `formal/ui/Ui/elements.json` on every CI run). Any alternative UI or custom frontend
 * can switch between Material UI (`mui`), Radix+Tailwind (`radix-tailwind`), or zero-library
 * `safe-mode` over the exact same verified Lean `App` and Rattle-proved `CommandGuard`.
 */
import elementsJson from '../../../formal/ui/Ui/elements.json' with { type: 'json' }

export type PackId = 'mui' | 'radix-tailwind' | 'safe-mode'

export interface LibraryPackManifest {
  readonly id: PackId
  readonly title: string
  readonly elements: readonly string[]
  readonly sha256: string
}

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
    sha256: '04e34944cf4aae12334b21ff09b4767163f7a4416160492c3d224f61fc116946',
  },
  'radix-tailwind': {
    id: 'radix-tailwind',
    title: 'Radix Semantics + Design Tokens (Zero-MUI)',
    elements: RADIX_ELEMENTS,
    sha256: '2fe1265773f9a75d773cf3a0f5867a4590eb50e97ea9a81bf425aae37b8075d9',
  },
  'safe-mode': {
    id: 'safe-mode',
    title: 'Zero-Library Safe Mode (Guard-direct HTML)',
    elements: [],
    sha256: 'd694fd8b51ed823ace340f725a0da2abaa7d88e7057d23daaf964ab4014f2de0',
  },
}

/** Verify that a user-pinned pack hash matches the installed pack manifest. */
export function verifyPackPin(id: PackId, expectedSha256: string): boolean {
  return LIBRARY_PACKS[id].sha256 === expectedSha256
}
