/**
 * Validated Theme & Design Tokens (Spec 19 §6).
 *
 * Contrast, minimum font size, and pinned font stacks are checked **once per theme** at load time
 * (preventing low-contrast themes or untrusted external font URLs), while runtime checks in `seen.ts`
 * verify position, covering, opacity, and CSS-text hygiene.
 */

export interface UiTheme {
  readonly name: string
  readonly mode: 'light' | 'dark'
  /** Hex `#rrggbb` palette colors. */
  readonly palette: {
    readonly background: string
    readonly surface: string
    readonly text: string
    readonly textSecondary: string
    readonly primary: string
    readonly primaryContrast: string
    readonly error: string
    readonly border: string
  }
  /** Must be one of the pinned system/shell font stacks (never arbitrary external URLs). */
  readonly fontStack: 'system' | 'editorial' | 'mono' | 'rounded'
  /** Base body font size in px (>= 13, <= 24). */
  readonly baseFontPx: number
  /** Corner radius in px (0..24). */
  readonly radiusPx: number
}

export const PINNED_FONT_STACKS: Readonly<Record<UiTheme['fontStack'], string>> = {
  system: 'system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif',
  editorial: 'ui-serif, Georgia, Cambria, "Times New Roman", serif',
  mono: 'ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace',
  rounded: 'ui-rounded, "SF Pro Rounded", system-ui, sans-serif',
}

export const DEFAULT_LIGHT_THEME: UiTheme = {
  name: 'Chronolog Light',
  mode: 'light',
  palette: {
    background: '#f6f6f5',
    surface: '#ffffff',
    text: '#191919',
    textSecondary: '#575757',
    primary: '#1565c0',
    primaryContrast: '#ffffff',
    error: '#c62828',
    border: '#deddd9',
  },
  fontStack: 'system',
  baseFontPx: 16,
  radiusPx: 10,
}

export const DEFAULT_DARK_THEME: UiTheme = {
  name: 'Chronolog Dark',
  mode: 'dark',
  palette: {
    background: '#121212',
    surface: '#1b1b1e',
    text: '#f2f2f2',
    textSecondary: '#b3b3b8',
    primary: '#64b5f6',
    primaryContrast: '#0b1929',
    error: '#ef9a9a',
    border: '#323238',
  },
  fontStack: 'system',
  baseFontPx: 16,
  radiusPx: 10,
}

function parseHex(hex: string): readonly [number, number, number] | null {
  const m = /^#([0-9a-f]{6})$/iu.exec(hex.trim())
  if (!m) return null
  const n = Number.parseInt(m[1]!, 16)
  return [(n >> 16) & 255, (n >> 8) & 255, n & 255]
}

function relLuminance([r, g, b]: readonly [number, number, number]): number {
  const ch = (v: number) => { const s = v / 255; return s <= 0.03928 ? s / 12.92 : ((s + 0.055) / 1.055) ** 2.4 }
  return 0.2126 * ch(r) + 0.7152 * ch(g) + 0.0722 * ch(b)
}

export function hexContrast(a: string, b: string): number {
  const ca = parseHex(a), cb = parseHex(b)
  if (!ca || !cb) return 0
  const l1 = relLuminance(ca), l2 = relLuminance(cb)
  return (Math.max(l1, l2) + 0.05) / (Math.min(l1, l2) + 0.05)
}

export interface ThemeValidation {
  readonly ok: boolean
  readonly issues: readonly string[]
}

/** Validate a theme once before applying it: WCAG AA body contrast (>= 4.5), button/accent contrast (>= 3.0), safe font stack and size. */
export function validateTheme(theme: UiTheme): ThemeValidation {
  const issues: string[] = []
  if (!Object.hasOwn(PINNED_FONT_STACKS, theme.fontStack)) issues.push(`unpinned font stack: ${String(theme.fontStack)}`)
  if (!Number.isFinite(theme.baseFontPx) || theme.baseFontPx < 13 || theme.baseFontPx > 24) issues.push(`baseFontPx out of range [13, 24]: ${theme.baseFontPx}`)
  if (!Number.isFinite(theme.radiusPx) || theme.radiusPx < 0 || theme.radiusPx > 24) issues.push(`radiusPx out of range [0, 24]: ${theme.radiusPx}`)

  const p = theme.palette
  for (const [k, v] of Object.entries(p)) if (!parseHex(v)) issues.push(`invalid hex color for palette.${k}: ${v}`)
  if (issues.length === 0) {
    if (hexContrast(p.text, p.background) < 4.5) issues.push('low contrast: text on background (< 4.5)')
    if (hexContrast(p.text, p.surface) < 4.5) issues.push('low contrast: text on surface (< 4.5)')
    if (hexContrast(p.textSecondary, p.surface) < 4.5) issues.push('low contrast: textSecondary on surface (< 4.5)')
    if (hexContrast(p.primaryContrast, p.primary) < 4.5) issues.push('low contrast: primaryContrast on primary (< 4.5)')
    if (hexContrast(p.primary, p.surface) < 3.0) issues.push('low contrast: primary on surface (< 3.0)')
    if (hexContrast(p.error, p.surface) < 3.0) issues.push('low contrast: error on surface (< 3.0)')
  }
  return { ok: issues.length === 0, issues }
}

/** Convert a validated `UiTheme` to scoped CSS custom properties applied on the shell root. */
export function themeCssVars(theme: UiTheme): Readonly<Record<string, string>> {
  const check = validateTheme(theme)
  if (!check.ok) throw new Error(`Invalid UiTheme "${theme.name}": ${check.issues.join('; ')}`)
  return {
    '--page': theme.palette.background,
    '--surface': theme.palette.surface,
    '--ink': theme.palette.text,
    '--quiet': theme.palette.textSecondary,
    '--accent': theme.palette.primary,
    '--accent-ink': theme.palette.primaryContrast,
    '--error': theme.palette.error,
    '--line': theme.palette.border,
    '--radius': `${theme.radiusPx}px`,
    '--font': PINNED_FONT_STACKS[theme.fontStack],
    '--font-size': `${theme.baseFontPx}px`,
  }
}
