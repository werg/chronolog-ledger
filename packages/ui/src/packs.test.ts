import { createHash } from 'node:crypto'
import { readFile } from 'node:fs/promises'
import { describe, expect, it } from 'vitest'
import elementsJson from '../../../formal/ui/Ui/elements.json' with { type: 'json' }
import { makeApp, type AppModule } from './app.js'
import { verifyAlternativeUi } from './local-verify.js'
import { LIBRARY_PACKS, verifyPackPin } from './packs.js'
import { Trial } from './testing.js'
import { Screen } from './web/screen.js'
import { DEFAULT_DARK_THEME, DEFAULT_LIGHT_THEME, hexContrast, themeCssVars, validateTheme, type UiTheme } from './web/theme.js'

describe('validated themes & design tokens (Spec 19 §6)', () => {
  it('accepts accessible light and dark themes and generates scoped CSS variables', () => {
    expect(validateTheme(DEFAULT_LIGHT_THEME)).toEqual({ ok: true, issues: [] })
    expect(validateTheme(DEFAULT_DARK_THEME)).toEqual({ ok: true, issues: [] })
    const vars = themeCssVars(DEFAULT_LIGHT_THEME)
    expect(vars['--accent']).toBe('#1565c0')
    expect(vars['--font-size']).toBe('16px')
    expect(hexContrast(DEFAULT_LIGHT_THEME.palette.text, DEFAULT_LIGHT_THEME.palette.surface)).toBeGreaterThan(10)
  })

  it('rejects low-contrast themes, tiny fonts, and unpinned font stacks upfront', () => {
    const lowContrast: UiTheme = {
      ...DEFAULT_LIGHT_THEME,
      palette: { ...DEFAULT_LIGHT_THEME.palette, text: '#cccccc', surface: '#ffffff' },
    }
    expect(validateTheme(lowContrast).ok).toBe(false)
    expect(() => themeCssVars(lowContrast)).toThrow(/low contrast/u)

    const tinyFont: UiTheme = { ...DEFAULT_LIGHT_THEME, baseFontPx: 8 }
    expect(validateTheme(tinyFont).ok).toBe(false)

    const badFont = { ...DEFAULT_LIGHT_THEME, fontStack: 'https://evil.example/spoof.woff2' } as unknown as UiTheme
    expect(validateTheme(badFont).ok).toBe(false)
  })
})

describe('pluggable Library Packs & alternative UIs (Spec 19 §6–§7)', () => {
  it('pins deterministic SHA-256 hashes matching elements.json for MUI, Radix+Tailwind, and Safe Mode packs', () => {
    const hashOf = (id: string, names: readonly string[], extra: string) =>
      createHash('sha256').update(`${id}\0${[...names].sort().join(',')}\0${extra}`).digest('hex')
    expect(LIBRARY_PACKS.mui.sha256).toBe(hashOf('mui', LIBRARY_PACKS.mui.elements, JSON.stringify(elementsJson)))
    expect(LIBRARY_PACKS['radix-tailwind'].sha256).toBe(hashOf('radix-tailwind', LIBRARY_PACKS['radix-tailwind'].elements, 'radix-tailwind/v1'))
    expect(LIBRARY_PACKS['safe-mode'].sha256).toBe(hashOf('safe-mode', [], 'safe-mode/v1'))
    for (const id of ['mui', 'radix-tailwind', 'safe-mode'] as const) {
      const pack = LIBRARY_PACKS[id]
      expect(pack.sha256).toMatch(/^[0-9a-f]{64}$/u)
      expect(verifyPackPin(id, pack.sha256)).toBe(true)
      expect(verifyPackPin(id, '0'.repeat(64))).toBe(false)
    }
    expect(LIBRARY_PACKS.mui.sha256).not.toBe(LIBRARY_PACKS['radix-tailwind'].sha256)
  })

  it('runs the exact same device-locally verified Lean Account app over Radix+Tailwind and Safe Mode without publisher rights', async () => {
    const [release, spec] = await Promise.all([
      readFile(new URL('../../../formal/pay/out/Account.release', import.meta.url)),
      readFile(new URL('../../../formal/pay/out/Account.spec.json', import.meta.url)),
    ])
    const verified = await verifyAlternativeUi({
      release: new Uint8Array(release),
      spec: new Uint8Array(spec),
      module: 'Account',
    })
    const app = await import(/* @vite-ignore */ `data:text/javascript,${encodeURIComponent(verified.code)}`) as AppModule
    const hex = (n: number) => '0'.repeat(62) + n.toString(16).padStart(2, '0')
    const person = (n: number, name: string, has: number) => ({ key: hex(n), id: hex(n), name, source: ['directory'] as const, has, final: has })
    const currency = (n: number, name: string) => ({ name, logId: hex(9), domainId: 'ledger', asset: hex(n) })
    const live = await Trial.of(app, {
      me: hex(1),
      state: {
        me: person(1, 'Ada', 5000),
        accountId: hex(10),
        accountProgram: hex(11),
        allowanceLimit: 2000,
        others: [person(2, 'Bea', 100)],
        currency: currency(4, 'USD'),
        quoteCurrency: currency(5, 'GOLD'),
        offers: [{ rowId: 'r1', give: 500, wantMin: 100, days: 7 }],
      },
    })
    const drawn = live.frame
    // Render the exact same verified Lean View under both Radix+Tailwind and Safe Mode packs
    for (const pack of ['radix-tailwind', 'safe-mode'] as const) {
      const screen = new Screen(() => {}, { pack, theme: DEFAULT_DARK_THEME })
      screen.show({ drawn: drawn.drawn, answered: 0, top: drawn.top, changed: Object.fromEntries(drawn.places), gone: [], sheet: null, trouble: null, newer: false })
      expect(screen.trouble).toBeNull()
      expect(screen.whole()).not.toBeNull()
    }
    await live.did('Tabs', 'onChange', ['picks', 'allowance'])
    await live.did('TextField', 'onChange', ['tells', ['text', '15']])
    const step = await live.click('Change account allowance')
    live.close()
    expect(step?.kind).toBe('sheet')
    if (step?.kind === 'sheet') {
      expect(step.sheet.sentence.title).toBe('Change account allowance')
      expect(step.sheet.sentence.fields).toEqual([
        { label: 'New limit', value: '15.00 USD' },
        { label: 'Signature scope', value: 'Account only (forSigners)' },
      ])
    }
  }, 60_000)
})
