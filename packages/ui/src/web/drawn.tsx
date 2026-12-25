/** A chart, and an editor for longer texts. */
import { json } from '@codemirror/lang-json'
import { javascript } from '@codemirror/lang-javascript'
import { markdown } from '@codemirror/lang-markdown'
import { EditorState } from '@codemirror/state'
import { basicSetup, EditorView } from 'codemirror'
import { useEffect, useId, useRef, useState } from 'react'
import { Label } from 'react-aria-components'
import type { ChartProps, Num, Point } from '../catalogue.js'
import { digits, near } from './plain.js'
import { useHeld, type Parts } from './screen.js'

const HUES = 8
/** At most eight hues. What comes after them is one grey share, and each of its points is in the table below all the same. */
const Share = ({ points, total }: { readonly points: readonly Point[]; readonly total: number }) =>
  <div className="ui-share" aria-hidden>{points.map((p, i) => near(p.value) > 0 && <span key={p.key} title={`${p.label}: ${digits(p.value)}`} data-hue={i < HUES ? i + 1 : 0} style={{ flexGrow: near(p.value) / total }} />)}</div>
function Line({ points, max }: { readonly points: readonly Point[]; readonly max: number }) {
  const [at, point] = useState<number | null>(null), W = 600, H = 180, x = (i: number) => (points.length < 2 ? W / 2 : 8 + i * (W - 16) / (points.length - 1)), y = (v: Num) => H - 8 - (max > 0 ? near(v) / max : 0) * (H - 16)
  return <div className="ui-line"><svg viewBox={`0 0 ${W} ${H}`} aria-hidden preserveAspectRatio="none" onPointerLeave={() => point(null)}
    onPointerMove={e => { const b = e.currentTarget.getBoundingClientRect(); point(Math.max(0, Math.min(points.length - 1, Math.round(((e.clientX - b.left) / b.width * W - 8) / ((W - 16) / Math.max(1, points.length - 1)))))) }}>
    {[0, 0.5, 1].map(g => <line key={g} x1="0" x2={W} y1={H - 8 - g * (H - 16)} y2={H - 8 - g * (H - 16)} className="ui-grid-line" />)}
    <polyline points={points.map((p, i) => `${x(i)},${y(p.value)}`).join(' ')} />
    {at !== null && points[at] && <line x1={x(at)} x2={x(at)} y1="0" y2={H} className="ui-cross" />}</svg>
    <p className="ui-quiet">{at !== null && points[at] ? `${points[at].label}: ${digits(points[at].value)}` : points.length > 0 ? `${points[0]!.label} to ${points.at(-1)!.label}, at most ${digits(points.reduce((m, p) => (BigInt(p.value) > BigInt(m) ? p.value : m), 0 as Num))}` : 'Nothing yet'}</p></div>
}
/** Each point by its name and value, and to be chosen. In a bar chart it is the chart, and beside the others it is what they say. */
const Points = ({ points, max, look, choose }: { readonly points: readonly Point[]; readonly max: number; readonly look: ChartProps['look']; readonly choose: (key: string) => void }) =>
  <ul className="ui-points">{points.map((p, i) => <li key={p.key}><button type="button" onClick={() => choose(p.key)}>
    {look === 'share' && <span aria-hidden className="ui-key" data-hue={i < HUES ? i + 1 : 0} />}<span className="ui-point-label">{p.label}</span>
    {look === 'bars' && <span aria-hidden className="ui-bar"><span style={{ width: `${max > 0 ? near(p.value) / max * 100 : 0}%` }} /></span>}<span className="ui-point-value">{digits(p.value)}</span></button></li>)}</ul>

const LANGUAGES: Readonly<Record<string, () => ReturnType<typeof markdown>>> = { markdown: () => markdown(), javascript: () => javascript(), typescript: () => javascript({ typescript: true }), json: () => json() }

export const drawn = {
  chart({ props: { label, look, points }, say }) {
    const id = useId(), max = Math.max(0, ...points.map(p => near(p.value))), total = points.reduce((n, p) => n + near(p.value), 0), list = <Points points={points} max={max} look={look} choose={key => say(['chose', key])} />
    return <figure className="ui-chart" aria-labelledby={id}><figcaption id={id}>{label}</figcaption>{look === 'share' && total > 0 && <Share points={points} total={total} />}{look === 'line' && <Line points={points} max={max} />}{list}</figure>
  },
  editor({ props: { label, language, value }, say }) {
    const id = useId(), box = useRef<HTMLDivElement>(null), view = useRef<EditorView | null>(null), [text, hold] = useHeld(value), said = useRef({ hold, say })
    said.current = { hold, say }
    useEffect(() => {
      const made = view.current = new EditorView({ parent: box.current!, state: EditorState.create({ doc: value, extensions: [basicSetup, ...(LANGUAGES[language] ? [LANGUAGES[language]()] : []), EditorView.lineWrapping, EditorView.contentAttributes.of({ 'aria-labelledby': id }),
        EditorView.updateListener.of(u => { if (u.docChanged && !u.transactions.some(t => t.isUserEvent('told'))) { const typed = u.state.doc.toString().toWellFormed(); said.current.hold(typed); said.current.say(['typed', typed]) } })] }) })
      return () => { made.destroy(); view.current = null }
      // The text comes in below, without a new editor
      // eslint-disable-next-line react-hooks/exhaustive-deps
    }, [language, id])
    useEffect(() => {
      const at = view.current, is = at?.state.doc.toString()
      if (!at || is === undefined || is === text) return
      // Only what is different, so that the caret stays where it was
      let from = 0, end = 0
      while (from < is.length && from < text.length && is[from] === text[from]) from++
      while (end < is.length - from && end < text.length - from && is.at(-1 - end) === text.at(-1 - end)) end++
      at.dispatch({ changes: { from, to: is.length - end, insert: text.slice(from, text.length - end) }, userEvent: 'told' })
    }, [text])
    return <div className="ui-field ui-editor"><Label elementType="span" id={id}>{label}</Label><div ref={box} /></div>
  },
} satisfies Partial<Parts>
