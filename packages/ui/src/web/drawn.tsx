/** What is drawn of numbers. */
import { useId, useState } from 'react'
import type { ChartProps, Num, Point } from '../catalogue.js'
import { digits, near } from './plain.js'
import { across } from './heard.js'
import type { Parts } from './screen.js'

const HUES = 8
/** At most eight hues. What comes after them is one grey share, and each of its points is in the table below all the same. */
const Share = ({ points, total }: { readonly points: readonly Point[]; readonly total: number }) =>
  <div className="ui-share" aria-hidden>{points.map((p, i) => near(p.value) > 0 && <span key={p.key} title={`${p.label}: ${digits(p.value)}`} data-hue={i < HUES ? i + 1 : 0} style={{ flexGrow: near(p.value) / total }} />)}</div>
function Line({ points, max }: { readonly points: readonly Point[]; readonly max: number }) {
  const [at, point] = useState<number | null>(null), W = 600, H = 180, x = (i: number) => (points.length < 2 ? W / 2 : 8 + i * (W - 16) / (points.length - 1)), y = (v: Num) => H - 8 - (max > 0 ? near(v) / max : 0) * (H - 16)
  return <div className="ui-line"><svg viewBox={`0 0 ${W} ${H}`} aria-hidden preserveAspectRatio="none" onPointerLeave={() => point(null)}
    onPointerMove={e => point(Math.max(0, Math.min(points.length - 1, Math.round((across(e) * W - 8) / ((W - 16) / Math.max(1, points.length - 1))))))}>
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


export const drawn = {
  chart({ props: { label, look, points }, say }) {
    const id = useId(), max = Math.max(0, ...points.map(p => near(p.value))), total = points.reduce((n, p) => n + near(p.value), 0), list = <Points points={points} max={max} look={look} choose={key => say(['chose', key])} />
    return <figure className="ui-chart" aria-labelledby={id}><figcaption id={id}>{label}</figcaption>{look === 'share' && total > 0 && <Share points={points} total={total} />}{look === 'line' && <Line points={points} max={max} />}{list}</figure>
  },
} satisfies Partial<Parts>
