/** Components with many things: any number of them, since only those in sight are there. */
import { useMemo, type Key } from 'react'
import {
  Button, Cell, Collection, Column, GridList, GridListItem, ListLayout, Row, Table, TableBody, TableHeader, TableLayout, Tree, TreeItem, TreeItemContent, useDragAndDrop, Virtualizer, type DropItem,
} from 'react-aria-components'
import type { BoardProps, Card, Choice, TreeNode } from '../catalogue.js'
import { Chevron, Grip } from './plain.js'
import { useHeld, type Parts } from './screen.js'

const ROW = { rowHeight: 44 }, TWO = { estimatedRowHeight: 58 }, CARD = { estimatedRowHeight: 64, gap: 8, padding: 8 }, CELLS = { rowHeight: 40, headingHeight: 38 }
/** A list is as high as what is in it, up to what fits on a screen. Only the rows that are seen are drawn, so the browser can't know that by itself. `each`: a guess for rows of any height. */
const high = (rows: number, each: number, more = 2) => ({ height: `min(${Math.max(rows, 1) * each + more}px, 460px, 62vh)` })
const text = async (items: readonly DropItem[], type: string): Promise<string | null> => { const it = items.find(i => i.kind === 'text' && i.types.has(type)); return it?.kind === 'text' ? it.getText(type) : null }
const idOf = <T extends { readonly key: string }>(xs: readonly T[]) => xs.map(x => ({ ...x, id: x.key }))

const CARDS = 'application/x-ui-card'
function Lane({ lane, cards, say }: { readonly lane: Choice; readonly cards: readonly Card[]; readonly say: (event: readonly ['dropped', string, string] | readonly ['opened', string]) => void }) {
  const drop = async (items: readonly DropItem[]) => { const key = await text(items, CARDS); if (key !== null) say(['dropped', key, lane.key]) }
  const { dragAndDropHooks } = useDragAndDrop({
    getItems: keys => [...keys].map(k => ({ [CARDS]: String(k), 'text/plain': cards.find(c => c.key === k)?.title ?? '' })), acceptedDragTypes: [CARDS], getDropOperation: () => 'move',
    onRootDrop: e => { void drop(e.items) },
  })
  const items = useMemo(() => idOf(cards), [cards])
  return <section className="ui-lane" data-lane={lane.key}><h3>{lane.label} <span>{cards.length}</span></h3>
    <Virtualizer layout={ListLayout} layoutOptions={CARD}><GridList aria-label={lane.label} items={items} dragAndDropHooks={dragAndDropHooks} onAction={key => say(['opened', String(key)])} renderEmptyState={() => <p className="ui-quiet">No cards</p>}>
      {c => <GridListItem id={c.id} textValue={c.title} className="ui-card-item"><Button slot="drag" aria-label={`Move ${c.title}`}><Grip /></Button><div><span>{c.title}</span>{c.detail !== null && <small>{c.detail}</small>}</div></GridListItem>}
    </GridList></Virtualizer></section>
}
/** The cards of each lane, the same array for as long as nothing in it changed, so that only two lanes are drawn anew when a card goes from one to the other. */
function useLanes({ lanes, cards }: Pick<BoardProps, 'lanes' | 'cards'>): ReadonlyMap<string, readonly Card[]> {
  const was = useMemo(() => new Map<string, readonly Card[]>(), [])
  return useMemo(() => {
    const now = new Map<string, Card[]>(lanes.map(l => [l.key, []]))
    for (const c of cards) now.get(c.lane)?.push(c)
    for (const [lane, xs] of now) {
      const old = was.get(lane)
      if (!old || old.length !== xs.length || old.some((c, i) => c.key !== xs[i]!.key || c.title !== xs[i]!.title || c.detail !== xs[i]!.detail)) was.set(lane, xs)
    }
    return new Map(was)
  }, [lanes, cards, was])
}

const ORDER = 'application/x-ui-order'
interface Branch extends TreeNode { readonly id: string; readonly inside: Branch[] }
const branch = (n: Branch) => <TreeItem id={n.id} textValue={n.label}>
  <TreeItemContent>{n.inside.length > 0 ? <Button slot="chevron"><Chevron /></Button> : <span className="ui-no-chevron" />}<span>{n.label}</span></TreeItemContent><Collection items={n.inside}>{branch}</Collection></TreeItem>

export const many = {
  items({ props: { label, items }, say }) {
    const all = useMemo(() => idOf(items), [items])
    const two = items.some(i => i.detail !== null)
    return <Virtualizer layout={ListLayout} layoutOptions={two ? TWO : ROW}><GridList className="ui-items" style={high(items.length, two ? TWO.estimatedRowHeight : ROW.rowHeight)} aria-label={label} items={all} onAction={key => say(['opened', String(key)])} renderEmptyState={() => <p className="ui-quiet">Nothing here</p>}>
      {i => <GridListItem className="ui-item" id={i.id} textValue={i.title}><span>{i.title}</span>{i.detail !== null && <small>{i.detail}</small>}</GridListItem>}
    </GridList></Virtualizer>
  },
  order({ props: { label, items }, say }) {
    const [are, hold] = useHeld(items), all = useMemo(() => idOf(are), [are])
    const { dragAndDropHooks } = useDragAndDrop({
      getItems: keys => [...keys].map(k => ({ [ORDER]: String(k), 'text/plain': are.find(i => i.key === k)?.label ?? '' })), acceptedDragTypes: [ORDER], getDropOperation: () => 'move',
      onReorder({ keys, target }) {
        const key = String([...keys][0]), rest = are.filter(i => i.key !== key), at = rest.findIndex(i => i.key === target.key) + (target.dropPosition === 'after' ? 1 : 0)
        if (key === target.key || rest.length === are.length) return
        const now = [...rest.slice(0, at), are.find(i => i.key === key)!, ...rest.slice(at)]
        if (now.every((x, i) => x.key === are[i]!.key)) return
        hold(now); say(['moved', key, rest[at]?.key ?? null])
      },
    })
    return <GridList className="ui-items ui-order" aria-label={label} items={all} dragAndDropHooks={dragAndDropHooks}>
      {i => <GridListItem className="ui-item" id={i.id} textValue={i.label}><Button slot="drag" aria-label={`Move ${i.label}`}><Grip /></Button><span>{i.label}</span></GridListItem>}</GridList>
  },
  table({ props: { label, columns, rows, sorted }, say }) {
    const all = useMemo(() => idOf(rows), [rows]), heads = useMemo(() => idOf(columns), [columns])
    return <div className="ui-table"><Virtualizer layout={TableLayout} layoutOptions={CELLS}><Table aria-label={label} style={high(rows.length, CELLS.rowHeight, CELLS.headingHeight + 2)} onRowAction={key => say(['opened', String(key)])} onSortChange={s => say(['sorted', String(s.column)])}
      {...(sorted ? { sortDescriptor: { column: sorted.column, direction: sorted.down ? 'descending' as const : 'ascending' as const } } : {})}>
      <TableHeader columns={heads}>{c => <Column id={c.id} isRowHeader={c.id === columns[0]!.key} allowsSorting className={c.isNumber ? 'ui-number' : ''}>{({ sortDirection }) => <span>{c.label}{sortDirection !== undefined && <span aria-hidden>{sortDirection === 'descending' ? ' ↓' : ' ↑'}</span>}</span>}</Column>}</TableHeader>
      <TableBody items={all} renderEmptyState={() => <p className="ui-quiet">Nothing here</p>}>{r => <Row id={r.id} columns={heads}>{c => { const i = columns.findIndex(x => x.key === c.id); return <Cell className={c.isNumber ? 'ui-number' : ''}>{r.cells[i] ?? ''}</Cell> }}</Row>}</TableBody>
    </Table></Virtualizer></div>
  },
  tree({ props: { label, nodes, opened, current }, say }) {
    const top = useMemo(() => {
      const all = new Map<string, Branch>(nodes.map(n => [n.key, { ...n, id: n.key, inside: [] }])), out: Branch[] = []
      for (const n of all.values()) (n.parent === null ? out : all.get(n.parent)?.inside ?? out).push(n)
      return out
    }, [nodes])
    return <Tree className="ui-tree" aria-label={label} items={top} expandedKeys={[...opened]} selectionMode="single" selectionBehavior="replace" selectedKeys={current === null ? [] : [current]}
      onSelectionChange={keys => { const key = [...(keys as Set<Key>)][0]; if (key !== undefined) say(['chose', String(key)]) }}
      onExpandedChange={now => { const key = [...now].map(String).find(k => !opened.includes(k)) ?? opened.find(k => !now.has(k)); if (key !== undefined) say(['set', key, now.has(key)]) }}>{branch}</Tree>
  },
  board({ props, say }) {
    // A card stays where it was dropped while the log takes it
    const [cards, hold] = useHeld(props.cards), lanes = useLanes({ lanes: props.lanes, cards })
    return <div role="group" aria-label={props.label} className="ui-board">{props.lanes.map(l => <Lane key={l.key} lane={l} cards={lanes.get(l.key)!} say={event => {
      if (event[0] === 'dropped') { const [, key, lane] = event; if (cards.some(c => c.key === key && c.lane === lane)) return; hold(cards.map(c => (c.key === key ? { ...c, lane } : c))) }
      say(event)
    }} />)}</div>
  },
} satisfies Partial<Parts>
