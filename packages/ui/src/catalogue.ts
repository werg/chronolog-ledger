// Made by packages/ui/scripts/ui.ts (lists) of formal/ui/Ui/Catalogue.lean

/** A number, or its digits where a number isn't exact any more. */
export type Num = number | string
export interface BadgeProps { readonly tone: Tone; readonly label: string }
export type Tone = 'plain' | 'quiet' | 'strong' | 'title' | 'heading' | 'good' | 'bad' | 'code'
export type Never = never
export interface BoardProps { readonly label: string; readonly lanes: readonly Choice[]; readonly cards: readonly Card[] }
export interface Choice { readonly key: string; readonly label: string }
export interface Card { readonly key: string; readonly title: string; readonly detail: string | null; readonly lane: string }
export type BoardEvent = readonly ['dropped', string, string] | readonly ['opened', string]
export interface BoxProps { readonly layout: Layout }
export type Layout = 'stack' | 'row' | 'bar' | 'card' | 'grid' | 'split'
export interface ButtonProps { readonly label: string; readonly look: Look; readonly enabled: boolean }
export type Look = 'main' | 'plain' | 'quiet' | 'danger'
export type Pressed = 'pressed'
export interface ChartProps { readonly label: string; readonly look: ChartLook; readonly points: readonly Point[] }
export type ChartLook = 'bars' | 'line' | 'share'
export interface Point { readonly key: string; readonly label: string; readonly value: Num }
export type Chose = readonly ['chose', string]
export interface ChoiceProps { readonly label: string; readonly look: ChoiceLook; readonly options: readonly Choice[]; readonly chosen: string | null; readonly enabled: boolean }
export type ChoiceLook = 'menu' | 'radio' | 'segments' | 'search'
export interface ChoicesProps { readonly label: string; readonly options: readonly Choice[]; readonly chosen: readonly string[] }
export type ChoicesEvent = readonly ['set', string, boolean]
export interface DateProps { readonly label: string; readonly value: string | null }
export type DateEvent = readonly ['set', string]
export interface DialogProps { readonly title: string; readonly look: DialogLook }
export type DialogLook = 'window' | 'side'
export type Closing = 'closed'
export interface EditorProps { readonly label: string; readonly language: string; readonly value: string }
export type EditorEvent = readonly ['typed', string]
export interface FieldProps { readonly label: string; readonly kind: FieldKind; readonly value: string; readonly hint: string | null; readonly error: string | null; readonly enabled: boolean }
export type FieldKind = 'line' | 'area' | 'search' | 'secret'
export type FieldEvent = readonly ['typed', string] | readonly ['entered']
export interface SectionProps { readonly title: string; readonly isOpen: boolean }
export type SectionEvent = 'toggled'
export interface FrameProps { readonly title: string; readonly detail: string | null }
export interface ItemsProps { readonly label: string; readonly items: readonly Item[] }
export interface Item { readonly key: string; readonly title: string; readonly detail: string | null }
export type ItemsEvent = readonly ['opened', string]
export interface LinkProps { readonly label: string; readonly host: string; readonly path: string }
export interface MenuProps { readonly label: string; readonly items: readonly Choice[] }
export interface MeterProps { readonly label: string; readonly value: Num; readonly max: Num }
export interface NoteProps { readonly tone: Tone; readonly title: string; readonly text: string }
export interface NumberProps { readonly label: string; readonly look: NumberLook; readonly value: Num; readonly min: Num; readonly max: Num; readonly step: Num }
export type NumberLook = 'field' | 'slider'
export type NumberEvent = readonly ['set', Num]
export interface OrderProps { readonly label: string; readonly items: readonly Choice[] }
export type OrderEvent = readonly ['moved', string, string | null]
export interface PersonProps { readonly name: string; readonly detail: string | null }
export interface TableProps { readonly label: string; readonly columns: readonly Column[]; readonly rows: readonly Row[]; readonly sorted: Sorting | null }
export interface Column { readonly key: string; readonly label: string; readonly isNumber: boolean }
export interface Row { readonly key: string; readonly cells: readonly string[] }
export interface Sorting { readonly column: string; readonly down: boolean }
export type TableEvent = readonly ['opened', string] | readonly ['sorted', string]
export interface TabsProps { readonly label: string; readonly tabs: readonly Choice[]; readonly current: string }
export interface TextProps { readonly tone: Tone; readonly text: string }
export interface ToggleProps { readonly label: string; readonly look: ToggleLook; readonly isOn: boolean; readonly enabled: boolean }
export type ToggleLook = 'checkbox' | 'switch'
export type ToggleEvent = readonly ['set', boolean]
export interface TreeProps { readonly label: string; readonly nodes: readonly TreeNode[]; readonly opened: readonly string[]; readonly current: string | null }
export interface TreeNode { readonly key: string; readonly parent: string | null; readonly label: string }
export type TreeEvent = readonly ['chose', string] | readonly ['set', string, boolean]
export interface WidgetProps { readonly title: string; readonly code: string; readonly data: string; readonly height: Num }
export type WidgetEvent = readonly ['said', string]
/** What each component is given, and what it can say. */
export interface Catalogue {
  readonly badge: { readonly props: BadgeProps; readonly event: Never }
  readonly board: { readonly props: BoardProps; readonly event: BoardEvent }
  readonly box: { readonly props: BoxProps; readonly event: Never }
  readonly button: { readonly props: ButtonProps; readonly event: Pressed }
  readonly chart: { readonly props: ChartProps; readonly event: Chose }
  readonly choice: { readonly props: ChoiceProps; readonly event: Chose }
  readonly choices: { readonly props: ChoicesProps; readonly event: ChoicesEvent }
  readonly date: { readonly props: DateProps; readonly event: DateEvent }
  readonly dialog: { readonly props: DialogProps; readonly event: Closing }
  readonly editor: { readonly props: EditorProps; readonly event: EditorEvent }
  readonly field: { readonly props: FieldProps; readonly event: FieldEvent }
  readonly fold: { readonly props: SectionProps; readonly event: SectionEvent }
  readonly frame: { readonly props: FrameProps; readonly event: Never }
  readonly items: { readonly props: ItemsProps; readonly event: ItemsEvent }
  readonly link: { readonly props: LinkProps; readonly event: Never }
  readonly menu: { readonly props: MenuProps; readonly event: Chose }
  readonly meter: { readonly props: MeterProps; readonly event: Never }
  readonly note: { readonly props: NoteProps; readonly event: Never }
  readonly number: { readonly props: NumberProps; readonly event: NumberEvent }
  readonly order: { readonly props: OrderProps; readonly event: OrderEvent }
  readonly person: { readonly props: PersonProps; readonly event: Never }
  readonly table: { readonly props: TableProps; readonly event: TableEvent }
  readonly tabs: { readonly props: TabsProps; readonly event: Chose }
  readonly text: { readonly props: TextProps; readonly event: Never }
  readonly toggle: { readonly props: ToggleProps; readonly event: ToggleEvent }
  readonly tree: { readonly props: TreeProps; readonly event: TreeEvent }
  readonly widget: { readonly props: WidgetProps; readonly event: WidgetEvent }
}
