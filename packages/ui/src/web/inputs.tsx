/** Components to act with. */
import { CalendarDate, parseDate } from '@internationalized/date'
import {
  Button, Calendar, CalendarCell, CalendarGrid, Checkbox, CheckboxGroup, ComboBox, DateInput, DatePicker, DateSegment, Dialog, FieldError, Group, Heading, Input, Label, ListBox, ListBoxItem, ListLayout,
  Menu, MenuItem, MenuTrigger, NumberField, Popover, Radio, RadioGroup, Select, SelectValue, Slider, SliderOutput, SliderThumb, SliderTrack, Switch, TextArea, TextField, ToggleButton, ToggleButtonGroup, Virtualizer,
} from 'react-aria-components'
import type { Choice } from '../catalogue.js'
import { Chevron, digits, near, Tick } from './plain.js'
import { entered } from './heard.js'
import { useHeld, type Parts } from './screen.js'

const ROW = { rowHeight: 36 }
/** Any number of them: only those in sight are there. */
const Options = ({ options }: { readonly options: readonly Choice[] }) =>
  <Virtualizer layout={ListLayout} layoutOptions={ROW}><ListBox className="ui-options" items={options.map(o => ({ id: o.key, label: o.label }))}>
    {o => <ListBoxItem id={o.id} textValue={o.label}>{({ isSelected }) => <><span>{o.label}</span>{isSelected && <Tick />}</>}</ListBoxItem>}
  </ListBox></Virtualizer>
const day = (value: string | null): CalendarDate | null => { try { return value === null ? null : parseDate(value) } catch { return null } }

export const inputs = {
  button({ props: { label, look, enabled }, say }) { return <Button className={`ui-button ui-look-${look}`} isDisabled={!enabled} onPress={() => say('pressed')}>{label}</Button> },
  menu({ props: { label, items }, say }) {
    return <MenuTrigger><Button className="ui-button ui-look-plain">{label}<Chevron /></Button>
      <Popover className="ui ui-popover"><Menu onAction={key => say(['chose', String(key)])}>{items.map(i => <MenuItem key={i.key} id={i.key}>{i.label}</MenuItem>)}</Menu></Popover>
    </MenuTrigger>
  },
  field({ props: { label, kind, value, hint, error, enabled }, say }) {
    const [text, hold] = useHeld(value)
    return <TextField className={`ui-field ui-kind-${kind}`} value={text} isDisabled={!enabled} isInvalid={error !== null} type={kind === 'secret' ? 'password' : kind === 'search' ? 'search' : 'text'}
      onChange={typed => { const t = typed.toWellFormed(); hold(t); say(['typed', t]) }}
      onKeyDown={e => { if (kind !== 'area' && entered(e)) say(['entered']) }}>
      <Label>{label}</Label>{kind === 'area' ? <TextArea placeholder={hint ?? ''} rows={5} /> : <Input placeholder={hint ?? ''} autoComplete="off" />}<FieldError>{error}</FieldError>
    </TextField>
  },
  toggle({ props: { label, look, isOn, enabled }, say }) {
    const [on, hold] = useHeld(isOn), set = (b: boolean) => { hold(b); say(['set', b]) }
    return look === 'switch' ? <Switch className="ui-switch" isSelected={on} isDisabled={!enabled} onChange={set}><span className="ui-knob" />{label}</Switch>
      : <Checkbox className="ui-check" isSelected={on} isDisabled={!enabled} onChange={set}><span className="ui-tick"><Tick /></span>{label}</Checkbox>
  },
  choice({ props: { label, look, options, chosen, enabled }, say }) {
    const [is, hold] = useHeld(chosen), choose = (key: string | null) => { if (key !== null && key !== is) { hold(key); say(['chose', key]) } }
    if (look === 'radio') return <RadioGroup className="ui-group" value={is} isDisabled={!enabled} onChange={choose}><Label>{label}</Label>
      {options.map(o => <Radio key={o.key} value={o.key} className="ui-radio"><span className="ui-dot" />{o.label}</Radio>)}</RadioGroup>
    if (look === 'segments') return <div className="ui-field"><Label elementType="span">{label}</Label><ToggleButtonGroup className="ui-segments" aria-label={label} selectionMode="single" disallowEmptySelection isDisabled={!enabled}
      selectedKeys={is === null ? [] : [is]} onSelectionChange={keys => choose([...keys].map(String)[0] ?? null)}>{options.map(o => <ToggleButton key={o.key} id={o.key}>{o.label}</ToggleButton>)}</ToggleButtonGroup></div>
    if (look === 'search') return <ComboBox className="ui-field" defaultItems={options} selectedKey={is} isDisabled={!enabled} onSelectionChange={key => choose(key === null ? null : String(key))}>
      <Label>{label}</Label><Group className="ui-with-button"><Input /><Button aria-label={`Show ${label}`}><Chevron /></Button></Group><Popover className="ui ui-popover"><Options options={options} /></Popover></ComboBox>
    return <Select className="ui-field" selectedKey={is} isDisabled={!enabled} onSelectionChange={key => choose(key === null ? null : String(key))}>
      <Label>{label}</Label><Button className="ui-select"><SelectValue>{({ defaultChildren, isPlaceholder }) => (isPlaceholder ? 'Choose' : defaultChildren)}</SelectValue><Chevron /></Button><Popover className="ui ui-popover"><Options options={options} /></Popover></Select>
  },
  choices({ props: { label, options, chosen }, say }) {
    const [are, hold] = useHeld(chosen)
    return <CheckboxGroup className="ui-group" value={[...are]} onChange={now => {
      const key = options.find(o => now.includes(o.key) !== are.includes(o.key))?.key
      if (key !== undefined) { hold(now); say(['set', key, now.includes(key)]) }
    }}><Label>{label}</Label>{options.map(o => <Checkbox key={o.key} value={o.key} className="ui-check"><span className="ui-tick"><Tick /></span>{o.label}</Checkbox>)}</CheckboxGroup>
  },
  number({ props: { label, look, value, min, max, step }, say }) {
    const [is, hold] = useHeld(near(value)), range = { value: is, minValue: near(min), maxValue: near(max), step: near(step) }
    const set = (n: number) => { if (Number.isSafeInteger(n) && n >= 0 && n !== is) { hold(n); say(['set', n]) } }
    return look === 'slider' ? <Slider className="ui-slider" {...range} onChange={n => set(n as number)}><Label>{label}</Label><SliderOutput /><SliderTrack className="ui-rail"><span className="ui-done" style={{ width: `${range.maxValue > range.minValue ? (is - range.minValue) / (range.maxValue - range.minValue) * 100 : 0}%` }} /><SliderThumb className="ui-thumb" /></SliderTrack></Slider>
      : <NumberField className="ui-field" {...range} onChange={set}><Label>{label}</Label><Group className="ui-with-button"><Button slot="decrement">−</Button><Input /><Button slot="increment">+</Button></Group></NumberField>
  },
  rating({ props: { label, value, max, enabled }, say }) {
    const [is, hold] = useHeld(near(value))
    return <RadioGroup className="ui-rating" orientation="horizontal" value={String(is)} isDisabled={!enabled} onChange={key => { hold(Number(key)); say(['set', Number(key)]) }}><Label>{label}</Label>
      <div>{Array.from({ length: near(max) }, (_, i) => <Radio key={i} value={String(i + 1)} aria-label={`${i + 1} of ${digits(max)}`} className={i < is ? 'ui-star ui-on' : 'ui-star'}>★</Radio>)}</div></RadioGroup>
  },
  date({ props: { label, value }, say }) {
    const [is, hold] = useHeld(value)
    return <DatePicker className="ui-field" value={day(is)} onChange={d => { if (d !== null && d.toString() !== is) { hold(d.toString()); say(['set', d.toString()]) } }}>
      <Label>{label}</Label><Group className="ui-with-button"><DateInput>{part => <DateSegment segment={part} />}</DateInput><Button aria-label={`Show the calendar for ${label}`}><Chevron /></Button></Group>
      <Popover className="ui ui-popover"><Dialog className="ui-calendar"><Calendar><header><Button slot="previous" aria-label="Earlier">‹</Button><Heading /><Button slot="next" aria-label="Later">›</Button></header><CalendarGrid>{d => <CalendarCell date={d} />}</CalendarGrid></Calendar></Dialog></Popover>
    </DatePicker>
  },
} satisfies Partial<Parts>
