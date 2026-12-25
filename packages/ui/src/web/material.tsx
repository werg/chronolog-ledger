/**
 * The catalogue in Material UI. The library is trusted, as React Aria is for the other: what Lean says of a component holds of this one too, so a proof about an app doesn't change with the looks.
 * All that opens over the page or keeps the focus in it is Material's here, since two libraries would each take the focus back from the other. What lies flat on the page is the same as in the other.
 */
import {
  Accordion, AccordionDetails, AccordionSummary, Alert, AlertTitle, Autocomplete, Avatar, Box, Button, Checkbox, Chip, createFilterOptions, createTheme, Dialog, DialogContent, DialogTitle, Drawer, FormControl,
  FormControlLabel, FormGroup, FormLabel, IconButton, InputAdornment, LinearProgress, Menu, MenuItem, Radio, RadioGroup, Rating, Slider, Stack, Switch, Tab, Tabs, TextField, ThemeProvider, ToggleButton,
  ToggleButtonGroup, Typography,
} from '@mui/material'
import { useId, useMemo, useState, type ReactNode } from 'react'
import type { Choice, Tone } from '../catalogue.js'
import { entered, typed, under } from './heard.js'
import { parts } from './index.js'
import { Chevron, Cross, digits, near } from './plain.js'
import { useHeld, type Library, type Part, type Parts } from './screen.js'

const theme = createTheme({ colorSchemes: { light: { palette: { primary: { main: '#1f6fcc' } } }, dark: { palette: { primary: { main: '#6db0f7' } } } }, typography: { button: { textTransform: 'none' } } })
const SEVERITY: Readonly<Record<Tone, 'success' | 'error' | 'info'>> = { good: 'success', bad: 'error', plain: 'info', quiet: 'info', strong: 'info', title: 'info', heading: 'info', code: 'info' }
/** So many are drawn at once. Whoever looks for another types. */
const MOST = 200
const some = createFilterOptions<Choice>({ limit: MOST })
const Search = ({ label, options, chosen, enabled, choose }: { readonly label: string; readonly options: readonly Choice[]; readonly chosen: string | null; readonly enabled: boolean; readonly choose: (key: string) => void }) =>
  <Autocomplete size="small" options={options} value={options.find(o => o.key === chosen) ?? null} disabled={!enabled} filterOptions={some} getOptionLabel={o => o.label} getOptionKey={o => o.key} isOptionEqualToValue={(a, b) => a.key === b.key}
    onChange={(_, o) => { if (o !== null) choose(o.key) }} renderInput={params => <TextField {...params} label={label} />} />

/** What somebody types is there as they type it, and is said once it is a number that may be. Enter takes the nearest one. */
function Count({ props: { label, value, min, max, step }, say }: Part<'number'>) {
  const [is, hold] = useHeld(near(value)), [draft, type] = useState<string | null>(null), low = near(min), high = near(max)
  const set = (n: number) => { if (Number.isSafeInteger(n) && n >= low && n <= high && n !== is) { hold(n); say(['set', n]) } }
  const settle = () => { if (draft !== null && /^\d+$/u.test(draft)) set(Math.min(high, Math.max(low, Number(draft)))); type(null) }
  const by = (n: number) => { type(null); set(Math.min(high, Math.max(low, is + n))) }
  return <TextField size="small" label={label} value={draft ?? String(is)} onChange={e => { const t = typed(e); type(t); if (/^\d+$/u.test(t)) set(Number(t)) }} onKeyDown={e => { if (entered(e)) settle() }} onBlur={() => type(null)}
    slotProps={{ htmlInput: { inputMode: 'numeric' }, input: { endAdornment: <InputAdornment position="end">
      <IconButton size="small" aria-label="Decrease" disabled={is <= low} onClick={() => by(-near(step))}>−</IconButton><IconButton size="small" aria-label="Increase" disabled={is >= high} onClick={() => by(near(step))}>+</IconButton></InputAdornment> } }} />
}
function Actions({ props: { label, items }, say }: Part<'menu'>) {
  const id = useId(), [at, open] = useState<{ readonly left: number; readonly top: number } | null>(null)
  return <><Button id={id} variant="outlined" color="inherit" aria-haspopup="menu" aria-expanded={at !== null} endIcon={<Chevron />} onClick={e => open(under(e))}>{label}</Button>
    <Menu open={at !== null} onClose={() => open(null)} anchorReference="anchorPosition" {...(at ? { anchorPosition: at } : {})} slotProps={{ list: { 'aria-labelledby': id } }}>
      {items.map(i => <MenuItem key={i.key} onClick={() => { open(null); say(['chose', i.key]) }}>{i.label}</MenuItem>)}</Menu></>
}

const own = {
  text({ props: { tone, text } }) {
    return tone === 'title' ? <Typography variant="h5" role="heading" aria-level={1}>{text}</Typography> : tone === 'heading' ? <Typography variant="h6" role="heading" aria-level={2}>{text}</Typography>
      : tone === 'code' ? <code className="ui-text ui-code">{text}</code> : <Typography color={tone === 'quiet' ? 'textSecondary' : tone === 'good' ? 'success' : tone === 'bad' ? 'error' : 'textPrimary'} sx={{ fontWeight: tone === 'strong' ? 600 : 400 }}>{text}</Typography>
  },
  badge({ props: { tone, label } }) { return <Chip size="small" label={label} color={tone === 'good' ? 'success' : tone === 'bad' ? 'error' : 'default'} /> },
  note({ props: { tone, title, text } }) { return <Alert severity={SEVERITY[tone]} role={tone === 'bad' ? 'alert' : 'status'}><AlertTitle>{title}</AlertTitle>{text}</Alert> },
  person({ props: { name, detail } }) {
    return <Stack direction="row" spacing={1.5} sx={{ alignItems: 'center' }}><Avatar aria-hidden>{[...name.trim()][0]?.toUpperCase() ?? ''}</Avatar><div><Typography>{name}</Typography>{detail !== null && <Typography variant="body2" color="textSecondary">{detail}</Typography>}</div></Stack>
  },
  meter({ props: { label, value, max } }) {
    const id = useId(), share = near(max) > 0 ? Math.min(100, near(value) / near(max) * 100) : 0
    return <Box><Stack direction="row" sx={{ justifyContent: 'space-between' }}><Typography id={id} variant="body2">{label}</Typography><Typography variant="body2" color="textSecondary">{`${digits(value)} of ${digits(max)}`}</Typography></Stack>
      <LinearProgress variant="determinate" value={share} aria-labelledby={id} /></Box>
  },
  dialog({ props: { title, look }, say, inside }) {
    const id = useId(), all = <><DialogTitle id={id} sx={{ pr: 7 }}>{title}</DialogTitle><IconButton aria-label={`Close ${title}`} onClick={() => say('closed')} sx={{ position: 'absolute', right: 10, top: 12 }}><Cross /></IconButton><DialogContent className="ui">{inside}</DialogContent></>
    return look === 'side' ? <Drawer open anchor="right" onClose={() => say('closed')} slotProps={{ paper: { role: 'dialog', 'aria-labelledby': id, sx: { width: 'min(440px, 100vw)' } } }}>{all}</Drawer>
      : <Dialog open fullWidth maxWidth="sm" aria-labelledby={id} onClose={() => say('closed')}>{all}</Dialog>
  },
  fold({ props: { title, isOpen }, say, inside }) {
    return <Accordion expanded={isOpen} onChange={() => say('toggled')} disableGutters><AccordionSummary expandIcon={<Chevron />}>{title}</AccordionSummary><AccordionDetails>{inside}</AccordionDetails></Accordion>
  },
  tabs({ props: { label, tabs, current }, say, inside }) {
    // A press gives it the focus and chooses it, and Material says both
    const id = useId(), [is, hold] = useHeld(current), last = useMemo(() => new Set<string>(), [current])
    return <div className="ui-tabs"><Tabs value={is} aria-label={label} variant="scrollable" selectionFollowsFocus onChange={(_, key: string) => { if (key !== is && !last.has(key)) { last.add(key); hold(key); say(['chose', key]) } }}>{tabs.map(t => <Tab key={t.key} value={t.key} label={t.label} id={`${id}${t.key}`} aria-controls={id} />)}</Tabs>
      <div role="tabpanel" id={id} aria-labelledby={`${id}${current}`}>{inside}</div></div>
  },
  button({ props: { label, look, enabled }, say }) {
    return <Button variant={look === 'main' || look === 'danger' ? 'contained' : look === 'plain' ? 'outlined' : 'text'} color={look === 'danger' ? 'error' : look === 'main' ? 'primary' : 'inherit'} disabled={!enabled} onClick={() => say('pressed')}>{label}</Button>
  },
  menu(part) { return <Actions {...part} /> },
  field({ props: { label, kind, value, hint, error, enabled }, say }) {
    const [text, hold] = useHeld(value)
    return <TextField size="small" fullWidth label={label} value={text} placeholder={hint ?? ''} disabled={!enabled} error={error !== null} helperText={error} type={kind === 'secret' ? 'password' : kind === 'search' ? 'search' : 'text'} autoComplete="off"
      {...(kind === 'area' ? { multiline: true, minRows: 5 } : {})} onChange={e => { const t = typed(e); hold(t); say(['typed', t]) }} onKeyDown={e => { if (kind !== 'area' && entered(e)) say(['entered']) }} />
  },
  toggle({ props: { label, look, isOn, enabled }, say }) {
    const [on, hold] = useHeld(isOn), set = (b: boolean) => { hold(b); say(['set', b]) }
    return <FormControlLabel label={label} disabled={!enabled} control={look === 'switch' ? <Switch checked={on} onChange={(_, b) => set(b)} /> : <Checkbox checked={on} onChange={(_, b) => set(b)} />} />
  },
  choice({ props: { label, look, options, chosen, enabled }, say }) {
    const id = useId(), [is, hold] = useHeld(chosen), choose = (key: string) => { if (key !== is) { hold(key); say(['chose', key]) } }
    if (look === 'radio') return <FormControl disabled={!enabled}><FormLabel id={id}>{label}</FormLabel><RadioGroup aria-labelledby={id} value={is} onChange={(_, key) => choose(key)}>{options.map(o => <FormControlLabel key={o.key} value={o.key} label={o.label} control={<Radio size="small" />} />)}</RadioGroup></FormControl>
    if (look === 'segments') return <FormControl disabled={!enabled}><FormLabel id={id}>{label}</FormLabel><ToggleButtonGroup size="small" exclusive aria-labelledby={id} value={is} disabled={!enabled} onChange={(_, key: string | null) => { if (key !== null) choose(key) }}>
      {options.map(o => <ToggleButton key={o.key} value={o.key}>{o.label}</ToggleButton>)}</ToggleButtonGroup></FormControl>
    if (look === 'search' || options.length > MOST) return <Search label={label} options={options} chosen={is} enabled={enabled} choose={choose} />
    return <TextField select size="small" fullWidth label={label} value={is ?? ''} disabled={!enabled} onChange={e => choose(typed(e))}>{options.map(o => <MenuItem key={o.key} value={o.key}>{o.label}</MenuItem>)}</TextField>
  },
  choices({ props: { label, options, chosen }, say }) {
    const id = useId(), [are, hold] = useHeld(chosen)
    return <FormControl><FormLabel id={id}>{label}</FormLabel><FormGroup role="group" aria-labelledby={id}>{options.map(o => <FormControlLabel key={o.key} label={o.label}
      control={<Checkbox size="small" checked={are.includes(o.key)} onChange={(_, b) => { hold(b ? [...are, o.key] : are.filter(k => k !== o.key)); say(['set', o.key, b]) }} />} />)}</FormGroup></FormControl>
  },
  number(part) {
    const { props: { label, look, value, min, max, step }, say } = part, id = useId(), [is, hold] = useHeld(near(value))
    return look === 'field' ? <Count {...part} /> : <Box><Typography id={id} variant="body2">{label}</Typography>
      <Slider aria-labelledby={id} value={is} min={near(min)} max={near(max)} step={near(step)} valueLabelDisplay="auto" onChange={(_, n) => { if (n !== is) { hold(n); say(['set', n]) } }} /></Box>
  },
  rating({ props: { label, value, max, enabled }, say }) {
    const id = useId(), [is, hold] = useHeld(near(value))
    return <Box><Typography id={id} variant="body2">{label}</Typography><Rating aria-labelledby={id} size="large" max={near(max)} value={is} disabled={!enabled} getLabelText={n => `${n} of ${digits(max)}`} onChange={(_, n) => { if (n !== null) { hold(n); say(['set', n]) } }} /></Box>
  },
  date({ props: { label, value }, say }) {
    const [is, hold] = useHeld(value)
    return <TextField size="small" label={label} type="date" value={is ?? ''} onChange={e => { const day = typed(e); if (day !== '' && day !== is) { hold(day); say(['set', day]) } }} slotProps={{ inputLabel: { shrink: true } }} />
  },
} satisfies Partial<Parts>

const Around = ({ children }: { readonly children: ReactNode }) => <ThemeProvider theme={theme}>{children}</ThemeProvider>
export const material: Library = { parts: { ...parts, ...own }, Around }
