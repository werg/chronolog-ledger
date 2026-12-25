/** Components to be read, and those that others lie in. */
import { Button, Dialog, Disclosure, DisclosurePanel, Heading, Link, Meter, Modal, ModalOverlay, Tab, TabList, TabPanel, Tabs } from 'react-aria-components'
import type { Num, Tone } from '../catalogue.js'
import type { Parts } from './screen.js'

/** For what is drawn, never for what is written: digits stay as they are. */
export const near = (n: Num): number => Number(n)
/** A number as people read it, exact however long it is. */
export const digits = (n: Num): string => BigInt(n).toLocaleString()
const Tag: Readonly<Partial<Record<Tone, 'h1' | 'h2' | 'code'>>> = { title: 'h1', heading: 'h2', code: 'code' }
const SIGN: Readonly<Partial<Record<Tone, string>>> = { good: '✓', bad: '!' }

export const plain = {
  text({ props: { tone, text } }) { const Is = Tag[tone] ?? 'p'; return <Is className={`ui-text ui-${tone}`}>{text}</Is> },
  badge({ props: { tone, label } }) { return <span className={`ui-badge ui-${tone}`}>{label}</span> },
  note({ props: { tone, title, text } }) {
    return <div role={tone === 'bad' ? 'alert' : 'status'} className={`ui-note ui-${tone}`}><span aria-hidden className="ui-sign">{SIGN[tone] ?? 'i'}</span><div><strong>{title}</strong><p>{text}</p></div></div>
  },
  person({ props: { name, detail } }) {
    const initials = name.split(/\s+/u).filter(Boolean).slice(0, 2).map(w => [...w][0]!.toUpperCase()).join('')
    return <div className="ui-person"><span aria-hidden className="ui-face">{initials}</span><div><span>{name}</span>{detail !== null && <small>{detail}</small>}</div></div>
  },
  meter({ props: { label, value, max } }) {
    const share = near(max) > 0 ? Math.min(1, near(value) / near(max)) : 0
    return <Meter className="ui-meter" value={share * 100} valueLabel={`${digits(value)} of ${digits(max)}`}>
      {({ valueText }) => <><span className="ui-over"><span>{label}</span><span className="ui-quiet">{valueText}</span></span><span className="ui-track"><span style={{ width: `${share * 100}%` }} /></span></>}
    </Meter>
  },
  link({ props: { label, host, path } }) {
    // Nothing but a host's name may stand before the path, or the link would lead elsewhere than it says
    const good = /^[a-z0-9-]+(\.[a-z0-9-]+)+$/u.test(host), to = `https://${host}/${path.replace(/^\/+/u, '')}`
    return <span className="ui-link">{good ? <Link href={to} target="_blank" rel="noopener noreferrer">{label}</Link> : label} <small>{host}</small></span>
  },
  box({ props: { layout }, inside }) { return <div className={`ui-box ui-${layout}`}>{inside}</div> },
  frame({ props: { title, detail }, inside }) {
    return <main className="ui-frame"><header><h1>{title}</h1>{detail !== null && <p>{detail}</p>}</header>{inside}</main>
  },
  dialog({ props: { title, look }, say, inside }) {
    return <ModalOverlay isOpen isDismissable onOpenChange={open => { if (!open) say('closed') }} className={`ui ui-over-all ui-${look}`}>
      <Modal className="ui-modal"><Dialog className="ui-dialog"><header><Heading slot="title">{title}</Heading><Button className="ui-button ui-look-quiet" aria-label={`Close ${title}`} onPress={() => say('closed')}><Cross /></Button></header>{inside}</Dialog></Modal>
    </ModalOverlay>
  },
  fold({ props: { title, isOpen }, say, inside }) {
    return <Disclosure className="ui-fold" isExpanded={isOpen} onExpandedChange={() => say('toggled')}>
      <Heading><Button slot="trigger"><Chevron />{title}</Button></Heading><DisclosurePanel>{inside}</DisclosurePanel>
    </Disclosure>
  },
  tabs({ props: { label, tabs, current }, say, inside }) {
    return <Tabs className="ui-tabs" selectedKey={current} onSelectionChange={key => { if (key !== current) say(['chose', String(key)]) }}>
      <TabList aria-label={label}>{tabs.map(t => <Tab key={t.key} id={t.key}>{t.label}</Tab>)}</TabList>
      <TabPanel id={current}>{inside}</TabPanel>
    </Tabs>
  },
} satisfies Partial<Parts>

export const Cross = () => <svg aria-hidden viewBox="0 0 16 16" className="ui-icon"><path d="M4 4l8 8M12 4l-8 8" /></svg>
export const Chevron = () => <svg aria-hidden viewBox="0 0 16 16" className="ui-icon ui-chevron"><path d="M6 4l4 4-4 4" /></svg>
export const Tick = () => <svg aria-hidden viewBox="0 0 16 16" className="ui-icon"><path d="M3.5 8.5l3 3 6-7" /></svg>
export const Grip = () => <svg aria-hidden viewBox="0 0 16 16" className="ui-icon"><path d="M6 4v0M10 4v0M6 8v0M10 8v0M6 12v0M10 12v0" strokeWidth="2" /></svg>
