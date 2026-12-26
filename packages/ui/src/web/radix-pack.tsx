/// <reference lib="dom" />
/**
 * Radix + Tailwind-style Library Pack (Spec 19 §6–§7).
 *
 * Implements the core UI vocabulary using semantic WAI-ARIA primitives + clean CSS design-token styling
 * (zero Material UI dependency). Any verified Lean `App` (e.g. `Stars`, `Board`, `Pay`, `Account`)
 * can render identically under either the `mui` pack or this `radix-tailwind` pack while keeping
 * the exact same Guard, `means`, and machine-checked proofs!
 */
import { Children, cloneElement, isValidElement, useId, type CSSProperties, type ReactElement, type ReactNode } from 'react'
import { Icon, Img } from './extra.js'

const sxToCss = (sx?: Record<string, unknown>): CSSProperties | undefined => {
  if (!sx) return undefined
  const out: Record<string, unknown> = {}
  const sp = (v: unknown) => (typeof v === 'number' ? `${v * 8}px` : v)
  for (const [k, v] of Object.entries(sx)) {
    if (k === 'p') out['padding'] = sp(v)
    else if (k === 'px') { out['paddingLeft'] = sp(v); out['paddingRight'] = sp(v) }
    else if (k === 'py') { out['paddingTop'] = sp(v); out['paddingBottom'] = sp(v) }
    else if (k === 'pt') out['paddingTop'] = sp(v)
    else if (k === 'pb') out['paddingBottom'] = sp(v)
    else if (k === 'm') out['margin'] = sp(v)
    else if (k === 'mx') { out['marginLeft'] = sp(v); out['marginRight'] = sp(v) }
    else if (k === 'my') { out['marginTop'] = sp(v); out['marginBottom'] = sp(v) }
    else if (k === 'gap') out['gap'] = sp(v)
    else if (k === 'bgcolor') out['backgroundColor'] = v
    else out[k] = v
  }
  return out as CSSProperties
}

export const Container = ({ maxWidth = 'md', sx, children, ...rest }: { maxWidth?: string; sx?: Record<string, unknown>; children?: ReactNode }) => {
  const max = maxWidth === 'xs' ? 444 : maxWidth === 'sm' ? 600 : maxWidth === 'md' ? 900 : 1200
  return <div {...rest} className="ui-rx-container" style={{ maxWidth: max, margin: '0 auto', padding: '0 16px', ...sxToCss(sx) }}>{children}</div>
}

export const Stack = ({ direction = 'column', spacing = 0, sx, children, ...rest }: { direction?: string; spacing?: number; sx?: Record<string, unknown>; children?: ReactNode }) => (
  <div {...rest} className="ui-rx-stack" style={{ display: 'flex', flexDirection: direction as CSSProperties['flexDirection'], gap: `${spacing * 8}px`, ...sxToCss(sx) }}>{children}</div>
)

export const Box = ({ sx, children, ...rest }: { sx?: Record<string, unknown>; children?: ReactNode }) => (
  <div {...rest} style={sxToCss(sx)}>{children}</div>
)

export const Card = ({ sx, children, ...rest }: { sx?: Record<string, unknown>; children?: ReactNode }) => (
  <section {...rest} className="ui-rx-card" style={sxToCss(sx)}>{children}</section>
)

export const CardHeader = ({ title, subheader, ...rest }: { title?: ReactNode; subheader?: ReactNode }) => (
  <header {...rest} className="ui-rx-card-header">
    {title && <h3 className="ui-rx-card-title">{title}</h3>}
    {subheader && <p className="ui-rx-card-sub">{subheader}</p>}
  </header>
)

export const CardContent = ({ sx, children, ...rest }: { sx?: Record<string, unknown>; children?: ReactNode }) => (
  <div {...rest} className="ui-rx-card-content" style={sxToCss(sx)}>{children}</div>
)

export const CardActionArea = ({ onClick, disabled, sx, children, ...rest }: { onClick?: () => void; disabled?: boolean; sx?: Record<string, unknown>; children?: ReactNode }) => (
  <button {...rest} type="button" disabled={disabled} onClick={onClick} className="ui-rx-action-area" style={sxToCss(sx)}>{children}</button>
)

export const Paper = ({ sx, children, ...rest }: { sx?: Record<string, unknown>; children?: ReactNode }) => (
  <div {...rest} className="ui-rx-paper" style={sxToCss(sx)}>{children}</div>
)

export const Typography = ({ variant = 'body1', color, sx, children, ...rest }: { variant?: string; color?: string; sx?: Record<string, unknown>; children?: ReactNode }) => {
  const cls = `ui-rx-typo ui-rx-typo-${variant} ${color === 'textSecondary' ? 'ui-rx-muted' : ''}`.trim()
  if (variant === 'h4') return <h2 {...rest} className={cls} style={sxToCss(sx)}>{children}</h2>
  if (variant === 'h5') return <h3 {...rest} className={cls} style={sxToCss(sx)}>{children}</h3>
  if (variant === 'h6') return <h4 {...rest} className={cls} style={sxToCss(sx)}>{children}</h4>
  return <p {...rest} className={cls} style={sxToCss(sx)}>{children}</p>
}

export const Button = ({ variant = 'text', color = 'primary', size = 'medium', disabled, startIcon, endIcon, onClick, sx, children, ...rest }: {
  variant?: string; color?: string; size?: string; disabled?: boolean; startIcon?: ReactNode; endIcon?: ReactNode; onClick?: () => void; sx?: Record<string, unknown>; children?: ReactNode
}) => (
  <button {...rest} type="button" disabled={disabled} onClick={onClick} className={`ui-rx-btn ui-rx-btn-${variant} ui-rx-btn-${color} ui-rx-btn-${size}`} style={sxToCss(sx)}>
    {startIcon}{children}{endIcon}
  </button>
)

export const IconButton = ({ disabled, onClick, sx, children, ...rest }: { disabled?: boolean; onClick?: () => void; sx?: Record<string, unknown>; children?: ReactNode }) => (
  <button {...rest} type="button" disabled={disabled} onClick={onClick} className="ui-rx-icon-btn" style={sxToCss(sx)}>{children}</button>
)

export const ButtonGroup = ({ children, ...rest }: { children?: ReactNode }) => (
  <div {...rest} role="group" className="ui-rx-btn-group">{children}</div>
)

export const Chip = ({ label, color = 'default', onClick, disabled, ...rest }: { label?: ReactNode; color?: string; onClick?: () => void; disabled?: boolean }) =>
  onClick
    ? <button {...rest} type="button" disabled={disabled} onClick={onClick} className={`ui-rx-chip ui-rx-chip-${color}`}>{label}</button>
    : <span {...rest} className={`ui-rx-chip ui-rx-chip-${color}`}>{label}</span>

export const TextField = ({ label, helperText, value = '', placeholder, type = 'text', multiline, minRows, disabled, error, onChange, onKeyDown, sx, ...rest }: {
  label?: ReactNode; helperText?: ReactNode; value?: string; placeholder?: string; type?: string; multiline?: boolean; minRows?: number; disabled?: boolean; error?: boolean
  onChange?: (e: unknown) => void; onKeyDown?: (e: unknown) => void; sx?: Record<string, unknown>
}) => {
  const id = useId()
  return (
    <div {...rest} className={`ui-rx-field ${error ? 'ui-rx-field-err' : ''}`} style={sxToCss(sx)}>
      {label && <label htmlFor={id} className="ui-rx-label">{label}</label>}
      {multiline
        ? <textarea id={id} className="ui-rx-input" rows={minRows ?? 3} value={value} placeholder={placeholder} disabled={disabled} onChange={onChange as never} onKeyDown={onKeyDown as never} />
        : <input id={id} className="ui-rx-input" type={type} value={value} placeholder={placeholder} disabled={disabled} onChange={onChange as never} onKeyDown={onKeyDown as never} />}
      {helperText && <span className="ui-rx-helper">{helperText}</span>}
    </div>
  )
}

export const Tabs = ({ value, onChange, children, ...rest }: { value?: string; onChange?: (e: unknown, v: string) => void; children?: ReactNode }) => (
  <div {...rest} role="tablist" className="ui-rx-tabs">
    {Children.map(children, child => {
      if (!isValidElement<{ value?: string; label?: ReactNode }>(child)) return child
      const selected = child.props.value === value
      return cloneElement(child as ReactElement<Record<string, unknown>>, { 'aria-selected': selected, onClick: (e: unknown) => onChange?.(e, child.props.value ?? '') })
    })}
  </div>
)

export const Tab = ({ label, ...rest }: { value?: string; label?: ReactNode }) => (
  <button {...rest} type="button" role="tab" className="ui-rx-tab">{label}</button>
)

export const Alert = ({ severity = 'info', onClose, children, ...rest }: { severity?: string; onClose?: () => void; children?: ReactNode }) => (
  <div {...rest} role="alert" className={`ui-rx-alert ui-rx-alert-${severity}`}>
    <div className="ui-rx-alert-body">{children}</div>
    {onClose && <button type="button" className="ui-rx-alert-close" aria-label="Close" onClick={onClose}>×</button>}
  </div>
)

export const AlertTitle = ({ children, ...rest }: { children?: ReactNode }) => (
  <strong {...rest} className="ui-rx-alert-title">{children}</strong>
)

export const Dialog = ({ open, onClose, children, ...rest }: { open?: boolean; onClose?: () => void; children?: ReactNode }) => {
  if (!open) return null
  return (
    <div {...rest} className="ui-rx-modal-backdrop" onKeyDown={e => { if (e.key === 'Escape') onClose?.() }}>
      <div role="dialog" aria-modal="true" className="ui-rx-modal">{children}</div>
    </div>
  )
}

export const DialogTitle = ({ children, ...rest }: { children?: ReactNode }) => <h2 {...rest} className="ui-rx-modal-title">{children}</h2>
export const DialogContent = ({ children, ...rest }: { children?: ReactNode }) => <div {...rest} className="ui-rx-modal-content">{children}</div>
export const DialogActions = ({ children, ...rest }: { children?: ReactNode }) => <div {...rest} className="ui-rx-modal-actions">{children}</div>

export const Checkbox = ({ checked = false, disabled, onChange, ...rest }: { checked?: boolean; disabled?: boolean; onChange?: (e: unknown, v: boolean) => void }) => (
  <input {...rest} type="checkbox" className="ui-rx-check" checked={checked} disabled={disabled} onChange={e => onChange?.(e, e.target.checked)} />
)

export const Switch = ({ checked = false, disabled, onChange, ...rest }: { checked?: boolean; disabled?: boolean; onChange?: (e: unknown, v: boolean) => void }) => (
  <input {...rest} type="checkbox" role="switch" className="ui-rx-switch" checked={checked} disabled={disabled} onChange={e => onChange?.(e, e.target.checked)} />
)

export const Link = ({ href, target, rel, children, ...rest }: { href?: string; target?: string; rel?: string; children?: ReactNode }) => (
  <a {...rest} href={href} target={target} rel={rel} className="ui-rx-link">{children}</a>
)

export const Divider = ({ ...rest }: Record<string, unknown>) => <hr {...rest} className="ui-rx-divider" />

export const RADIX_PACK_COMPONENTS: Readonly<Record<string, unknown>> = {
  Container, Stack, Box, Card, CardHeader, CardContent, CardActionArea, Paper, Typography,
  Button, IconButton, ButtonGroup, Chip, TextField, Tabs, Tab, Alert, AlertTitle,
  Dialog, DialogTitle, DialogContent, DialogActions, Checkbox, Switch, Link, Divider, Icon, Img,
}
