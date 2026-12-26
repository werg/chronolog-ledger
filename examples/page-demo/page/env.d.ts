// Ambient module declarations for Tendriller browser runtime packages loaded inside a deployed page.
declare module '@tendriller/kit/helpers/pinned-interface' {
  export interface PinApplicationInterfaceOptions {
    readonly topic: string
    readonly commands: Readonly<Record<string, unknown>>
    readonly queries: Readonly<Record<string, unknown>>
  }
  export function pinApplicationInterface(source: string, options: PinApplicationInterfaceOptions): string
}

declare module '@tendriller/kit/helpers/boot-fetch' {
  export interface PublicConfiguration {
    readonly applicationId: string
    readonly [key: string]: unknown
  }
  export function loadPublicConfiguration(options: { readonly url: URL }): Promise<PublicConfiguration>
}

declare module '@tendriller/kit/helpers/browser-profile' {
  export function browserProfileId(applicationId: string): string
}

declare module '@tendriller/kit/helpers/page-storage' {
  export function openPageStorage(options: { readonly profileId: string }): { readonly viewId: string }
}

declare module '@tendriller/core/browser-owner' {
  import type { PageSession } from '@chronolog-ledger/page'

  export interface CommandResult {
    readonly outcome?: string
    readonly rejectionCode?: string
  }
  export interface CommandHandle {
    materialized(): Promise<CommandResult | null | undefined>
  }
  export interface BrowserPageSession extends PageSession {
    readonly status?: { readonly extensions?: { readonly history?: string } }
    query<T = unknown>(name: string, input: Readonly<Record<string, unknown>>): Promise<{ readonly value: T }>
    command(name: string, input: Readonly<Record<string, unknown>>): Promise<CommandHandle>
    can?(role: string): boolean
    onChange?(listener: () => void): void
    onStatus?(listener: () => void): void
  }
  export interface OpenBrowserOwnerOptions {
    readonly workerUrl: URL
    readonly profileId: string
    readonly applicationId: string
    readonly configuration: Readonly<Record<string, unknown>>
    readonly context: { readonly viewId: string }
    readonly timeoutMs: number
  }
  export function openBrowserOwner(options: OpenBrowserOwnerOptions): Promise<{ readonly session: BrowserPageSession }>
}

declare module '@tendriller/kit/helpers/devices-view' {
  import type { BrowserPageSession } from '@tendriller/core/browser-owner'
  import type { PublicConfiguration } from '@tendriller/kit/helpers/boot-fetch'

  export interface DevicesViewHandle {
    close?(): void
  }
  export function mountDevices(options: {
    readonly root: HTMLElement
    readonly session: BrowserPageSession
    readonly pageUrl: string
    readonly configuration: PublicConfiguration | null
  }): DevicesViewHandle
}

declare module '@tendriller/kit/ui/design' {
  import type { BrowserPageSession } from '@tendriller/core/browser-owner'

  export type ElementChild = Node | string | number | boolean | null | undefined | readonly ElementChild[]
  export interface ElementProps {
    readonly type?: string
    readonly disabled?: boolean
    readonly dataset?: Readonly<Record<string, string>>
    readonly onclick?: (event: MouseEvent) => void
    readonly [attr: string]: unknown
  }
  export function adoptDesign(doc: Document): void
  export function el(selector: `dialog${string}`, propsOrChild?: ElementProps | ElementChild, ...children: readonly ElementChild[]): HTMLDialogElement
  export function el(selector: string, propsOrChild?: ElementProps | ElementChild, ...children: readonly ElementChild[]): HTMLElement
  export function badge(label: string, tone?: string): HTMLElement
  export function shortHash(hex: string): string
  export function toast(message: string, options?: { readonly tone?: string }): void
  export function emptyState(options: {
    readonly icon: string
    readonly tone: string
    readonly title: string
    readonly body: string
    readonly action?: { readonly label: string; readonly run: () => void }
  }): HTMLElement
  export type AppShellMenuItem =
    | { readonly section: string }
    | { readonly label: string; readonly hint?: string; readonly icon?: string; readonly run: () => void }
  export interface AppShell {
    readonly main: HTMLElement
    setSubtitle(subtitle: string): void
    bindSession(session: BrowserPageSession): void
  }
  export function mountAppShell(target: HTMLElement, options: {
    readonly icon: string
    readonly title: string
    readonly subtitle: string
    readonly menu?: readonly AppShellMenuItem[]
  }): AppShell
  export interface FieldOption {
    readonly value: string
    readonly label: string
  }
  export interface FieldSpec {
    readonly name: string
    readonly label: string
    readonly type?: string
    readonly required?: boolean
    readonly placeholder?: string
    readonly maxlength?: number
    readonly hint?: string
    readonly options?: readonly FieldOption[]
  }
  export interface FieldEditorHandle {
    destroy(): void
  }
  export function mountFieldEditor<Values extends Record<string, unknown> = Record<string, unknown>>(
    target: HTMLElement,
    options: {
      readonly submitLabel: string
      readonly value?: Partial<Values>
      readonly fields: readonly FieldSpec[]
      readonly onSubmit: (values: Values) => void | Promise<void>
    },
  ): FieldEditorHandle
  export interface SheetHandle {
    open(id: string): void
    close(): void
  }
  export function mountSheet(options: {
    readonly path: string
    readonly title: string
    readonly render: (id: string, body: HTMLElement) => void | (() => void)
  }): SheetHandle
}
