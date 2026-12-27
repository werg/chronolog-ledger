/** The kind of what the tab asks by itself (`Ask`), with a sheet of its own: whoever pressed says yes, or it rejects. For what no signature has to stand for. */
export const CONFIRM = 'confirm'
export interface Confirm { readonly title: string; readonly says: string; readonly yes: string }
