/** What a component may know of an event of the browser's. An event leads to the whole page, so components hand it to these and see no more of it (`../boundary.ts`). */
import type { ChangeEvent, KeyboardEvent, MouseEvent, PointerEvent } from 'react'

/** What stands in the field now. */
export const typed = (event: ChangeEvent<HTMLInputElement | HTMLTextAreaElement>): string => event.target.value.toWellFormed()
/** Whether they pressed Enter, which then does nothing else. */
export function entered(event: KeyboardEvent): boolean {
  if (event.key !== 'Enter' || event.nativeEvent.isComposing) return false
  event.preventDefault()
  return true
}
/** Where something opens that belongs under what they pressed. */
export function under(event: MouseEvent): { readonly left: number; readonly top: number } {
  const { left, bottom } = event.currentTarget.getBoundingClientRect()
  return { left, top: bottom + 4 }
}
/** How far across it the pointer is, from 0 to 1. */
export function across(event: PointerEvent): number {
  const { left, width } = event.currentTarget.getBoundingClientRect()
  return width > 0 ? (event.clientX - left) / width : 0
}
