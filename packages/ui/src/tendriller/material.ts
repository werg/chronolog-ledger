/** For the tab of a verified page (Tendriller): as `tab.ts`, in Material UI. A page loads one of the two. */
import type { Session } from '../web/index.js'
import { material } from '../web/material.js'
import { showIn } from './show.js'

export const showVerified = (element: Element, session: Session): Promise<() => void> => showIn(element, session, material)
