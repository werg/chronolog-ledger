/** For the tab of a verified page (Tendriller): draws the app that the Worker has, with its style. */
import { parts, type Session } from '../web/index.js'
import { showIn } from './show.js'

export const showVerified = (element: Element, session: Session): Promise<() => void> => showIn(element, session, { parts })
