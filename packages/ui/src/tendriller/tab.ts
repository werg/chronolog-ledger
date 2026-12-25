/** For the tab of a verified page (Tendriller): draws the app that the Worker has, with its style. */
import style from '../web/style.css'
import { show, type Session } from '../web/index.js'

export async function showVerified(element: Element, session: Session): Promise<() => void> {
  const sheet = document.createElement('style')
  sheet.textContent = style
  document.head.append(sheet)
  const gone = await show(element, session)
  return () => { gone(); sheet.remove() }
}
