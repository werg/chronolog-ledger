import style from '../web/style.css'
import { show, type Library, type Session } from '../web/index.js'

export async function showIn(element: Element, session: Session, library: Library): Promise<() => void> {
  const sheet = document.createElement('style')
  sheet.textContent = style
  document.head.append(sheet)
  const gone = await show(element, session, library)
  return () => { gone(); sheet.remove() }
}
