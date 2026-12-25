import { drawn } from './drawn.js'
import { inputs } from './inputs.js'
import { many } from './many.js'
import { plain } from './plain.js'
import { widget } from './widget.js'
import { showApp, type Parts, type Session } from './screen.js'

/** The whole catalogue. TypeScript holds each to what Lean says it is given and can say (`catalogue.ts`), and a test in a browser to the rest. */
export const parts: Parts = { ...plain, ...inputs, ...many, ...drawn, ...widget }
/** Show the app that the page's Worker has (`provedApp`) in an element. The answer takes it away again. */
export const show = (element: Element, session: Session): Promise<() => void> => showApp(element, session, parts)
export type { Session }
