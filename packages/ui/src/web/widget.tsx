/** What others made, apart from the app (`../widget.ts`). */
import { useEffect, useRef } from 'react'
import { WIDGET_PLACE, WIDGET_SAYS } from '../widget.js'
import { near } from './plain.js'
import type { Parts } from './screen.js'

/** The last of what it says in this many milliseconds counts, so it can't keep the app busy. */
const PAUSE = 50

function Apart({ title, code, data, height, say }: { readonly title: string; readonly code: string; readonly data: string; readonly height: number; readonly say: (text: string) => void }) {
  const frame = useRef<HTMLIFrameElement>(null), to = useRef<MessagePort | null>(null), hears = useRef(say), told = useRef(data), waits = useRef<{ text: string } | null>(null)
  hears.current = say
  useEffect(() => { if (told.current !== data) { told.current = data; to.current?.postMessage(data) } }, [data])
  useEffect(() => () => { to.current?.close(); to.current = null }, [])
  const begin = () => {
    // If it loads anything else in its place, that hears nothing of the app and has nothing to say
    if (to.current) return to.current.close()
    const { port1, port2 } = new MessageChannel()
    port1.onmessage = ({ data: text }) => {
      if (typeof text !== 'string' || text.length > WIDGET_SAYS) return
      if (waits.current) { waits.current.text = text; return }
      const last = waits.current = { text }
      setTimeout(() => { waits.current = null; if (to.current === port1) hears.current(last.text) }, PAUSE)
    }
    to.current = port1
    frame.current!.contentWindow!.postMessage({ code, data: told.current }, '*', [port2])
  }
  return <iframe ref={frame} title={title} src={WIDGET_PLACE} sandbox="allow-scripts" allow="" referrerPolicy="no-referrer" onLoad={begin} style={{ height }} />
}
export const widget = {
  widget({ props: { title, code, data, height }, say }) {
    return <figure className="ui-widget"><figcaption>{title}</figcaption>
      <Apart key={code} title={title} code={code} data={data} height={Math.min(4000, Math.max(24, near(height)))} say={text => say(['said', text])} /></figure>
  },
} satisfies Partial<Parts>
