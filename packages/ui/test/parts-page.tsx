/// <reference lib="dom" />
/** The page of parts.ts: any component, with any props, and what it says. */
import type { Node } from '../src/app.js'
import { mount, Screen } from '../src/web/screen.js'
import { parts } from '../src/web/index.js'
import { material } from '../src/web/material.js'

let gone = () => {}
const said: { at: string; event: unknown }[] = []
const draw = (nodes: Record<string, Node>, library = 'aria') => {
  gone(); said.length = 0
  document.body.innerHTML = '<div id="app"></div>'
  let drawn = 1
  const screen = new Screen((count, { at, event }) => {
    said.push({ at, event })
    // The app's answer to this event, a moment later as from a Worker. It takes what was typed
    const [is, value] = Array.isArray(event) ? event as unknown[] : [], node = nodes[at]!, changed = is === 'typed' ? { [at]: { ...node, props: { ...node.props as object, value } } } : {}
    setTimeout(() => screen.show({ drawn: ++drawn, answered: count, top: ['0'], changed, gone: [], trouble: null, newer: false }), 5)
  })
  gone = mount(document.getElementById('app')!, screen, library === 'material' ? material : { parts })
  screen.show({ drawn, answered: 0, top: ['0'], changed: nodes, gone: [], trouble: null, newer: false })
}
Object.assign(window, { draw, said })
