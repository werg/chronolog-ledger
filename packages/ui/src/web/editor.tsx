/** An editor for longer texts. CodeMirror is no library of React's: it needs an element to draw in, so this file is trusted, as the helpers are, and not held to `../boundary.ts`. */
import { json } from '@codemirror/lang-json'
import { javascript } from '@codemirror/lang-javascript'
import { markdown } from '@codemirror/lang-markdown'
import { EditorState } from '@codemirror/state'
import { basicSetup, EditorView } from 'codemirror'
import { useEffect, useId, useRef } from 'react'
import { Label } from 'react-aria-components'
import { useHeld, type Parts } from './screen.js'

const LANGUAGES: Readonly<Record<string, () => ReturnType<typeof markdown>>> = { markdown: () => markdown(), javascript: () => javascript(), typescript: () => javascript({ typescript: true }), json: () => json() }

export const editor = {
  editor({ props: { label, language, value }, say }) {
    const id = useId(), box = useRef<HTMLDivElement>(null), view = useRef<EditorView | null>(null), [text, hold] = useHeld(value), said = useRef({ hold, say })
    said.current = { hold, say }
    useEffect(() => {
      const made = view.current = new EditorView({ parent: box.current!, state: EditorState.create({ doc: value, extensions: [basicSetup, ...(LANGUAGES[language] ? [LANGUAGES[language]()] : []), EditorView.lineWrapping, EditorView.contentAttributes.of({ 'aria-labelledby': id }),
        EditorView.updateListener.of(u => { if (u.docChanged && !u.transactions.some(t => t.isUserEvent('told'))) { const typed = u.state.doc.toString().toWellFormed(); said.current.hold(typed); said.current.say(['typed', typed]) } })] }) })
      return () => { made.destroy(); view.current = null }
      // The text comes in below, without a new editor
      // eslint-disable-next-line react-hooks/exhaustive-deps
    }, [language, id])
    useEffect(() => {
      const at = view.current, is = at?.state.doc.toString()
      if (!at || is === undefined || is === text) return
      // Only what is different, so that the caret stays where it was
      let from = 0, end = 0
      while (from < is.length && from < text.length && is[from] === text[from]) from++
      while (end < is.length - from && end < text.length - from && is.at(-1 - end) === text.at(-1 - end)) end++
      at.dispatch({ changes: { from, to: is.length - end, insert: text.slice(from, text.length - end) }, userEvent: 'told' })
    }, [text])
    return <div className="ui-field ui-editor"><Label elementType="span" id={id}>{label}</Label><div ref={box} /></div>
  },
} satisfies Partial<Parts>
