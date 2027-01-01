/// <reference lib="dom" />
import { attestationLines, type Summary } from './attestation.js'

/** What is proved and what is left to trust, folded up. Plain elements and texts, so that it works under the strictest policy of a host. */
export function drawAttestation(document: Document, of: Summary): HTMLElement {
  const el = (name: string, ...inside: readonly (string | Node)[]): HTMLElement => { const it = document.createElement(name); it.append(...inside); return it }
  const list = (lines: readonly string[]) => el('ul', ...lines.map(line => el('li', line))), { proved, trusted } = attestationLines(of)
  return el('details', el('summary', 'What is proved here, and what you have to trust'), el('h2', 'Proved'), list(proved), el('h2', 'Trusted'), list(trusted))
}
