// Makes the elements of a `Doc` of Page.lean, with the listeners it names, and hands back what each of them carries. It knows nothing of pages, payments or buttons:
// what is on an element and what comes of a press is Lean's, and proved there. Trusted here is that the browser gets just these elements, that a listener is called
// only when somebody does that on its element (`Doc.Done`), and that a picture stays in its box.
const TAGS = ['div', 'p', 'span', 'button', 'label', 'input'];

export const STYLE = `
.page { font: 16px/1.5 system-ui, sans-serif; color: #1c2024; max-width: 34rem; margin: 2rem auto; padding: 0 1rem; }
.page, .page .stack, .page .card { display: flex; flex-direction: column; gap: .75rem; }
.page .row, .page .line { display: flex; align-items: center; gap: .75rem; justify-content: space-between; }
.page .card { border: 1px solid #d9dde1; border-radius: 12px; padding: 1.1rem; background: #fff; }
.page .table > * { border-top: 1px solid #edeff1; padding: .45rem 0; }
.page p { margin: 0; white-space: pre-wrap; overflow-wrap: anywhere; }
.page .quiet { color: #5b6570; font-size: .9em; } .page .strong { font-weight: 650; } .page .title { font-size: 1.6em; font-weight: 650; }
.page .good { color: #126b3a; } .page .bad { color: #a11; }
.page .fact::after { content: " ✓"; color: #1f7a4d; font-weight: 400; font-size: .75em; vertical-align: .2em; }
.page button { font: inherit; padding: .5rem .9rem; border-radius: 8px; border: 1px solid #c3c9cf; background: #fff; color: inherit; cursor: pointer; }
.page button.send { background: #1f7a4d; border-color: #1f7a4d; color: #fff; font-weight: 600; }
.page button:disabled { background: #f0f1f3; border-color: #e1e4e7; color: #5b6570; cursor: default; }
.page label { display: grid; gap: .25rem; font-size: .9em; color: #5b6570; } .page input { font: inherit; font-size: 1.1em; padding: .5rem; border: 1px solid #c3c9cf; border-radius: 8px; }
.page .art { contain: strict; overflow: clip; isolation: isolate; pointer-events: none; flex: none; max-width: 100%; }
`;

/// Runs a page: `now` is where it is (`Page.Now` in Lean), `doc` and `does` are Lean's. `send` gets each request.
export function open({ page, world, start, documentOf, does, now, items, root, send, dom = document }) {
  const call = (f, ...xs) => xs.reduce((g, x) => now(now(g)(x)), f), text = x => now(x), svg = 'http://www.w3.org/2000/svg';
  let at = start;
  const happens = effect => {
    const [next, sent] = call(does, world, page, at, effect).f;
    at = next; show();
    const request = now(sent);
    if (request.c === 1) send(request.f[0]);
  };
  const parts = d => { d = now(d); return d.c === 0 ? [] : d.c === 1 ? [...parts(d.f[0]), ...parts(d.f[1])] : [d]; };
  const kindOf = d => (d.c === 2 ? '#text' : d.c === 4 ? 'art' : TAGS[now(d.f[0]).c]);
  const make = kind => {
    if (kind === '#text') return dom.createTextNode('');
    const el = dom.createElement(kind === 'art' ? 'div' : kind);
    if (kind === 'art') { el.className = 'art'; el.inert = true; el.ariaHidden = 'true'; el.inside = el.appendChild(dom.createElement('div')).attachShadow({ mode: 'closed' }); }
    if (kind === 'button') el.type = 'button';
    el.addEventListener('click', event => { if (event.isTrusted && el.listens?.c === 1) happens(el.listens.f[0]); });
    el.addEventListener('input', event => { if (event.isTrusted && el.listens?.c === 2 && event.target === el) happens(call(el.listens.f[0], el.value)); });
    return el;
  };
  const fill = (el, d) => {
    if (d.c === 2) { const s = text(d.f[0]); if (el.data !== s) el.data = s; return; }
    if (d.c === 4) {
      el.style.width = `${now(d.f[0])}px`; el.style.height = `${now(d.f[1])}px`;
      const is = JSON.stringify(plain(d.f[2])); if (el.is !== is) { el.is = is; el.inside.replaceChildren(); picture(d.f[2], el.inside, false); }
      return;
    }
    let disabled = false;
    for (const a of items(d.f[1]).map(now)) {
      if (a.c === 0) el.className = text(a.f[0]);
      if (a.c === 1 && el.value !== text(a.f[0])) el.value = text(a.f[0]);
      if (a.c === 2) disabled = true;
    }
    if ('disabled' in el) el.disabled = disabled;
    el.listens = now(d.f[2]);
    put(el, d.f[3]);
  };
  // What is there already is kept where the same kind of element stays, so that somebody can go on typing
  const put = (el, d) => {
    const wanted = parts(d);
    wanted.forEach((part, i) => {
      let child = el.childNodes[i];
      const kind = kindOf(part);
      if (child?.kind !== kind) { const made = make(kind); made.kind = kind; child ? child.replaceWith(made) : el.append(made); child = made; }
      fill(child, part);
    });
    while (el.childNodes.length > wanted.length) el.lastChild.remove();
  };
  const picture = (a, into, inSvg) => {
    a = now(a);
    if (a.c === 1) { picture(a.f[0], into, inSvg); picture(a.f[1], into, inSvg); }
    if (a.c === 2) into.append(dom.createTextNode(text(a.f[0])));
    if (a.c !== 3) return;
    const tag = text(a.f[0]), isSvg = inSvg || tag === 'svg';
    let el;
    // A name that no element can have is left out
    try { el = isSvg ? dom.createElementNS(svg, tag) : dom.createElement(tag); for (const p of items(a.f[1])) { const { f } = now(p); el.setAttribute(text(f[0]), text(f[1])); } } catch { return; }
    picture(a.f[2], el, isSvg); into.append(el);
  };
  const plain = a => { a = now(a); return a.c === 1 ? a.f.map(plain) : a.c === 2 ? text(a.f[0]) : a.c === 3 ? [text(a.f[0]), items(a.f[1]).map(p => now(p).f.map(text)), plain(a.f[2])] : 0; };
  const show = () => put(root, call(documentOf, world, page, at));
  root.classList.add('page'); show();
  // The ledger changed: the page is where it was, over another state
  return { told: state => { at = { c: 0, f: [now(at).f[0], state] }; show(); }, now: () => at };
}
