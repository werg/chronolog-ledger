/**
 * The document that a widget runs in (`Ui.widget`): any program, with any library, apart from the app. It has no origin of its own, so it reaches neither the page nor what the
 * device keeps for it, and its policy leaves it no network. All that joins it to the app is one port: the app's text goes in, and what it says comes out.
 *
 * It has to come from a server, with this policy as a header: a document that the page makes itself (`srcdoc`, `blob:`) has the page's policy, by which only the platform's code runs.
 */
export const WIDGET_PLACE = '/_tendril/widget.html'
const SCRIPT = `
// Calls go past every policy, so there are none. A frame that the widget makes would have them again, but no script runs in one: this is the only one written into a document that may
for (const name of Object.getOwnPropertyNames(window)) if (/^(webkit|moz)?RTC/.test(name)) delete window[name];
addEventListener('message', async function first({ source, data, ports: [port] }) {
  if (source !== parent || !port) return;
  removeEventListener('message', first);
  const it = document.getElementById('it');
  let hear = () => {};
  port.onmessage = event => hear(event.data);
  try {
    const { default: start } = await import(URL.createObjectURL(new Blob([data.code], { type: 'text/javascript' })));
    await start(it, { data: data.data, onData: tell => { hear = tell; }, say: text => port.postMessage(String(text)) });
  } catch (error) { it.textContent = 'This part could not be shown. ' + (error && error.message || error); }
});
`
/** Of SCRIPT. A browser runs it only if this is right, and packages/ui/test/widget.ts sees whether it does. */
const DIGEST = 'sha256-XctGkvOWNfT+mwdCWGTbnym4hFIO3nmgu7pAqeof8pI='
export const WIDGET_POLICY = ["sandbox allow-scripts", "default-src 'none'", `script-src '${DIGEST}' 'unsafe-eval' blob:`, "worker-src blob:", "style-src 'unsafe-inline' blob: data:",
  "img-src data: blob:", "font-src data: blob:", "media-src data: blob:", "connect-src data: blob:", "form-action 'none'", "base-uri 'none'", "frame-ancestors 'self'"].join('; ')
export const WIDGET_DOCUMENT = `<!doctype html><html lang="en"><head><meta charset="utf-8"><title>Widget</title><style>html, body { margin: 0; } body { font: 15px/1.5 system-ui, sans-serif; }</style></head><body><div id="it"></div><script>${SCRIPT}</script></body></html>`
/** The most that it may say at once, in characters. */
export const WIDGET_SAYS = 65_536
