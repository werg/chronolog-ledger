/** A widget: Material UI, as it comes from npm. Nobody proves anything about it. `Stars.lean` says what the app makes of what it says. */
import { createTheme, CssBaseline, Rating, Stack, ThemeProvider, Typography } from '@mui/material'
import { useState } from 'react'
import { createRoot } from 'react-dom/client'

interface Given { readonly data: string; onData(tell: (data: string) => void): void; say(text: string): void }
const theme = createTheme({ palette: { primary: { main: '#1f6fcc' } } })
function Stars({ data, say }: { readonly data: string; readonly say: (text: string) => void }) {
  const [over, setOver] = useState(-1), chosen = Number(data) || 0
  return <ThemeProvider theme={theme}><CssBaseline />
    <Stack direction="row" spacing={2} sx={{ p: 2, alignItems: 'center' }}>
      <Rating size="large" max={5} value={chosen} onChange={(_, value) => say(String(value ?? 0))} onChangeActive={(_, value) => setOver(value)} />
      <Typography color="text.secondary">{['Not yet', 'Poor', 'Fair', 'Good', 'Very good', 'Excellent'][over > 0 ? over : chosen]}</Typography>
    </Stack></ThemeProvider>
}
export default (element: Element, { data, onData, say }: Given) => {
  const root = createRoot(element), draw = (now: string) => root.render(<Stars data={now} say={say} />)
  onData(draw); draw(data)
}
