// `runMember` (packages/runtime/src/committee.ts): one timer, and one look at a time. When it looks again is what the functions say that it runs itself.
// For TLA-ts; conformance/wake.test.ts runs it, and once more with each of their rules left out.
import { restAfter, wakeAt } from '../../packages/runtime/src/wake.js'
const END = 14
const GATHER = 1
const MOST = 4
let now = 0
let timer: number | null = null
let looking = false
let vain = 0
let restsUntil = 0
/** Since when something is owed; null: nothing. */
let owed: number | null = null
/** Whether what is owed can be done now: the disk may be full, or content lacking. */
let possible = true
/** Looks in a row that got nothing done, and when the first of them was. */
let looks = 0
let first = 0

const plan = () => { if (!looking && owed !== null) timer = wakeAt(owed, now, timer, restsUntil, GATHER) }
export const tick = () => { if (now < END && !looking && !(timer !== null && timer <= now)) now += 1 }
/** Entries come, however many: the session says so each time. */
export const change = () => { if (owed === null) owed = now; plan() }
export const breaks = () => { possible = false }
export const mends = () => { possible = true }
export const fires = () => { if (timer !== null && timer <= now) { timer = null; looking = true } }
export const looked = () => {
  if (!looking) return
  looking = false
  if (owed === null || possible) { owed = null; vain = 0; looks = 0 }
  else { if (looks === 0) first = now; looks += 1; vain = Math.min(vain + 1, 3) }
  restsUntil = restAfter(vain, now, GATHER, MOST)
  plan()
}

/** What is owed is never forgotten. */
export const lookedAfter = () => owed === null || looking || timer !== null
/** Where nothing failed, it is done as soon as it was gathered, whatever comes meanwhile. */
export const soon = () => owed === null || vain > 0 || now <= owed + GATHER
/** After a failure it takes no longer than the longest rest until the next look. */
export const again = () => timer === null || timer <= now + MOST
/** What can't be done isn't tried without end. */
export const seldom = () => looks <= 2 + (now - first) / 3
