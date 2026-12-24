import { afterEach } from 'vitest'

/**
 * Lets the event loop turn once. These suites compute without a pause, and vitest's worker hears its host only in between: after a minute without that it
 * takes the host for dead and fails the whole run ("Timeout calling onTaskUpdate"), whatever the tests said. So nothing here may run on for more than a few seconds.
 */
export const turn = () => new Promise<void>(done => { setImmediate(done) })
// As a setup file of vitest: after every test
afterEach(turn)
