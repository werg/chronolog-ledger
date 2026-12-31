# Rattle

[Rattle](https://github.com/anthropics/rattle) is Anthropic's language in the manner of Rust in which a program carries its contracts and proofs. Our fork, `chronolog-rattle`, adds a backend for WebAssembly that is itself proved. So a proof there is about **the very bytes of a module**: `Wasm.Promise.FileKeeps Passes FILE` says that whatever this file answers, to whatever question, keeps the promise `Passes`. Neither the compiler nor the backend has to be trusted for it, only the checker of proofs.

It stands beside Rust with Lean ([04-PROGRAMS.md](specs/04-PROGRAMS.md) §7), where the translator and the compiler are trusted. **Its place is code that somebody submits,** such as a strategy that trades with a fund's money: the fund says the law, anybody writes the program, and a checker decides whether it gets in.

## From a proved program to a contract

```text
strategy.wasm, proved ──┐
                        ├── link ──▶ a program that Chronolog runs below the fund ──▶ the log
what stands around it ──┘
```

A proved program asks its host for six functions and its memory. A program on a log asks Chronolog's runner for its own words ([04-PROGRAMS.md](specs/04-PROGRAMS.md)). `link` of the fork (`wasm/answers`) makes one of the other:

- **The host becomes part of the module,** and does what the model says that the proof is about. Where it can't, as with more memory than a program may have, it stops, and that is no answer.
- **What stands around the strategy is the owner's:** a few lines of Rust ([`crates/examples/strategy`](../crates/examples/strategy/src/lib.rs)) that speak the runner's messages, hand the program the bytes that the law speaks of, and pass its bytes on. It has no state.
- **The fund is a contract of its own** ([`crates/examples/fund`](../crates/examples/fund/src/lib.rs)), and the strategy a topic below it. The fund asks it, and says itself who is paid and out of what. The strategy never decides that.
- **The program can't reach what stands around it.** Its memory begins behind that, by an offset at each place in the code that names memory, which WebAssembly adds without wrapping round. That holds of any module, also of one made to deceive.
- The same two files give the same module everywhere. Whoever checks a proof links them again and compares.

A replica runs the result like any other program below a contract, with the fuel that the entry names (`examples/fund/fund-log.test.ts`, with strategies that are really proved: on a ledger that four members order, two of them let one in, and later stop it).

**The fund on this page is an [example](../examples/fund/README.md)** with a made-up law. Any other law goes the same way.

## How one gets in

1. The owner makes the law once (`law.sh`, then `proof-checker pin`): one file of some 5 MB with its library, what stands around a program, and Chronolog's `Law`, whose hash the fund names (`newFund`). **The law travels with the ledger that uses it;** the general checker, which is the same for every law, is the npm package [`@chronolog/proof-checker`](https://www.npmjs.com/package/@chronolog/proof-checker).
2. An author runs `admit.sh`, which finds the proof or says in plain words what is missing.
3. Members who are enrolled as checkers run `proof-checker check LAW CONTRACT PROOF`, `pnpm laws:inspect --verify LAW CONTRACT PROOF`, or `LawCheckerRunner` from `@chronolog/ledger/laws` (`@chronolog-ledger/runtime/laws`). That puts the law into the general checker, which takes some seconds and gives the same bytes on every computer, and compares their hash with the one that the ledger names. So it doesn't matter where the file came from. It says `passed`, `refused` or `not judged`; the last says nothing about the contract, and nobody signs anything for it.
4. They commit to the *marks* of their run (`law_commit`, via `LawCheckerRunner.checkAndCommit` or `LedgerSession.commitLawCheck`), which nobody knows who hasn't run it, and reveal once `L + 1` checkers have committed (`law_show`, via `LawCheckerRunner.reveal`). Under Chronolog C5 parts 2 & 3 (`begins.laws`, `begins.tested`, `state.law_shown`), `examples/fund` (`letTradeUnder`, `authorityLaw`) enforces proved laws directly in Chronolog's runner on every enter/deal (and runs runtime `'answer'` testers on unproved strategies while skipping them at zero fuel once proved). For running a law's checker as an ordinary WASI command whose proof Chronolog can make (without revealing the program or proof), `chronolog-rattle` provides `antt/image/command.sh` (`--features command`) and `commandOf` in `wasm/answers/law.ts`.
5. If that turns out false, as many checkers convict the program (`LawCheckerRunner.convict` / `LedgerSession.convictLaw`, or `stopStrategy` in the example fund). Under C5 child-topic laws, conviction automatically blocks subsequent deals with `program:unshown`; the fund goes on without it and the owner takes money out or puts in another strategy.

Measured on 2026-12-25 for the fund's own strategy (13 KB; 40 KB with what stands around it now): the proof is found and checked in 100 s on 8 cores; the law's checker is 106 MB, with all of the logic that a proof may cite in it; a member's check takes 5 s and 520 MB on a laptop, 18.3 billion units of fuel. Samples with a heap take 8 s and 550 MB, and the one with a `BTreeMap`, whose module is six times as large, 42 s and 730 MB. A strategy comes with a proof of 1.1 to 2.7 MB.

## What is trusted

- **The checker,** `antt-core`, with its rules of logic, and the model of WebAssembly (`wasm/model`) as a description of what engines do.
- **`link`.** It is small and tested, against the host of the model with 6,000 random programs and by hand with hostile ones. It is not proved.
- **What stands around it, and the fund,** like what stands around every base in Rust.
- Upstream calls Rattle an unaudited research preview with known holes, and says that it doesn't defend against hostile source. Here it needn't: a checker never sees source, only the finished proof, and decides by what the kernel of the logic says. A fault in that kernel would let a wrong program in. It could then break the law, and take what the shell lets it take. It could not break the ledger, nor touch anybody's account.

## What the law doesn't say

- *That a program answers.* It may refuse every deal, or stop with an error; that is no deal. What a run may cost is bounded by the units in the entry.
- *Whom it favours,* unless the law says so (`chronolog/strategy/README.md` in the fork shows the line that forbids secret numbers).

## Not there yet

- The search for proofs runs on Linux with an x86-64 processor, since Rattle's own compiler does. Checking one runs anywhere.
- A program may use only those functions of Rattle's library that the law's own program or a sample beside it uses. For the fund these are `Vec`, `Box`, slices, `BTreeMap` and the plain numbers. A sample more adds 0.2 to some 5 MB to the checker's library; all of the usual crates would be 250 MB.
- `pnpm check:all` doesn't search for proofs, since that takes Rattle's compiler. It checks those that lie in `examples/fund/proved`, with the real checker (`law-check.test.ts`); `build.sh` beside them makes them again, and `wasm/answers/check.sh` of the fork tries everything from the law's source to a member's verdict.
