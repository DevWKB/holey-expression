# Sign-off, 2026-12-26 (fifth session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-26).
- Last commit before sign-off: `18a5d10`. This session's work, its
  ticks and this handoff are committed at sign-off, at your request.
- Closed this session (reviewed): P1.17f T7 (plain cut branch dropped,
  new cover) and P1.24 (`delimiterSplit_cut` in Rocq). T7 is nightly
  pending; P1.24 changed no Haskell.
- Nightly `logs/nightly/2026-12-26-1535` (tree `18a5d10`): green, 367
  examples, 9 runs; P1.17e4, T6, T9, T10, P1.28–P1.30 and the
  nightly-testing task are now "nightly green" in the plan.

## Uncommitted
- Nothing, once the sign-off commit is made.

## Open questions
- P1.17e and P1.17f: every subtask is ticked, but neither parent is.
  Close them (P1.17f after the next nightly, for T7)?
- Offered and not taken: a corollary discharging the round trip's
  `endsAtDelimiter` for cut fillings (P1.24's notes); exporting
  `genIndexPool`; a targeted `foldChunks` mutation search.

## Next
- A `make nightly` for this tree, then `/nightly-report`. Measured
  tonight: 2 h 54 min (stack 499–769 s a run, cabal 479–523 s, wasm
  1850–2888 s); CLAUDE.md's "about 2½ hours" is now low.
- Then not yet picked, each from "explain", in plan mode: P1.25 (folds
  by the text read, in Rocq), P1.26 (match views), or the
  `thm:fed-suffixes` finding under P1.17e4 (widen to folds that agree
  until they end; not a task yet).

## Notes
- Last full check, on the final code (only `.claude/plan.md` changed
  since): `make t` 367/0 in 542.9 s; `make rocq` 15.2 s, 232 closed;
  `make metatheory` exit 0, 16 overfull boxes; fourmolu, 80 columns,
  names, plan references clean. Not run: cabal and wasm (nightly).
- Nightly findings: stack and wasm times vary up to 55% between runs of
  one tree, unexplained. Covers settling late in most runs: "listFold
  keeps its fillings" (6400–25600; settled at 1600 in `make t` after
  T7), "a fold that holds its fillings holds them, and is lawful", "the
  tests' delimited fold", `genReachable`, "a cut filling ends where its
  delimiter starts". Not tasks yet.
- Finding, not fixed: `endsAt d f` and `prefixes d` (`HExpSpec.hs`) use
  1-character names.
- Correction this session: my first T7 plan computed handed-back
  lengths and gave a wrong caller count; you sent it back to recheck
  for duplication. Check for next time: reuse the existing bindings and
  names for the same notion (`readsPastSeparator`), and count callers
  before citing them.
- Probes that edit a spec file are outside `/mutation-check`'s
  "never mutate" paths; T7's two were in the approved plan, restored
  and checked with `cmp`.
- No background tasks are running.
