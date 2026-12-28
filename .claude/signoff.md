# Sign-off, 2026-12-28 (twenty-second session)

## Where we are
- Branch `claude-dev`, not pushed this session.
- Commits this session: "Prove which number and text folds keep and hold",
  then the one that holds this file.
- Last closed, both in the plan's P1.11, part 3, its last two items:
  - keeping and holding proved in Rocq for the rest of the library's folds
    (`lem:library-folds-keep` and `lem:library-folds-hold` are proved);
  - `enumFold` at `Ordering` and `Bool`, and `advanceOrReject`, the step
    that `decimalFold`, `clockFold` and `realFloatFold` now share.
- Nightly pending, five tasks: `advanceOrReject` (this session), and from
  earlier ones the converse of `lem:list-fold-keeps` (P1.11, part 7),
  "Random folds that end where a fold can end" and the `fmap` finding
  (P1.11, part 6), and "Export `genIndexPool`" (plan, end of "R2").
- Last checks: stack 378/0 (807 s), then one comment line added to
  `FillingFolds.hs` and built with `make bt`; `make rocq` (19 s, 356
  closed, no axioms); `make metatheory` (no undefined reference, 16
  overfull boxes); haddock clean. Cabal and wasm not run.

## Open questions
- Offered: make the other properties shrink too, about 25 over
  `forAll genReachable` and its like, with `shrinkSchema`.
- Offered: biased generator branches for the covers that settle late
  (plan, "Findings from the nightly runs of 2026-12-27").
- Offered: properties for keeping and holding of chunk machines in general
  (proved in Rocq now, with no property of their own); the
  `endsAtDelimiter` corollary.

## Next
- No unticked task is on the plan. Ask the user what comes next: one of
  the offers above, or work towards release 0.5.0.0 (plan, "R2").
- When a nightly newer than this file is green (`/nightly-report`), mark
  the five pending tasks above green.

## Notes
- The speed of `advanceOrReject` was measured with stack's GHC 9.10.3 only.
- In a timing program, compile with `-fno-full-laziness`: GHC shared one
  result between the runs, and every run after the first showed 0 s.
- The megaparsec 10 bug report (`.claude/megaparsec-bug-report.md`) is not
  filed. The user chose on 2026-12-28 to leave it for now: don't ask again
  unless they raise it.
- The nightly runs at night: don't offer it in a session.
- The latest nightly (`logs/nightly/2026-12-27-2045`, PASS) tested the
  tree that became `56176ba`. It took 3 h 49 min.
- QuickCheck stays below 2.19 until `quickcheck-instances` allows it
  (0.4 doesn't).
- `caseHole`'s `UndefHole` branch repeats all three lookups (a recorded
  efficiency finding, not fixed).
- Mutate spec files only in a scratch copy of the tree (the contract);
  the copy builds in about 30 s.
- `experiments/*/logs/` is gitignored, so a new log needs `git add -f`.
- fourmolu doesn't wrap long lines: run the 80-column check after it.
