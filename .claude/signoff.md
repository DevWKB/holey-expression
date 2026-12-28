# Sign-off, 2026-12-28 (nineteenth session, second sign-off)

## Where we are
- Branch `claude-dev`, not pushed this session.
- Commits this session: `88145dc` "Export genIndexPool", `ea2c62e` (its
  tick), `8a8e966` (`spanFold`'s Haddock example), "Test fmap over any
  fold's fillings", then the one that holds this file.
- Last closed: `prop_fmapKeepsKeeping` and `prop_fmapKeepsHolding` draw
  folds that need not be lawful (plan, P1.11, part 6; search
  "Finding, done 2026-12-28"). Nightly
  pending, as is "Export `genIndexPool`" (plan, end of "R2").
- Last check, on this commit's code: stack 377/0 (829 s), and
  `make metatheory` with no undefined reference. Cabal and wasm not run on
  this session's changes; the nightly covers them. No rocq run: no proof
  changed.

## Open questions
- New: bias the random folds towards ending exactly at their text? One
  mutant of `fmap` needs that case, and took 50 to 703 tests to catch.
- Offered: make the other properties shrink too, about 25 over
  `forAll genReachable` and its like, with `shrinkSchema`.
- Offered: a property for the converse of `lem:list-fold-keeps`, which
  has only a unit test (recorded as a gap). It needs a search for a
  filling that is lost before a separator.
- Offered: biased generator branches for the covers that settle late
  (plan, "Findings from the nightly runs of 2026-12-27").
- Offered: `conj:text-folds-read` for `spanFold` and `nonEmptyFold`.
- Offered: keeping and holding for chunk machines in general and for
  `spanFold`; modelling the eight machines for
  `lem:library-folds-keep`/`-hold`; the `endsAtDelimiter` corollary.

## Next
- No unticked task is on the plan. Ask the user what comes next: one of
  the offers above, or work towards release 0.5.0.0 (plan, "R2").
- When a nightly newer than this file is green (`/nightly-report`), mark
  the two tasks above green.

## Notes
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
