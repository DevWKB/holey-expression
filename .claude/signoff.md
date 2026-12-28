# Sign-off, 2026-12-28 (nineteenth session)

## Where we are
- Branch `claude-dev`, not pushed this session.
- Last commits: "Export genIndexPool", then the one that holds this file,
  which ticks its task. The one before them is `e0df914`.
- Last closed: "Export `genIndexPool`" (plan, end of "R2"), nightly
  pending. P1.11 was ticked on 2026-12-28 after a green nightly.
- Last check, on this commit's code: stack 377/0 (731 s), `make d` with no
  haddock warnings. Cabal and wasm not run since the change; the nightly
  covers them. No metatheory or rocq run: nothing they check changed.

## Open questions
- Has the megaparsec report been filed upstream? It is drafted in
  `.claude/megaparsec-bug-report.md`; no record says it was sent.
- Fix `spanFold`'s Haddock example (`FillingFolds.hs`)? Its expected
  output is on the same line as the `>>>` expression.
- Offered: widen `prop_fmapKeepsHolding` and `prop_fmapKeepsKeeping` to
  folds that need not be lawful, with `holdingRandomFoldOf` and
  `keepingRandomFoldOf`. The claim (`lem:fold-map`, part 2) holds for
  every fold.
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
  the `genIndexPool` task green.

## Notes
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
