# Sign-off, 2026-12-28 (twentieth session)

## Where we are
- Branch `claude-dev`, not pushed this session.
- Commits this session: `33d2c89` (the list converse), `71ce138` (its
  close), "Prove what the span folds read", then the one that holds this
  file.
- Last closed: `spanFold` and `nonEmptyFold` proved to read what they
  should (plan, P1.11, part 3, its last item). No nightly needed: no `.hs`
  change.
- Closed before it: the converse of `lem:list-fold-keeps` has a property
  (P1.11, part 7, its last item). Nightly pending, as are "Random folds that
  end where a fold can end" and the `fmap` finding (P1.11, part 6), and
  "Export `genIndexPool`" (plan, end of "R2").
- Last checks, on this commit's code: stack 378/0 (778 s), `make rocq`
  (325 closed, no axioms) and `make metatheory` (no undefined reference).
  Cabal and wasm not run on this session's test change; the nightly covers
  them.

## Open questions
- Offered: the rest of `conj:text-folds-read`, `charFold` and
  `keywordFold`. `foldChunks_readsBy` should cover the shared part;
  neither fold is modelled in Rocq yet.
- Offered: make the other properties shrink too, about 25 over
  `forAll genReachable` and its like, with `shrinkSchema`.
- Offered: biased generator branches for the covers that settle late
  (plan, "Findings from the nightly runs of 2026-12-27").
- Offered: keeping and holding for chunk machines in general and for
  `spanFold`; modelling the eight machines for
  `lem:library-folds-keep`/`-hold`; the `endsAtDelimiter` corollary.

## Next
- No unticked task is on the plan. Ask the user what comes next: one of
  the offers above, or work towards release 0.5.0.0 (plan, "R2").
- When a nightly newer than this file is green (`/nightly-report`), mark
  the four tasks above green.

## Notes
- When a lemma's hypotheses get counterexamples, prove in Rocq that each
  one keeps the other hypotheses: a computed trace alone let a wrong one
  into an approved plan.
- The megaparsec 10 bug report (`.claude/megaparsec-bug-report.md`) is not
  filed. The user chose on 2026-12-28 to leave it for now: don't ask again
  unless they raise it.
- The nightly runs at night: don't offer it in a session.
- The latest nightly (`logs/nightly/2026-12-27-2045`, PASS) tested the
  tree that became `56176ba`. It took 3 h 49 min.
- A single-spec run takes about 20 s with the rebuild, and a mutant in a
  scratch copy about 5 s a run.
- QuickCheck stays below 2.19 until `quickcheck-instances` allows it
  (0.4 doesn't).
- `caseHole`'s `UndefHole` branch repeats all three lookups (a recorded
  efficiency finding, not fixed).
- Mutate spec files only in a scratch copy of the tree (the contract);
  the copy builds in about 30 s.
- `experiments/*/logs/` is gitignored, so a new log needs `git add -f`.
- fourmolu doesn't wrap long lines: run the 80-column check after it.
