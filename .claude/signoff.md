# Sign-off, 2026-12-28 (twenty-first session)

## Where we are
- Branch `claude-dev`, not pushed this session.
- Commits this session: "Prove what the char and keyword folds read and
  hold", then the one that holds this file.
- Last closed, both in the plan's P1.11, part 3, its last two items:
  - `charFold` and `keywordFold` proved to read what they should
    (`conj:text-folds-read` is now `lem:text-folds-read`);
  - `charFold`, `spanFold` and `nonEmptyFold` proved to hold their
    fillings, and `keywordFold` to keep them, and when it holds them.
- No nightly needed for these: no `.hs` change.
- Still nightly pending, from earlier sessions: the converse of
  `lem:list-fold-keeps` (P1.11, part 7), "Random folds that end where a
  fold can end" and the `fmap` finding (P1.11, part 6), and "Export
  `genIndexPool`" (plan, end of "R2").
- Last checks, on this commit's code: `make rocq` (23 s, 336 closed, no
  axioms) and `make metatheory` (no undefined reference, 16 overfull
  boxes). The Haskell suites were not run this session: no `.hs` file
  changed since stack's 378/0 of the session before.

## Open questions
- Offered: the rest of keeping and holding in Rocq. `textFold` and
  `wholeFold` need a `ReadsBy` theorem, then `readsBy_holdsFillings`
  applies; `realFloatFold` keeps, and doesn't hold; the machines of the
  digit folds, `decimalFold` and `clockFold` aren't modelled.
- Offered: make the other properties shrink too, about 25 over
  `forAll genReachable` and its like, with `shrinkSchema`.
- Offered: biased generator branches for the covers that settle late
  (plan, "Findings from the nightly runs of 2026-12-27").
- Offered: keeping and holding for chunk machines in general; the
  `endsAtDelimiter` corollary.

## Next
- No unticked task is on the plan. Ask the user what comes next: one of
  the offers above, or work towards release 0.5.0.0 (plan, "R2").
- When a nightly newer than this file is green (`/nightly-report`), mark
  the four pending tasks above green.

## Notes
- Check a counterexample's texts against its unit test before writing it
  into a plan: this session's plan had one rejecting a character early.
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
