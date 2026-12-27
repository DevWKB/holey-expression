# Sign-off, 2026-12-27 (fifteenth session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-27).
- Last commits: "Prove validateFold and pairFold lawful" (parts 5 and 6
  of P1.11, whose changes share files), then the tick that holds this
  file.
- Last closed: P1.11 part 6 (`pairFold`), ticked at your word; nightly
  pending. P1.11 is open: only part 7 is left.
- Last checks, on part 6's state: `make t` 495.7 s, 370 examples, 0
  failures (then one test comment was reflowed, and `make bt` rebuilt);
  `make rocq`, 308 closed; `make metatheory`, no undefined reference (16
  overfull boxes, as before); plan-reference check clean. No `make wasm`:
  nothing depends on the word width.

## Open questions
- Fix `spanFold`'s Haddock example (`FillingFolds.hs`)? Its expected
  output is on the same line as the `>>>` expression.
- Offered: widen `prop_fmapKeepsHolding` and `prop_fmapKeepsKeeping` to
  folds that need not be lawful, with `holdingRandomFoldOf` and
  `keepingRandomFoldOf`. The claim (`lem:fold-map`, part 2) holds for
  every fold.
- Offered: `conj:text-folds-read` for `spanFold` and `nonEmptyFold`.
- Still offered: keeping and holding for chunk machines in general and
  for `spanFold`; modelling the eight machines for
  `lem:library-folds-keep`/`-hold`; the `endsAtDelimiter` corollary;
  exporting `genIndexPool`.

## Next
- P1.11 part 7: `listFold` lawful, the last fold in
  `conj:folds-lawful`. Read "Part 7" of
  `~/.claude/plans/serialized-juggling-sedgewick.md` first, then
  `PairFold.v` for the shape to follow.
- Plan it on its own in plan mode (`/bcplan`), then `/recheckplan`.
- Reuse from `PairFold.v`: `readingAt`, `endsEarly` and their lemmas;
  from `Folds.v`: `breakOn_character_app` and `lawful_outputs`. The proof
  goes through `outputs_byInvariant` and `lawful_byOutputsAt`.
- `lem:list-fold-keeps` is proved on paper only, and part 4 of
  `conj:fold-map-commutes` is open: both can be stated once `listFold` is
  modelled. Not yet asked for.

## Notes
- Nightly pending for parts 2a and 6: the latest run
  (`logs/nightly/2026-12-26-2138`) tested `8f1e84b`, and `test/` has
  changed since.
- Before adding a type or helper to a plan, look for an existing one, or
  a built-in one such as `Either` (`/recheckplan` found some in parts 5
  and 6).
- Rocq: `cbn` unfolds too far on folds; use the `_more` and `_outputs`
  lemmas. In `representsPair_step` it unfolded `fold_left` over a
  `foldMore`: assert the equation in the wanted form instead.
- The metatheory's first translation table fills its page: put
  combinators' rows in the second table.
- `experiments/*/logs/` is gitignored: add a cited log with `git add -f`.
- Times: `make bt` 20 s after a `Test.Helpers` change; the experiment's
  ghci script 2.5 s; `make metatheory` a few seconds.
