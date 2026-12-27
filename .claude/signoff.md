# Sign-off, 2026-12-27 (sixteenth session)

## Where we are
- Branch `claude-dev` (confirmed 2026-12-27).
- Last commit: `4424ca8`, the tick of parts 5 and 6 of P1.11. This
  session's work is uncommitted.
- Last closed: P1.11 part 7 (`listFold`), ticked at your word; nightly
  pending. All of P1.11's parts are done; P1.11 itself stays open until a
  green nightly.
- Last checks, on part 7's state: `make t` 566.8 s (beside other builds),
  371 examples, 0 failures; then `make bt` after two reworded comments;
  `make rocq`, 322 closed; `make metatheory`, no undefined reference (16
  overfull boxes, as before); fourmolu and plan references clean. No
  `make wasm`: nothing depends on the word width.

## Uncommitted
- `rocq/theories/ListFold.v` (new, untracked: needs `git add`),
  `Folds.v`, `_RocqProject`, `Assumptions.v`: the `listFold` proofs.
- `docs/metatheory/metatheory.tex`: the claims, two of them now lemmas.
- `test/Data/HoleyExp/FillingFoldsSpec.hs`: one unit test, and labels.
- `experiments/combinator-fold-examples/`: three examples and the log.
- `.claude/plan.md`, `.claude/signoff.md`: the tick and this file.

## Open questions
- Offered: a property for the converse of `lem:list-fold-keeps`, which
  has only a unit test (recorded as a gap). It needs a search for a
  filling that is lost before a separator.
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
- Run `make nightly` on this tree (about 2½ hours), then
  `/nightly-report`. If it is green, tick P1.11.
- Then the next task is yours to pick. Two are open in the plan's
  "Tooling" section, both starting at "explain": "One set of Hackage
  library versions across stack, cabal and wasm" (changes build config,
  needs its own plan), and "Shrink the cases that carry random
  functions".

## Notes
- Nightly pending for P1.11 parts 2a, 6 and 7: the latest run
  (`logs/nightly/2026-12-26-2138`, PASS) tested `8f1e84b`, and `test/`
  has changed since.
- Rocq: `cbn` unfolds too far on folds. Speak of the fold reached through
  a predicate (`HasRead` in `ListFold.v`), not as `fold_left foldMore`,
  or `rewrite` finds no subterm.
- In `_ :: _ as name`, `as` binds only the tail: write
  `(_ :: _) as name`.
- `experiments/*/logs/` is gitignored, so a new log needs `git add -f`;
  `combinator-fold-examples/logs/run.txt` is tracked already.
- Times: `make rocq` 19 s from `Folds.v`; `make bt` 12 s; the
  experiment's ghci script 2.5 s; `make metatheory` a few seconds.
