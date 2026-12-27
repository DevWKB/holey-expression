# Sign-off, 2026-12-27 (twelfth session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-27).
- Last commit: the tick of P1.11 part 3 (after `c057e88`, its proofs).
- Last closed task: P1.17. P1.11 is open: parts 1, 2a, 2b and 3 are
  ticked.

## Committed this session (P1.11 part 3, reviewed)
- `rocq/theories/MachineFolds.v`: `spanFold`, `nonEmptyFold` and
  `realFloatFold` lawful, with no hypotheses; the example `span_cut`.
- `rocq/Assumptions.v`: the 3 theorems and the example.
- `docs/metatheory/metatheory.tex`: the record of `conj:folds-lawful`
  and `fact:fold-translation`.
- `experiments/validatefold-rejection/README.md`: a "Later" note.
- `.claude/plan.md`: part 3 ticked, with its notes.
- Checks: `make rocq` 13.6 s, 269 closed; `make metatheory` clean (16
  overfull boxes, as before); plan-reference check clean. No Haskell
  suite: no `.hs` change.

## In progress
- P1.11, one approved plan for parts 2b to 7:
  `~/.claude/plans/serialized-juggling-sedgewick.md`. Parts 4 to 7 are
  left.

## Open questions
- Fix `spanFold`'s Haddock example (`FillingFolds.hs`)? Its expected
  output is on the same line as the `>>>` expression.
- Offered: prove `conj:text-folds-read` for `spanFold` and
  `nonEmptyFold`, now that both are modelled.
- Still offered: keeping and holding for chunk machines in general and
  for `spanFold`; modelling the eight machines for
  `lem:library-folds-keep`/`-hold`; the `endsAtDelimiter` corollary;
  exporting `genIndexPool`.

## Next
- P1.11 part 4: `withEndValue`, `orFold`, `eitherFold`, lawful and
  keeping, in a new `OrFold.v` (added to `_RocqProject`). Read the
  approved plan's "The one proof route" and "Part 4".
- Decided: it adds `lawful_byOutputsAt` and `lawful_byInvariant` to
  `TextReadFolds.v`, and switches `foldChunks_lawful` to the first.
- It starts `experiments/combinator-fold-examples/`: part 3 needed no
  new experiment.
- Last session you had the part planned again on its own in plan mode
  (`/bcplan`), then rechecked with `/recheckplan`.

## Notes
- Part 2a's nightly is still pending: the latest run
  (`logs/nightly/2026-12-26-2138`) tested `8f1e84b`, and `src/` and
  `test/` have changed since.
- `experiments/validatefold-rejection`'s script no longer loads. Part 5
  replays its `bangFold` case, so evaluate that case on its own, and
  read an experiment's "Later" notes before planning to rerun it.
- The metatheory's fold translation table fills its page: new rows need
  a second table or a page break.
- `make metatheory` takes a few seconds; the full stack suite about
  520-600 s.
