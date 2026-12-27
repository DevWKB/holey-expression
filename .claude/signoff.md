# Sign-off, 2026-12-27 (seventeenth session)

## Where we are
- Branch `claude-dev` (confirmed 2026-12-27), not pushed this session.
- Last work commit: `78d57a3`, "Shrink the cases that carry random
  functions". The commit after it holds only the tick and this file.
- Last closed: the Tooling task "Shrink the cases that carry random
  functions", reviewed and ticked; nightly pending.
- P1.11 stays open until a green nightly; all its parts are done.
- Last checks: `make t`'s suite, 376 examples, 0 failures, 773 s alone.
  After it, one cover minimum changed in `GeneratorsSpec` (2 to 1.6);
  only the two properties that use it were rerun, 3 seeds each, green.
  fourmolu, 80 columns and plan references clean. No wasm, rocq or
  metatheory run: nothing they check changed.

## Open questions
- Offered: make the other properties shrink too, about 25 over
  `forAll genReachable` and its like, with `shrinkSchema`.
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
- The one open Tooling task: "One set of Hackage library versions across
  stack, cabal and wasm" (plan, "Tooling"). It starts at "explain",
  changes build config, and needs its own plan. The trade-off to decide
  is in its entry: today's mismatch tests both ends of the bounds.
- When a nightly newer than this file is green (`/nightly-report`), tick
  P1.11.

## Notes
- The nightly runs at night: don't offer it in a session.
- The latest nightly (`logs/nightly/2026-12-26-2138`, PASS) tested
  `8f1e84b`; `test/` has changed since.
- The suite now takes about 11 to 12 minutes on stack (an estimate): the
  new "shrinking" properties add about 2½ to 3. Expect wasm to grow too;
  it was not measured.
- Mutate spec files only in a scratch copy of the tree (the contract);
  the copy builds in about 30 s.
- `experiments/*/logs/` is gitignored, so a new log needs `git add -f`.
- fourmolu doesn't wrap long lines: run the 80-column check after it.
