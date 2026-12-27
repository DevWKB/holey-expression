# Sign-off, 2026-12-27 (eighteenth session)

## Where we are
- Branch `claude-dev` (confirmed 2026-12-27), not pushed this session.
- Last work commit: the one that holds this file, "Pin one set of library
  versions for cabal and wasm". The one before it is `51adb21`.
- Last closed: the Tooling task "One set of Hackage library versions
  across stack, cabal and wasm", reviewed and ticked; nightly pending.
- P1.11 stays open until a green nightly; all its parts are done.
- Last checks, on this commit's build files, one run each, side by side:
  stack 376/0 (718 s), cabal 376/0 (741 s), wasm 376/0 (2964 s). No
  metatheory or rocq run: nothing they check changed.

## Open questions
- New: allow QuickCheck 2.19 (it is on Hackage; the bounds say `< 2.19`)?
- New: `CLAUDE.md` says the nightly takes about 2½ hours. From this
  session's times it should now take over 3. Update it after the next
  nightly gives a measured time?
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
- When a nightly newer than this file is green (`/nightly-report`), tick
  P1.11 (plan, "P1"). It is the only unticked task.
- No other task is on the plan. Ask the user what comes next: one of the
  offers above, or work towards release 0.5.0.0 (plan, "R2").

## Notes
- The nightly runs at night: don't offer it in a session.
- The latest nightly (`logs/nightly/2026-12-26-2138`, PASS) tested
  `8f1e84b`; `test/` and the build files have changed since.
- Cabal and wasm take their versions from the date in `cabal.project`.
  The warning that the package list is old is harmless now.
- Mutate spec files only in a scratch copy of the tree (the contract);
  the copy builds in about 30 s.
- `experiments/*/logs/` is gitignored, so a new log needs `git add -f`.
- fourmolu doesn't wrap long lines: run the 80-column check after it.
