# Sign-off, 2026-12-27 (eleventh session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-27).
- Last commit: `cd0e87c` (tick of D1.1 and P1.11 part 2a).
- Last closed task: P1.17. P1.11 is open: parts 1 and 2a are ticked,
  and 2b is done but unreviewed.

## Uncommitted (P1.11 part 2b, awaiting review)
- `rocq/theories/MachineFolds.v`: `readUnlessRejected`,
  `readByCharacters`, `foldFilling` with its lawful, shows, keeps and
  holds theorems, `wholeFold`, `wholeFold_shows`, `textFold`, and the
  shared `keepChunk_joined`.
- `rocq/theories/Folds.v`: `shortestAccepted_none`.
- `rocq/Assumptions.v`: 7 new theorems listed.
- `docs/metatheory/metatheory.tex`: `conj:fold-filling-lawful` became
  `lem:fold-filling-lawful`; Rocq status in the records, the
  translation table and the summary table.
- `.claude/plan.md`: the approved plan for parts 2b–7 noted under
  P1.11; 2b's notes (unticked).

## In progress
- P1.11, one approved plan for parts 2b to 7:
  `~/.claude/plans/serialized-juggling-sedgewick.md`. It was rechecked
  for duplication (`/recheckplan`) before approval.
- Part 2b: implemented. Awaits the user's review of the off-plan
  helpers: the name `readByCharacters`, `keepChunk_joined` and
  `shortestAccepted_none` (see 2b's notes in the plan).
- Checks on this tree: `make rocq` 13.1 s, all closed; `make metatheory`
  clean (no undefined references, the same 16 overfull boxes as `HEAD`);
  plan-reference check clean. No Haskell suite: no `.hs` change.

## Open questions
- Asked: start part 3 after the 2b review?
- Still offered: keeping and holding for chunk machines in general and
  for `spanFold`; modelling the eight machines for
  `lem:library-folds-keep`/`-hold`; the `endsAtDelimiter` corollary;
  exporting `genIndexPool`.

## Next
- P1.11 part 3: `spanFold`, `nonEmptyFold`, `realFloatFold` in
  `MachineFolds.v`. Read the approved plan's "Part 3".
- Decided: `realFloatFold` is over any `advance` and `convertOf`, with
  `readUnlessRejected` (now in 2b) as its character step, so it has no
  hypotheses. It reuses `keepChunk_joined`, and the part adds the
  experiment `experiments/combinator-fold-examples/`.
- Part 4 adds `lawful_byOutputsAt` and `lawful_byInvariant` to
  `TextReadFolds.v`, and switches `foldChunks_lawful` to the first.

## Notes
- Your calls today: Rocq also proves orFold keeps (part 2 of
  `lem:or-fold-lawful`) and `lem:list-fold-keeps`. Lemmas with no paper
  proof get "proved in Rocq" and an outline.
- Part 2a's nightly is still pending: the latest run
  (`logs/nightly/2026-12-26-2138`) tested `8f1e84b`.
- `/recheckplan` can only be started by you; the Skill tool refuses it.
- The full stack suite takes about 520–600 s.
