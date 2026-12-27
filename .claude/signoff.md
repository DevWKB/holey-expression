# Sign-off, 2026-12-27 (tenth session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-27).
- Last commit: `e788290` (tick of P1.17). Nothing committed this
  session.
- Last closed task: P1.17. This session: D1.1 ticked in the plan, done
  with P1.11 as its part 1 (reviewed), but not committed.

## Uncommitted
- `docs/draft/paper.tex`: D1.1, the section "Normal forms and matching"
  (reviewed).
- `rocq/theories/MachineFolds.v` (new), `TextReadFolds.v`
  (`lawful_byOutputs`, three `pickedFilling` lemmas), `_RocqProject`
  (one line), `Assumptions.v`: P1.11 part 2a.
- `test/Test/Helpers.hs` (`chunkMachineFoldOf` and friends;
  `machinePrefixStates` now `NonEmpty`), `FillingFoldsSpec.hs`
  (`machineExpectedBy`, property "foldChunks over any machine that reads
  in turn"): part 2a.
- `docs/metatheory/metatheory.tex`: chunk machines in `def:folds`,
  `lem:chunk-machine-folds`, translation entries: part 2a.
- `experiments/machine-fold-examples/` (new; `logs/run.txt` staged with
  `git add -f`): part 2a.
- `src/internal/Data/HoleyExp/HExpInternal.hs`: `foldChunks`' Haddock,
  "lawful when" in place of "only when" (the user's call).
- `.claude/plan.md`: P1.11 part list and 2a notes; D1.1 ticked.

## In progress
- P1.11 part 2a: done, reviewed and ticked 2026-12-27, with the
  `foldChunks` Haddock fix; nightly pending. Plan:
  `~/.claude/plans/dreamy-meandering-robin.md`. Its notes under P1.11
  record the off-plan changes the user accepted.
- Checks: `make rocq` passed (12.3 s); `make metatheory` clean;
  `make t` green (368 examples, 593.6 s), and again after the
  empty-chunk fix (368, 517.2 s). The Haddock fix came after: comment
  only, `make b` and `make d` clean.
- `/mutation-check`: 4 caught 3/3, 1 equivalent (see the plan's notes).

## Open questions
- Still offered: a corollary discharging `endsAtDelimiter` for cut
  fillings (P1.24); exporting `genIndexPool`; keeping and holding for
  chunk machines in general; modelling the eight machines for
  `lem:library-folds-keep`/`-hold`.
- Unexplained wasm time of "foldFilling reads only the states it
  visits" (144 s vs 87 s), probably noise; and the covers that settle
  past 1000 tests (listed in the previous handoff's notes in git).

## Next
- P1.11 part 2b (`foldFilling`
  lawful for every machine, part 3 of keeping/holding, `wholeFold`,
  `textFold`, relabel `conj:fold-filling-lawful`); its types are fixed
  in the approved plan's "Part 2b". Parts 3–7 need plans of their own.

## Notes
- Time estimates: the full stack suite takes about 530–600 s, not 53 s.
- Run `make nightly` on the tree once 2a is reviewed.
