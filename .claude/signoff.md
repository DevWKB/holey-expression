# Sign-off, 2026-12-26 (third session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-26).
- Last commit before sign-off: `780efc7`. The work below, its ticks and
  this handoff are committed at sign-off, at your request.
- Last closed: P1.17f T9 (listFold's later-item cover) and T10
  (`fillingStopped`), both reviewed, nightly pending. Also still
  nightly pending: P1.28, P1.29, P1.30, the nightly-testing task, T6.

## Uncommitted
- Nothing, once the sign-off commits are made.

## Open questions
- None asked and unanswered.
- Offered and not taken (earlier sessions): exporting `genIndexPool`
  (public API change), and a targeted `foldChunks` mutation search.

## Next
- `make nightly` (about 2½ hours; leave the tree alone), then
  `/nightly-report`. `logs/nightly/` is still empty. It gives the
  verdict on T6, T9, T10, P1.28–30 and the tooling task.
- Then not yet picked; each starts at "explain", in plan mode:
  P1.17f T7 (`genKeepingListCase`'s plain cut branch), P1.17e4
  (`reachedFold`), P1.24–26 (Rocq).

## Notes
- Last full check, on the final tree (code unchanged since):
  - `stack test --ta '--times'`, run alone: 367/0, 439.4 s.
  - `make d`: 15 s, 100% documented in every module.
  - `make metatheory` at 11:43 on the T9 `.tex` (unchanged since):
    exit 0, 16 overfull boxes.
  - fourmolu, 80 columns, names, plan references: clean.
  - Not run: cabal and wasm (no width dependence; the nightly runs
    them), `make rocq` (no `rocq/` change).
- New public API: `fillingStopped` (exported from `Data.HoleyExp.HExp`,
  CHANGELOG under Unreleased). Test count is now 367.
- Corrections this session:
  - The first T10 plan kept the predicate test-only and listed export
    as ruled out (public API). You chose to export it and use it in
    the library. Check for next time: when a duplicate spans the
    library and the tests, offer the export as the recommended option,
    and ask, instead of ruling it out.
  - You added a global rule (`~/.claude/rules/engineering.md`, "Every
    task gets a time estimate before it runs"): any non-instant task,
    single specs, experiments and mutation runs included, gets a clock
    time and a duration before it starts. This session missed it for
    the experiment, mutation and one-spec runs.
- Findings, not fixed:
  - `PrefixEnd` and `MachineStop` draw their stops per argument (9 : 1),
    in the T9 entry of the plan.
  - "the first item is rejected…" (3.6–4% against 1.5) is now the
    listFold cover that settles last (1000–1600 tests).
- From before, not touched: `CHANGELOG.md` line 68 and Makefile lines
  17 and 54 are over 80 columns.
- No background tasks are running.
