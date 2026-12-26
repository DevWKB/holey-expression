# Sign-off, 2026-12-26 (second session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-26).
- Last commit before sign-off: `b882f32` (the previous handoff). The T6
  work, its tick and this handoff are committed at sign-off, at your
  request.
- Last closed: P1.17f T6, random lawful folds draw their stop weight
  per fold (reviewed, nightly pending). Still nightly pending, from
  before: P1.28, P1.29, P1.30 and the nightly-testing task.

## Uncommitted
- Nothing, once the sign-off commits are made.

## In progress
- Nothing.

## Open questions
- None asked and unanswered.
- Offered and not taken (earlier sessions): exporting `genIndexPool`
  (public API change), and a targeted `foldChunks` mutation search.

## Next
- `make nightly` tonight (you said you'd run it): about 2½ hours, leave
  the tree alone; then `/nightly-report`. `logs/nightly/` is still
  empty. It gives the verdict on P1.28, P1.29, P1.30, the tooling task
  and T6.
- Then not yet picked; each starts at "explain", in plan mode:
  1. P1.17f T9 (new): listFold's later-item rejection cover fell to
     1.28–1.53% (minimum 0.85) after T6, so "listFold over any lawful
     fold" settles at 6400–12800 tests. Likely cause: folds of weight 0
     or near it stop in the first item.
  2. P1.17f T7, P1.17e4 (`reachedFold`), and P1.24–26 (Rocq).

## Notes
- Last full check, on the T6 tree before the plan tick:
  - `stack test --ta '--times'` (what `make t` runs, plus spec times),
    run alone: 366/0, 452.9 s (HEAD's baseline: 465.5 s).
  - `make metatheory`: clean, 16 overfull boxes as before.
  - fourmolu, 80 columns, plan-reference check: clean.
  - Not run: cabal and wasm (no width dependence; the nightly runs
    them), `make rocq` (no `rocq/` change).
- Corrections this session:
  - The first T6 plan came back for a recheck against duplicated code
    and needless types (the fourth time in a row). The miss: a new
    `StopKind` type and three branches where one `Int` weight did
    nearly as well.
  - Check for next time: before the reuse section, ask whether a
    smaller parameterisation (one value instead of a new type) does the
    job, and measure it before proposing the larger one.
- Interpreted GHCi experiments: `stack ghci … --ghci-options=
  '-fbyte-code -fforce-recomp'` is needed for `:module *Spec`; with
  object code, `*` fails and `:add *` breaks linking.
- Finding, in T9: `PrefixEnd` and `MachineStop` also draw their stops
  per argument (9 : 1).
- From before, not touched: `CHANGELOG.md` line 66 and Makefile lines
  17 and 51 are over 80 columns.
- No background tasks are running.
