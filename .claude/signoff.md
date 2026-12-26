# Sign-off, 2026-12-26

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-26).
- Before this sign-off's commits: last commit `e938881` (the previous
  handoff). The P1.30 work, its plan tick and this handoff are committed
  at sign-off, at your request.
- Last closed: P1.30, `topBit`'s value in Rocq (reviewed, nightly
  pending). Still nightly pending, from before: P1.28, P1.29, and the
  nightly-testing task.

## Uncommitted
- Nothing, once the sign-off commits are made.

## In progress
- Nothing.

## Open questions
- None asked and unanswered.
- Offered and not taken (from earlier sessions): exporting
  `genIndexPool` (a public API change), and a targeted `foldChunks`
  mutation search.

## Next
- `make nightly` has never run: `logs/nightly/` is empty. Run it
  (about 2½ hours; leave the tree alone), then `/nightly-report`. It
  gives the verdict on P1.28, P1.29, P1.30 and the tooling task.
- Then not yet picked; each starts at "explain", in plan mode:
  1. P1.17f T6: bias the orFold-law generators (2.9% against a 2.2
     minimum) and the random lawful fold (0.45% against 0.18), so that
     their covers settle near 1000 tests. Never lower a minimum. The
     nightly's list of late covers measures them.
  2. P1.17f T7, P1.17e4 (`reachedFold`), and P1.24–26 (Rocq).

## Notes
- Last full check, on the P1.30 tree before the plan tick:
  - `make t`: 366/0, 452.8 s.
  - `make rocq`: 11.2 s, 231 lemmas closed.
  - `make metatheory`: clean, with 16 overfull boxes as before.
  - `make d`: no warnings.
  - fourmolu, 80 columns and the plan-reference check: clean.
  - Not run since P1.28's tree: cabal and wasm. The nightly runs them.
- Corrections this session:
  - The P1.30 plan came back for a recheck against duplicated code
    (the third time in a row). The miss: Stdlib wasn't searched
    (`Z.smodulo`, `Z.testbit_mod_pow2`).
  - At your request, step 4 of `~/.claude/rules/plans.md` now says to
    search the language's standard library by the shape of each step
    (Rocq `Search` on a pattern, Hoogle on a type) before writing a
    helper.
  - Check for next time: before a plan's reuse section, search the
    project, then the standard library, by shape.
- Measured this session: `make rocq` takes about 11 s. Use it for
  estimates.
- From before, not touched: `CHANGELOG.md` line 66 and Makefile lines
  17 and 51 are over 80 columns.
- No background tasks are running.
