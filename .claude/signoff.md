# Sign-off, 2026-12-24

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-24).
- Last commit: P1.17a4d (mapping over a fold's fillings), on top of
  `1b601b0`, made at the user's request.
- Last closed task: P1.17a4d, ticked with its Done notes in
  `.claude/plan.md` and committed.

## Uncommitted
- Nothing. The P1.17a4d commit also holds the session before's setup
  changes: P1.17a4f added to `.claude/plan.md`, and
  `.claude/skills/verify/SKILL.md` pointing to the global background
  rule.

## In progress
- Nothing. P1.17a4d was planned, approved, implemented, closed and
  committed at the user's request; the user has not yet reviewed the diff
  line by line.

## Open questions
- Rocq follow-up for P1.17a4d (your call): model `fmap` on folds in
  `HoleyExp.Folds` and prove `lem:fold-map` parts 1–2. Not yet a task.

## Next
- P1.17a4f: a metatheory claim, with properties, for which ready-made
  folds keep their fillings (`def:keeps-fillings`). Read its entry in
  `.claude/plan.md`, just before P1.17a4d. Starts at explain, in plan
  mode. Then P1.17b (matcher properties).
- `AnyFoldSource` and `genMapping` (FillingFoldsSpec) may serve a4f's
  properties.

## Notes
- `/verify` on the current tree: stack 290/0 (383.4 s, beside the
  others; was 136.0 s at 281 tests); cabal 290/0 (436.9 s, no
  warnings); wasm 290/0 PASS (1041.7 s; was 503.8 s);
  `make metatheory` exit 0, no undefined reference, the same 8 overfull
  boxes; `make rocq` skipped (no `rocq/` change); fourmolu, 80 columns,
  imports, names, modules and plan references clean.
- The suite is much slower: the nine new properties take about 150 s
  alone (listFold 41 s, pairFold 31 s). Measured, not tuned; worth a
  look if the time matters (an efficiency finding, not fixed).
- The combinators are parametric in their fillings, so only mutants of
  `fmap`, or ones that add a constraint, can break the commutation
  properties; all seven planned mutants were caught 3/3.
- Mutation logs and scripts are in the session scratchpad; nothing there
  is needed (no experiment was cited).
