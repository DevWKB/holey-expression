# Sign-off, 2026-12-25

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-25).
- Last commit: `f82ca17` (P1.17f T3: large hole indices from the whole
  word range).
- Last closed task: P1.17f T3 (reviewed, ticked, committed).
- P1.17e closed 2026-12-25 (e1–e3 done; e1 and e2 cover every module
  `Assumptions.v` lists). Uncommitted.

## Uncommitted
- `.claude/signoff.md`: this handoff.
- `.claude/plan.md`: P1.17e ticked.

## Open questions
- Deferred (your call): Tooling "Shrink the cases that carry random
  functions".
- Finding from P1.17e3, not a task yet: `MatcherRoundTrip.v`'s
  `reachedFold` (`givenFold hole = holeFold hole`) is an equality of
  folds that may widen to `FoldsAgreeUntilEnded` the same way.
- Findings from P1.17f T3 (recorded under T3, not tasks yet):
  `genShortText`'s fixed `choose (0, 3)` length has no written reason;
  "has an index with its top bit set" is written three times
  (NatSetSpec, NatMapSpec, GeneratorsSpec).

## Next
- P1.17f T4: the "however the input is split" claims → also every
  split of short inputs (as d3 did for `prop_rejectsOnItsStep`). Starts
  at "explain", in plan mode. Read `.claude/plan.md` under P1.17f first.
  The other open P1.17f items are T6 and T7.

## Notes
- Last full check: `/verify` on the tree committed as `f82ca17` (only
  `.claude/plan.md` changed after it):
  - stack 336/0 (74.4 s), cabal 336/0 (79.0 s, no warnings), wasm 336/0
    PASS (276.8 s), all three run at once;
  - `make metatheory` exit 0 (13 overfull boxes, none in edited lines);
  - `make rocq` not run (no `rocq/` change since 40f811c, 223 entries).
- T6 overlap: T3's weight change (2 → 4) moved part 3's "a large index"
  cover from 13% (needed 3200 tests) to 19–24% (settles at 1000). T6's
  orFold and random-lawful-fold covers are untouched.
- Mutation script (scratchpad, gone after a reboot) ran each mutant 3×
  per property with a `finally` restore; the before/after pattern (miss
  before the generator change, catch after) worked well as evidence.
- No background tasks are running.
