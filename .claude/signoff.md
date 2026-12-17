# Sign-off, 2026-12-17

## Where we are
- Branch `claude-dev` (confirmed once per session, at sign-on; never `main`).
- Last commit `c77a657` "Prove the hole operations keep the invariants"
  (P1.4b). Before it: `60de4ed` (P1.4a), `d5b57ca` (P1.3b).
- Last closed task: P1.4b (hole operations keep the invariants;
  `Reachable`). P1.4 and its parent are ticked.

## Uncommitted
Nothing: the tree is clean.

## In progress
Nothing. This session did no work beyond writing this handoff.

## Last check
`/verify` passed for P1.4b, on the tree committed as `c77a657` (per its
Done notes): stack 244/0 ×3, cabal 244/0 (no warnings), wasm 244/0
(3.4 s), metatheory (two pre-existing underfull boxes), rocq (95 closed),
80 columns, plan references clean. Not rerun this session; no code has
changed since.

## Next
P1.5 Matcher views (`rocq/theories/Matcher.v`): M1–M2; adds
`R_matcherView` to `Reachable`, closing the last open part of
`conj:reachable`. Read `.claude/plan.md`, "P1: Rocq proofs of the main
properties": Approach ("Matcher views" bullet: abstract states of schema,
`context`, `prefixProps`, `schemaProps`, position; transitions mirroring
`node`/`holes`/`next`/`filledWith`/`stillEmpty`; `lit`, `scan` and the
folds only choose transitions), then Tasks. Starts at "explain"; consider
splitting it like P1.3 and P1.4 before any code.

## Notes
- Open finding, in the plan but not scheduled: `caseHole`'s `UndefHole`
  branch repeats all three lookups.
- P1.4b finding, recorded as a gap: `genReachable` has no per-operation
  coverage minimum.
- Per-task plan files in `~/.claude/plans/` get overwritten; each task's
  record lives in `plan.md`'s Done notes.
- No background tasks running.
