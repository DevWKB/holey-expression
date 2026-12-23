# Sign-off, 2026-12-23

## Where we are
- Branch `claude-dev` (confirmed at sign-on; never `main`).
- Last commit `033c4b3` "Bring the plan's stale entries up to date".
- Last closed task: P1.10f2b1 (`f97fffd`, `ResultsRelate` and its four
  builders; `EveryView`'s builders became instances).

## Uncommitted
Nothing: the tree is clean.

## In progress
- P1.10f2b2 "The walk and the theorem": at the **propose** step. Its plan
  is written in plan mode, in
  ~/.claude/plans/functional-percolating-hanrahan.md, but not approved.
  - The first approval prompt showed the stale f2b1 plan, because the
    write had failed. The user asked "Is this the same as the previous
    plan?" (yes, it was).
  - The fresh f2b2 plan was then written, and its prompt was rejected
    with no comment before sign-off. Its content has not been reviewed.

## Open questions
- Is the f2b2 plan acceptable as written? Present it again at sign-on
  and ask what to change.
- It asks for one build-file line: `theories/MatcherRenaming.v` in
  `rocq/_RocqProject`, after `theories/MatcherFunctionViews.v`.

## Next
- P1.10f2b2 (plan.md, P1.10f2b). The design so far:
  - a new `rocq/theories/MatcherRenaming.v`, with `renameMessage`,
    `renameOutcome`, `IsRenamedOutcome` and `RenamedResult`, an instance
    of `ResultsRelate`;
  - `node_renamed`, a walk like `node_views`;
  - `matchIncrementalWith_renamed`;
  - examples on `expDashed` / `renameDashed`: done, rejected (hole 1
    against hole 5), and a map that is not one-to-one;
  - `conj:match-renamed` becomes `thm:match-renamed`, with a proof on
    paper; the refs in `conj:respects-eq` and the summary table are
    updated.
- After it: P1.21 (widen `prop_matchRenamed` to undefined indices, and
  possibly to props giving an index two kinds), then P1.10f3.

## Notes
- **Last checks:**
  - f2b1: `make rocq` exit 0, 188 lemmas closed, and `/verify` step 8
    clean;
  - the Haskell suites last ran for f1 (`164f061`); no `.hs` file has
    changed since.
- A scratch `checkStatements.v` in the old session's scratchpad holds
  `Check`s of the 188 lemmas; scratchpads may be cleared, so rebuild it
  from `rocq/Assumptions.v` if it's gone.
- Finding, not in the plan: `rocq/theories/MatcherRoundTrip.v` line 27 is
  81 columns.
- The repo's volume vanished briefly during this session. Shell commands
  failed until it was back.
- No background tasks running.
