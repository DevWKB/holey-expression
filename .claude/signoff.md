# Sign-off, 2026-12-17

## Where we are
- Branch `claude-dev` (confirmed at sign-on this session; never `main`).
- Last commit `c3944dd` "Prove the hole-kind laws in Rocq" (P1.8).
  Before it: `7aaa72e` (P1.7, monoid laws, with the `genReachable`
  bare-chunk change), `8f9f875` (`/generator-stats` repair).
- Last closed task: P1.8 (hole-kind laws), ticked with Done notes.
  P1.5 to P1.7 and the Tooling entry are closed too.

## Uncommitted
Nothing: the tree is clean.

## In progress
Nothing. Every task this session was reviewed, closed and committed.

## Last check
`/verify` passed on the P1.8 tree, now `c3944dd`: stack 245/0 ×3
(about 1.1 s), cabal 245/0 (no warnings), wasm 245/0 (3.9 s), rocq 124
closed, metatheory (two pre-existing underfull boxes), plan references
clean. Only `.claude/plan.md` changed after it.

## Open questions
- Offered, not taken: extend the project deny list; look into why
  `genWithViews`' matcher outcomes are 67% failed (Tooling finding).

## Next
P1.9: `allHoles`, `update` round trip, `decompose` kinds (T4). Start
at "explain". Read the P1 "Approach" and the P1.9 line in
`.claude/plan.md`. Existing tests to state and prove:
"allHoles is every index in the structure, each once" (`genReachable`),
"filling then emptying a hole changes nothing" (`genHExp`), "the rest
keeps the kinds of its holes" (`genSomePluggedHExp`), all in
`HExpInternalSpec`. Rocq already models `update`, `decompose`,
`holeIndices`; `allHoles` and the hole queries are not modelled yet.
P1.10 (matcher behaviour, rendering) is split and proposed after P1.9.

## Notes
- Proof patterns that worked: state props laws as equalities and prove
  them with `NatMap.extensionality`/`NatSet.extensionality` (the model is
  canonical); `cbn [... emptyHolesHP filledHolesHP pluggedHolesHP]` to
  reduce record projections; `change` to name leaf props fields;
  `cbv beta` after `member_filter`/`lookup_filterKeys` before rewriting
  under the kept predicate.
- Stdlib has no `isSome`; `HoleKindLaws.v` defines `hasFilling`.
- The mutation script `mutate-kinds.py` in the session scratchpad
  counted only "examples"; hspec prints "1 example" for one property.
- The global Stop hook (`~/.claude/hooks/notify-done.sh`) was added
  this session; whether its banner shows was not confirmed.
- The plan's `## History` has no entry after R1; no status section.
