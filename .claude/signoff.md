# Sign-off, 2026-12-18

## Where we are
- Branch `claude-dev` (confirmed at sign-on this session; never `main`).
- Last commit `ed884fb` "Prove an empty hole read in pieces matches its
  whole text" (P1.10e1). Before it: `5696602` (P1.10d3), `6c5e602`.
- Last closed task: P1.10e1, ticked "Done 2026-12-18 (reviewed)", with
  its notes and decisions under it in `.claude/plan.md`.

## Uncommitted
Nothing but this file: the tree was clean after `ed884fb`.

## Last check
The full check passed on the committed tree (`ed884fb`): stack 258/0 ×3
(19 to 62 s), cabal 258/0 (34.7 s, no warnings), wasm 258/0 PASS
(88.7 s; an earlier run on nearly the same tree took 211 s), `make rocq`
157 closed, `make metatheory` exit 0, fourmolu, 80 columns, plan
references clean. Only `CLAUDE.md` (a reflowed line) and the plan
changed after the test runs.

## Open questions
- Not answered: `/verify` with one stack run instead of three, relying
  on cabal and wasm as the other two (edits `CLAUDE.md`, the verify
  skill and `~/.claude/rules/haskell-testing.md`). Proposed; you replied
  only to the other decisions.
- Offered, not taken: a Rocq proof of `lem:prefix-fold-lawful`, beside
  `delimitedFold_lawful` in `Folds.v` (~150–250 lines, a guess), as a
  task of its own.
- The suite is slow because rare covers make checkCoverage run 800–1600
  tests ("hands back text from an earlier piece": 3% against 1.5%).
  Weighting the families 2:1:1 made it worse; the watchdog is now 300 s.
  Other ways to speed it up were not tried.

## Next
P1.10e2, the round trip: `conj:round-trip`, restated with the finish, by
induction over the schema through `node` and `holes`, with
`lit_pieces_read` for literals and `scan_pieces_*` for empty holes;
`conj:delimited-matches` as its corollary. Read P1.10e's entry and its
findings in `.claude/plan.md` first. It gets its own plan in plan mode
before any code, and may need splitting. Decided already: widen
`prop_roundTrip` from equal pieces (`DT.chunksOf`) to random splits.

## Notes
- `~/.claude/plans/robust-zooming-sunset.md` now holds the third-family
  plan, not e1's; the e1 record is in `.claude/plan.md`.
- Finding, not fixed: `FillingFoldsSpec`'s older law generators use
  fixed sizes and small alphabets (e.g. `genDelimitedFoldCase`, texts of
  up to 9 characters over `abz`); P1.17a covers it.
- `foldFilling` folds never hand back nothing (they hand back the
  stopping character); a fold built with `endedFold` can.
- Under checkCoverage, a cover whose rate sits near its minimum makes
  runs long (80–100 s for one property): reset minimums after any
  generator change.
- Scratch mutation drivers (`scanMutations.py`, `prefixMutations.py`)
  are in the session scratchpad, which may be cleared.
- Rocq pitfalls: `simpl` unfolds a `cofix` under a projection (use
  `cbn` or equation lemmas); an association mismatch in `replace … by`
  is fixed with `rewrite !app_assoc`; `make rocq` greps for `admit`,
  `Axiom` and the like even in comments.
- hspec prints "1 example" for one property: grep "example".
