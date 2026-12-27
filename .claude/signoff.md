# Sign-off, 2026-12-26 (sixth session)

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-26).
- Last commit before sign-off: `ebf6370`. This session's work, its tick
  and this handoff are committed at sign-off, at your request.
- Closed this session (reviewed): P1.25 (folds by the text read, in
  Rocq). No Haskell changed, so it needs no nightly of its own.

## Uncommitted
- Nothing, once the sign-off commit lands.

## Open questions
- Still offered and not taken: a corollary discharging the round trip's
  `endsAtDelimiter` for cut fillings (P1.24's notes); exporting
  `genIndexPool`; a targeted `foldChunks` mutation search.
- Not started this session (your call): `make nightly` for P1.17f T7's
  tree, which is still "nightly pending".

## Next
- A `make nightly`, then `/nightly-report`. Last measured: 2 h 54 min
  (`logs/nightly/2026-12-26-1535`); CLAUDE.md's "about 2½ hours" is now
  low.
- Then not yet picked, each from "explain", in plan mode: P1.26 (match
  views, on paper and in Rocq), or the `thm:fed-suffixes` finding under
  P1.17e4 (widen to folds that agree until they end; not a task yet).
- `HoleyExp.TextReadFolds` is where Rocq proofs of
  `lem:keeping-text-read-folds` and `lem:holding-text-read-folds` would
  go (not tasks yet): they can reuse `foldByTextRead_lawful`,
  `fillingsOf` and the `shortestAccepted` search.

## Notes
- Last checks, on the final tree: `make rocq` 11.5 s, 235 closed under
  the global context; `make metatheory` exit 0, 16 overfull boxes, no
  undefined references; plan-reference hook clean; new `.v` and `.ghci`
  files within 80 columns. Haskell suites not run: no `.hs` change.
- Experiment `experiments/text-read-fold-examples`: all five Rocq
  examples agree with the tests in GHCi (GHC 9.10.3). GHCi reaches a
  spec's internals with `:module + *Data.HoleyExp.FillingFoldsSpec`;
  `stack ghci` of the suite loads in about 3 s after `make bt` (13 s).
- `make metatheory` took 1.5 s; no earlier time was logged.
- Finding, not fixed (from before): `endsAt d f` and `prefixes d`
  (`HExpSpec.hs`) use 1-character names.
- Check carried from last session, kept: reuse existing bindings and
  names for the same notion, and count callers before citing them.
- No background tasks are running.
