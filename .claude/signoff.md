# Sign-off, 2026-12-26

## Where we are
- Branch `claude-dev` (confirmed at sign-on, 2026-12-26).
- Last commit `c6afaf2` (plan ticks); before it `6bd9ebd` (P1.28 +
  P1.29, the top-bit helpers) and `e40a776` (nightly testing).
- Last closed: P1.29, `topBit`'s value in the metatheory (reviewed,
  nightly pending). P1.28 and the nightly-testing task: reviewed.

## Uncommitted
- `.claude/signoff.md`: this handoff. Nothing else.

## In progress
- Nothing.

## Open questions
- None asked and unanswered.
- Offered and not taken: exporting `genIndexPool` (a public API change);
  a targeted `foldChunks` mutation search.

## Next
- Tonight: the first `make nightly` (about 2½ hours; leave the tree
  alone). Next session starts with `/nightly-report` on `logs/nightly/`.
  It is the verdict for P1.28, P1.29 and the tooling task (all "nightly
  pending").
- Then not picked yet, each starting at "explain" in plan mode:
  1. P1.30, `topBit`'s value in Rocq (read P1.30 and P1.29's notes in
     `.claude/plan.md`): extend `ax:twos-complement-bits` to `bit`
     with a fetched reference, prove the value lemma in `TopBit.v`, add
     it to `Assumptions.v`, and update `conj:top-bit-value`'s record.
  2. P1.17f T6: bias the orFold-law generators (2.9% vs 2.2) and the
     random lawful fold (0.45% vs 0.18) so their covers settle near
     1000 tests; never lower a minimum. The nightly late-cover list
     measures them.
  3. P1.17f T7, P1.17e4 (`reachedFold`), P1.24–26 (Rocq).

## Notes
- Last full check: `/verify` on the committed tree `6bd9ebd`'s Haskell
  (only `.claude/plan.md` changed after): stack 366/0 (522.8 s, alone);
  metatheory and Rocq exit 0 (226 assumptions closed); fourmolu,
  80 columns, naming, module lists and plan references clean. Cabal and
  wasm not run since P1.28's tree; the nightly runs them.
- New global rule (`~/.claude/rules/engineering.md`, at your request):
  when starting a test suite, give an approximate finish time (duration
  and clock time) from the last measured time, naming its source. Last
  stack time to use: 522.8 s alone.
- Answered: a hook can't run `/clear` or any slash command (checked
  against the hooks reference, 2026-12-26); it can only react to one
  (SessionStart matcher `clear`, SessionEnd reason `clear`).
- Corrections this session: the first P1.29 plan was sent back for a
  recheck against duplicated code or types (second time in a row, after
  P1.28). Now a global rule (`~/.claude/rules/plans.md`, step 4 of the
  plan check): every code plan has a "Reuse and duplication" section
  (new code, reused, duplicates found, ruled out) before it is shown.
- `CHANGELOG.md` line 66 and Makefile lines 17 and 51 are over 80
  columns, from before; not touched.
- Budget rule still in use: a property listing splits moves to
  `fewerSplitsChecked` when it grows by more than 30 s.
- No background tasks running.
