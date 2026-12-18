# Sign-off, 2026-12-18

## Where we are
- Branch `claude-dev` (confirmed at sign-on this session; never `main`).
- Last commit: P1.10c, "Prove the delimited fold lawful in Rocq". Before
  it: `793b425` (P1.10b), `41ec840` (P1.10a), `9ec3f6e` (P1.9),
  `d9d40ae` (`genWithViews` fewer wasted views).
- Last closed task: P1.10c (input text and folds in Rocq), ticked with
  Done notes. P1.9, P1.10a and P1.10b are closed too; the plan's closed
  P1 and Tooling entries now carry their commit hashes.

## Uncommitted
Nothing: the tree is clean.

## In progress
Nothing.

## Last check
`/verify` passed on the P1.10c tree: stack 253/0 ×3 (about 1 s), cabal
253/0 (no warnings), wasm 253/0 (3.1 s), rocq 145 closed, metatheory
(no undefined references; two older overfull boxes), fourmolu, 80
columns, plan references clean. Only `.claude/plan.md` and this file
changed after it.

## Open questions
- Offered, not taken: whether `Data.HoleyExp.HExpInternal` stays in
  `exposed-modules` (it lets users build unlawful folds with
  `endedFold`/`rejectedWith`; a public API change, your call).
- Offered earlier, not taken: extend the project deny list.

## Next
Three open tasks; the order is yours:
- P1.10d, a functional matcher in Rocq (~650, now with `lit` and its
  split lemma): propose a split first if the proposal shows the need.
- P1.12, does `validateFold` keep "a rejection is final"? A property
  hunting for a counterexample; a fix would be a task of its own.
- P1.13, `delimitedFold` takes only rejections that keep their reason:
  fix the test helper's trap in its type, plus a Rocq lemma.
Each starts at "explain".

## Notes
- Rocq pitfalls (P1.10b, P1.10c): `count_occ N.eq_dec` elaborates at
  `N` or `HoleIndex` (state helpers with `@count_occ HoleIndex`); `lia`
  doesn't see `set` bodies; `simpl` unfolds a `cofix` under a projection
  (use `cbn [fold_left concat]` or equation lemmas); importing `String`
  shadows `length`.
- `make rocq` greps `rocq/theories` for `admit`, `Axiom`, `Parameter`,
  `Conjecture` and their plurals as words, so they can't appear even in
  comments.
- hspec prints "1 example" for one property: grep for "example", not
  "examples", when running one spec.
