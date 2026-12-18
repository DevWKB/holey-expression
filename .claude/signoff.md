# Sign-off, 2026-12-18

## Where we are
- Branch `claude-dev` (confirmed at sign-on this session; never `main`).
- Last commit `47a48ae` "Prove the delimited fold lawful in Rocq"
  (P1.10c). Before it: `793b425` (P1.10b), `41ec840` (P1.10a).
- Last closed task: P1.10c, ticked with Done notes. The plan's closed P1
  and Tooling entries carry their commit hashes.

## Uncommitted
Nothing: the tree is clean.

## In progress
P1.13 (`delimitedFold` takes only rejections that keep their reason),
at "propose". The plan is written in
`~/.claude/plans/smooth-doodling-octopus.md` but not yet approved: the
approval prompt was answered with `/signingoff`. Start the next session
by presenting it again in plan mode. Its choices:
- a `newtype ForbiddenCharacters = ForbiddenCharacters Text` in
  `Test.Helpers` (the first forbidden character is the reason), with
  `forbidNothing` and `forbidZ` replacing `const Nothing` and
  `zRejection`;
- Rocq `forbiddenRejection`, `forbiddenRejection_keepsReason` and
  `forbiddenDelimitedFold_lawful`;
- metatheory: $\zeta_Z$ in `def:folds`, and a second part of
  `lem:delimited-fold-lawful`;
- one mutation outside the contract's paths, in `test/Test/Helpers.hs`,
  which approving the plan approves.

## Last check
`/verify` passed on the P1.10c tree, now `47a48ae`: stack 253/0 ×3
(about 1 s), cabal 253/0 (no warnings), wasm 253/0 (3.1 s), rocq 145
closed, metatheory clean (two older overfull boxes), fourmolu, 80
columns, plan references clean. Only `.claude/plan.md` and this file
changed after it.

## Open questions
- P1.13's plan is awaiting your approval.
- Offered, not taken: whether `Data.HoleyExp.HExpInternal` stays in
  `exposed-modules` (it lets users build unlawful folds with
  `endedFold`/`rejectedWith`; a public API change, your call).
- Offered earlier, not taken: extend the project deny list.

## Next
P1.13, at "propose": re-present the plan above. After it, the open
tasks are P1.12 (hunt a `validateFold` counterexample to "a rejection is
final") and P1.10d (a functional matcher in Rocq, with `lit`; split it
first if needed). You chose P1.13 first, because P1.10e's proofs will use
the helper.

## Notes
- Rocq pitfalls: `count_occ N.eq_dec` elaborates at `N` or `HoleIndex`
  (state helpers with `@count_occ HoleIndex`); `lia` doesn't see `set`
  bodies; `simpl` unfolds a `cofix` under a projection (use
  `cbn [fold_left concat]` or equation lemmas); importing `String`
  shadows `length`.
- `make rocq` greps `rocq/theories` for `admit`, `Axiom`, `Parameter`,
  `Conjecture` and their plurals as words, even in comments.
- hspec prints "1 example" for one property: grep "example".
