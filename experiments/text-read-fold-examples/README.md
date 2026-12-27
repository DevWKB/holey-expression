# Folds by the text read: do the Rocq examples agree with the tests?

## Question

`rocq/theories/TextReadFolds.v` translates the tests' folds by the text
read into Rocq: `textReadOutputs` for `EveryLawfulFold` and
`LawfulStop` (`Test.Helpers`), and the stop read off a fold,
`stopOfFold` (`FillingFoldsSpec`). Its worked examples are proved by
evaluation in Rocq. Do the same functions and texts give the same
results in the tests' Haskell? A disagreement would mean the
translation misreads the tests.

The examples cover the places where the translation's shape differs
from the tests':

- the shortest stopping prefix found by a search instead of a walk;
- a later rejection's reason, taken from the text's own stop;
- positions taken modulo the number of fillings, in `Z` against
  Haskell's `Int` `mod`, for a negative position and one past the end;
- an end with no filling to pick;
- the position of a length among the fillings (`positionIn` against
  `length . takeWhile`).

**Guess, written down before running.** All five examples agree.

Run on 2026-12-26 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55).

## Method

`examples.ghci` is a GHCi script. It uses the public API
(`Data.HoleyExp.Text`) and the test helpers (`Test.Helpers`), and, for
the last example, the spec's top-level names
(`:module + *Data.HoleyExp.FillingFoldsSpec`). Every example but the
last reads with Rocq's `evenReading`: the text when its length is even,
and the reason `odd` otherwise.

| Rocq example | Stop | Text |
|---|---|---|
| `rejection_reason_changes` | rejects with `first` at `ab`, `later` at `abc` | `abc`, then `abcd` |
| `end_position_negative` | ends at position -1 at `abcd` | `abcdef` |
| `end_position_wraps` | ends at position 4 at `abcd` | `abcd` |
| `end_without_fillings_reads_on` | ends at 0 everywhere, every reading the reason `none` | `abc` |
| `stop_read_off_delimited_fold` | read off the delimited fold ending at `.`, nothing forbidden | `ab`, then `ab.c` |

From the repo root, after `make bt`:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/text-read-fold-examples/examples.ghci
```

`logs/run.txt` holds the output from the first heading on, with GHCi's
prompts and the build lines removed. GHCi also warns
`-Wmissing-export-lists` for its own interactive modules (`Ghci1`,
`Ghci2`): the project's warning flags apply to the script's
definitions, and nothing is wrong.

## Results

| Rocq example | Rocq's value | Tests |
|---|---|---|
| `rejection_reason_changes` | `(inl odd, Some later, None)`, then `(inl first, Some first, None)` | `(Left "odd",Just "later",Nothing)`, then `(Left "first",Just "first",Nothing)` |
| `end_position_negative` | `(inr abcdef, None, Some (abcd, ef))` | `(Right "abcdef",Nothing,Just ("abcd","ef"))` |
| `end_position_wraps` | `(inr abcd, None, Some (ab, cd))` | `(Right "abcd",Nothing,Just ("ab","cd"))` |
| `end_without_fillings_reads_on` | `(inl none, None, None)` | `(Left "none",Nothing,Nothing)` |
| `stop_read_off_delimited_fold` | `LawfulReadsOn`, then `LawfulEnds 2` | `LawfulReadsOn`, then `LawfulEnds 2` |

## Findings

- All five examples agree with the tests. The guess held.
- -1 modulo 3 is 2 in both, and 4 modulo 3 is 1: Haskell's `Int` `mod`
  by a positive count agrees with Rocq's `Z.modulo` here, as the
  metatheory's reference to `GHC.Internal.Real` says it does in general.
- At `abcd`, a stop that reads on keeps the first reason, and the
  filling `abcd` is shown as that reason; at `abc`, the text's own stop
  gives the reason `later`.
