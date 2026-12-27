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

## Second run: the folds that keep and hold their fillings

### Question

`TextReadFolds.v` now also models the tests' families `FillingsKept`
and `FillingsHeld`. `textReadOutputs` takes the family, the keeping
family ends at the longest filling (position -1) and shows a filling
read past its end as a reason, and the held fold is the keeping fold
over a reading of its own, `heldReading`. The tests instead change the
reading shown inside their walk (`firstStopOf`). Do the three new Rocq
examples give what the tests' `textReadOutputs FillingsKept` and
`FillingsHeld` give? Rocq's `asReason` and `asFilling` are `id`, as the
tests' are on `Text`.

The examples cover:

- a stop that rejects, turned into an end at the longest filling, and a
  filling read past that end shown as a reason;
- an end at the longest filling, where the stop's own position picks a
  shorter one;
- a reason shown as a filling once a prefix has made one, and an end at
  such a held filling, which the plain reading has no filling at.

**Guess, written down before running.** All three examples agree.

Run on 2026-12-26 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55).

### Method

The same script, with three examples added after
`end_without_fillings_reads_on`. They call `textReadOutputs FillingsKept`
and `textReadOutputs FillingsHeld` directly, and the last reads with
`emptyOnlyReading`: the empty text for the empty text, and the reason
`no` otherwise.

| Rocq example | Family | Stop | Text |
|---|---|---|---|
| `kept_ends_instead_of_rejecting` | `FillingsKept` | rejects with `first` at `ab`, `later` at `abc` | `abc`, then `abcd` |
| `kept_picks_longest` | `FillingsKept` | ends at position 0 at `abcd` | `abcd` |
| `held_ends_at_held_filling` | `FillingsHeld`, with `emptyOnlyReading` | ends at position 0 at `abcd` | `abc`, then `abcd` |

`logs/second-run.txt` holds the output, trimmed as `logs/run.txt` is.

### Results

| Rocq example | Rocq's value | Tests |
|---|---|---|
| `kept_ends_instead_of_rejecting` | `(inl odd, None, Some (ab, c))`, then `(inl abcd, None, Some (ab, cd))` | `(Left "odd",Nothing,Just ("ab","c"))`, then `(Left "abcd",Nothing,Just ("ab","cd"))` |
| `kept_picks_longest` | `(inr abcd, None, Some (abcd, ""))` | `(Right "abcd",Nothing,Just ("abcd",""))` |
| `held_ends_at_held_filling` | `(inr no, None, None)`, then `(inl no, None, Some (no, d))` | `(Right "no",Nothing,Nothing)`, then `(Left "no",Nothing,Just ("no","d"))` |

The five examples of the first run gave the same values as before.

### Findings

- All three new examples agree with the tests. The guess held.
- The held fold as the keeping fold over `heldReading` agrees with the
  tests' walk, which counts a held filling among the fillings as it
  goes. At `abcd` both end at `abc`, the held filling, where the plain
  reading's only filling is the empty text's.
- The run took 3.4 s, GHCi's load included.
