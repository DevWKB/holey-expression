# Fold combinators: do the Rocq examples agree with the library?

## Question

The Rocq model translates the library's fold combinators
(`Data.HoleyExp.FillingFolds`), and proves that they keep the fold laws.
Its worked examples are proved by evaluation in Rocq. Do the same folds,
fed the same pieces, give the same outputs with the library? A
disagreement would mean the translation misreads the library.

So far the examples are those of `orFold` and `eitherFold`
(`rocq/theories/OrFold.v`). They cover:

- an end of the right fold whose value is settled to the left fold's
  filling at the same text;
- an end of the right fold that keeps its own value, since the left fold
  shows a reason there, and that is picked over the left fold's end as
  the longer reading;
- a rejected side whose reason changes as more is read.

**Guess, written down before running.** All three examples agree.

Run on 2026-12-27 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55).

## Method

`examples.ghci` is a GHCi script. It uses the public API
(`Data.HoleyExp.Text`) and the test helpers (`Test.Helpers`):
`delimitedFold`, `textReadOutputs`, `foldByTextRead`, and
`observePieces`, which gives what a fold shows after each piece.

| Rocq example | Combinator | Left side | Right side |
|---|---|---|---|
| `right_end_settled` | `eitherFold` | any text with no z | a run of a's and b's |
| `right_end_own_value` | `eitherFold` | a run of a's | a run of a's and b's |
| `rejected_side_read_on` | `orFold` | a lawful fold that rejects at `abc` with `later`, and at `abcd` with `first` | `rejectedFold "no"` |

From the repo root, after `make bt`:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/combinator-fold-examples/examples.ghci
```

`logs/run.txt` holds the output from the first heading on, with GHCi's
prompts removed: one line after each piece. GHCi also warns
`-Wmissing-export-lists` for its own interactive module (`Ghci1`): the
project's warning flags apply to the script's definitions, and nothing is
wrong.

## Results

Each row is what the fold shows after its last piece: its rejection and
its end. The whole readings agree too; they are in the log.

| Rocq example | Pieces | Rocq's value | Library |
|---|---|---|---|
| `right_end_settled` | `abz` | `None, Some (inl ab, z)` | `Nothing,Just (Left "ab","z")` |
| | `ab`, `zy` | `None, Some (inl ab, zy)` | `Nothing,Just (Left "ab","zy")` |
| `right_end_own_value` | `aabx` | `None, Some (inr aab, x)` | `Nothing,Just (Right "aab","x")` |
| | `aa`, `bx` | `None, Some (inr aab, x)` | `Nothing,Just (Right "aab","x")` |
| `rejected_side_read_on` | `abc` | `Some (later; no), None` | `Just "later; no",Nothing` |
| | `abc`, `d` | `Some (first; no), None` | `Just "first; no",Nothing` |
| | `abcd` | `Some (first; no), None` | `Just "first; no",Nothing` |

## Findings

- All three examples agree with the library. The guess held.
- In `right_end_settled`, the end is the right fold's, but its value is
  the left fold's filling `ab`. The cut at `ab` puts the end's text one
  chunk back, so the left fold's kept past is read again.
- In `rejected_side_read_on`, a reason kept from the rejection would be
  `later; no` when the text is cut after `abc`, and `first; no` read
  whole. Reading the rejected side on gives `first; no` both ways.
- The run took 2.3 s, GHCi's load included.
