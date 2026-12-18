# The matcher as a function: do the Rocq examples agree with the library?

## Question

`rocq/theories/MatcherFunction.v` translates the library's incremental
matcher, `matchIncrementalWith`, into Rocq as a function, clause for
clause. Its worked examples are proved by evaluation in Rocq. Do the
same inputs give the same results in the library? A disagreement would
mean the translation misreads the library.

The examples also bear on a claim about the matcher's `lit`, which
matches a literal: is a literal read in pieces read as it is read whole?

**Guess, written down before running.** All five examples agree. On the
second question: reading `lit`'s code, the guess is that it holds where
the literal is read and where the input stops inside it, but not where
the input breaks the literal. There, the match fails at the piece that
breaks it, with only that piece unread and only the rest of the literal
wanted, while read whole it fails with all of the input unread and all
of the literal wanted.

Run on 2026-12-18 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55).

## Method

`examples.ghci` is a GHCi script. It uses only the public API
(`Data.HoleyExp.Text`) and the tests' `delimitedFold` (`Test.Helpers`).
It matches the schema `ab$1().$2(y)` (Rocq's `exampleSchema`), reading
each empty hole with the delimited fold that ends at `.` and forbids
nothing (Rocq's `dotFold`). It prints the result of each input:

| Rocq example | Input |
|---|---|
| `whole_input_done` | `abx.y` |
| `pieces_done` | `a`, then `bx`, then `.y` |
| `partial_in_a_hole` | `abx` |
| `whole_input_fails` | `ax` |
| `pieces_fail_later` | `a`, then `x` |

From the repo root:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/matcher-function-examples/examples.ghci
```

`logs/run.txt` holds the output from the first heading on, with GHCi's
prompts and the build lines removed.

## Results

| Rocq example | Rocq's value | Library |
|---|---|---|
| `whole_input_done` | `Done []`; schema view's props: hole 1 is `x`, hole 2 is `y` | `IncDone "ab$1(x).$2(y)" ""` |
| `pieces_done` | `Done []` | `IncDone "ab$1(x).$2(y)" ""` |
| `partial_in_a_hole` | `Partial`; prefix view's props: hole 1 is `x` | `IncPartial "ab$1(x).$2(y)" "ab$1(x)"` |
| `whole_input_fails` | `Failed "ax" (ExpectedLiteral "ab")` | `IncFail "ab$1().$2(y)" "" "ax" "expected \"ab\""` |
| `pieces_fail_later` | `Failed "x" (ExpectedLiteral "b")`; prefix view `a` | `IncFail "ab$1().$2(y)" "a" "x" "expected \"b\""` |

## Findings

- All five examples agree with the library.
- The guess on `lit` held. `ax` read whole fails with `ax` unread,
  wanting `ab`, and the prefix view empty. Read as `a` then `x`, it fails
  with only `x` unread, wanting only `b`, and the prefix view `a`. So a
  literal read in pieces is read as it is read whole only where it is
  read or the input stops inside it. The metatheory's lemma "a literal
  read in pieces" states the three cases. The Rocq proofs are
  `lit_pieces_read`, `lit_pieces_partial` and `lit_pieces_failed`, and
  the suite's property is "a literal read in pieces".
