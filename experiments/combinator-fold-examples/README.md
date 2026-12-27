# Fold combinators: do the Rocq examples agree with the library?

## Question

The Rocq model translates the library's fold combinators
(`Data.HoleyExp.FillingFolds`), and proves that they keep the fold laws.
Its worked examples are proved by evaluation in Rocq. Do the same folds,
fed the same pieces, give the same outputs with the library? A
disagreement would mean the translation misreads the library.

The examples of `orFold` and `eitherFold` (`rocq/theories/OrFold.v`)
cover:

- an end of the right fold whose value is settled to the left fold's
  filling at the same text;
- an end of the right fold that keeps its own value, since the left fold
  shows a reason there, and that is picked over the left fold's end as
  the longer reading;
- a rejected side whose reason changes as more is read.

Those of `validateFold` (`rocq/theories/ValidateFold.v`) cover:

- an end whose value the check rejects, though it accepts the inner whole
  reading, and a filling the check rejects while the fold reads on;
- an end whose value the check accepts, with a whole reading that changes
  as more is read;
- a rejection of the inner fold.

Those of `pairFold` (`rocq/theories/PairFold.v`) cover:

- a first part that ends before the separator, whose reason changes as
  the separator and more are read;
- a second part that reads a second separator, and ends there;
- a first part that is no filling when the separator comes.

Those of `listFold` (`rocq/theories/ListFold.v`) cover:

- an item that ends before its separator, with a whole reading that
  changes as the separator and more are read;
- an item after a separator that is no filling when the next one comes;
- an item after a separator that its fold rejects.

**Guess, written down before running.** All twelve examples agree.

Run on 2026-12-27 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), four times: the examples of `orFold` and `eitherFold`, then
with those of `validateFold` added, then with those of `pairFold`, and
then with those of `listFold`.

## Method

`examples.ghci` is a GHCi script. It uses the public API
(`Data.HoleyExp.Text`) and the test helpers (`Test.Helpers`):
`delimitedFold`, `lawfulFoldOf`, and `observePieces`, which gives what a
fold shows after each piece. `lawfulFoldOf` takes `RandomFunction`s,
whose constructor isn't exported, so the script loads all of
`Test.QuickCheckHelpers`' top-level names.

| Rocq example | Combinator | Left side | Right side |
|---|---|---|---|
| `right_end_settled` | `eitherFold` | any text with no z | a run of a's and b's |
| `right_end_own_value` | `eitherFold` | a run of a's | a run of a's and b's |
| `rejected_side_read_on` | `orFold` | a lawful fold that rejects at `abc` with `later`, and at `abcd` with `first` | `rejectedFold "no"` |

| Rocq example | Check of `validateFold` | Inner fold |
|---|---|---|
| `check_rejects_end` | more than 2 characters, or `short` | a lawful fold that reads a text of even length as itself and, having read `abcd`, ends at `ab` |
| `checked_reading_moves` | the text's length | the same |
| `inner_rejection_passed_on` | more than 2 characters, or `short` | a run of a's and b's |

| Rocq example | First part of `pairFold ';'` | Second part |
|---|---|---|
| `first_ends_early` | the lawful fold of `check_rejects_end` | a run of a's and b's |
| `second_reads_separator` | a run of a's and b's | the same |
| `first_no_filling_at_separator` | the lawful fold of `check_rejects_end` | a run of a's and b's |

| Rocq example | Item fold of `listFold ';'` |
|---|---|
| `item_ends_early` | the lawful fold of `check_rejects_end` |
| `item_no_filling_at_separator` | the same |
| `later_item_rejected` | a run of a's and b's |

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
| `check_rejects_end` | `ab` | `None, None` | `Nothing,Nothing` |
| | `abcd` | `Some short, None` | `Just "short",Nothing` |
| | `abcd`, `ef` | `Some short, None` | `Just "short",Nothing` |
| `checked_reading_moves` | `abcd` | `None, Some (2, cd)` | `Nothing,Just (2,"cd")` |
| | `abcd`, `ef` | `None, Some (2, cdef)` | `Nothing,Just (2,"cdef")` |
| | `abcdef` | `None, Some (2, cdef)` | `Nothing,Just (2,"cdef")` |
| `inner_rejection_passed_on` | `xa` | `Some (unexpected 'x', expecting a or b), None` | `Just "unexpected 'x', expecting a or b",Nothing` |
| `first_ends_early` | `abcd` | `Some (expecting ';'), None` | `Just "expecting ';'",Nothing` |
| | `abcd`, `;` | `Some odd, None` | `Just "odd",Nothing` |
| | `abcd`, `;`, `b` | `Some (expecting ';'), None` | `Just "expecting ';'",Nothing` |
| | `abcd;b` | `Some (expecting ';'), None` | `Just "expecting ';'",Nothing` |
| `second_reads_separator` | `ab` | `None, None` | `Nothing,Nothing` |
| | `ab`, `;a` | `None, None` | `Nothing,Nothing` |
| | `ab`, `;a`, `;` | `None, Some ((ab, a), ;)` | `Nothing,Just (("ab","a"),";")` |
| `first_no_filling_at_separator` | `a` | `None, None` | `Nothing,Nothing` |
| | `a`, `;` | `Some odd, None` | `Just "odd",Nothing` |
| | `a`, `;`, `b` | `Some odd, None` | `Just "odd",Nothing` |
| `item_ends_early` | `ab;abcd` | `None, Some ([ab, ab], cd)` | `Nothing,Just (["ab","ab"],"cd")` |
| | `ab;abcd`, `;` | `None, Some ([ab, ab], cd;)` | `Nothing,Just (["ab","ab"],"cd;")` |
| | `ab;abcd`, `;`, `b` | `None, Some ([ab, ab], cd;b)` | `Nothing,Just (["ab","ab"],"cd;b")` |
| | `ab;abcd;b` | `None, Some ([ab, ab], cd;b)` | `Nothing,Just (["ab","ab"],"cd;b")` |
| `item_no_filling_at_separator` | `ab;a` | `None, None` | `Nothing,Nothing` |
| | `ab;a`, `;b` | `None, Some ([ab], ;a;b)` | `Nothing,Just (["ab"],";a;b")` |
| | `ab;a`, `;b`, `c` | `None, Some ([ab], ;a;bc)` | `Nothing,Just (["ab"],";a;bc")` |
| `later_item_rejected` | `ab;b` | `None, None` | `Nothing,Nothing` |
| | `ab;b`, `;xa` | `None, Some ([ab, b], ;xa)` | `Nothing,Just (["ab","b"],";xa")` |
| | `ab;b`, `;xa`, `;b` | `None, Some ([ab, b], ;xa;b)` | `Nothing,Just (["ab","b"],";xa;b")` |

## Findings

- All twelve examples agree with the library. The guess held. The outputs
  of the earlier examples didn't change between the runs.
- In `right_end_settled`, the end is the right fold's, but its value is
  the left fold's filling `ab`. The cut at `ab` puts the end's text one
  chunk back, so the left fold's kept past is read again.
- In `rejected_side_read_on`, a reason kept from the rejection would be
  `later; no` when the text is cut after `abc`, and `first; no` read
  whole. Reading the rejected side on gives `first; no` both ways.
- In `check_rejects_end`, the inner fold's whole reading of `abcd` is
  `abcd`, which the check accepts. The fold shows `short` all the same,
  since its end's value `ab` fails the check.
- In `checked_reading_moves`, the whole reading is 4 after `abcd` and 6
  after `ef` more, as it is for `abcdef` read whole. A reading kept from
  the end would stay 4 when the text is cut there.
- In `first_ends_early`, the first part ended at `ab`, so the pair is
  rejected at `abcd`. Its reason follows the first fold's whole reading,
  `odd` after `;` and a filling again after `b`. A reason kept from the
  end would differ from the one after `abcd;` read whole.
- In `second_reads_separator`, only the first separator splits. The
  second part reads the next one, and ends there.
- In `item_ends_early`, the second item ended at `ab`, so the list hands
  back `cd`. Its whole reading follows the item's fold: a filling, `odd`
  after `;`, and a filling again after `b`, as read whole.
- In `item_no_filling_at_separator`, the reason `odd` is that of the item
  `a` at the separator, and stays when `b` and `c` are read.
- The run took 2.5 s, GHCi's load included.
