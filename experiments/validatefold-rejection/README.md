# validateFold: does it keep "a rejection is final"?

## Question

A `FillingFold` shows three outputs after the text it has read:

- `fillingSoFar`, the *whole reading*: what all the text read makes,
  `Right filling` or `Left reason`;
- `fillingRejected`: `Just reason` once no further text can make a
  filling;
- `fillingEnded`: `Just (value, handedBack)` once the filling has ended,
  with the text read past its end.

The value and the whole reading differ: the value is what the text
*before* the end makes, the whole reading what *all* the text makes.

One fold law is "a rejection is final": a rejected fold's whole reading
is a `Left`, and it stays rejected. When the inner fold of
`validateFold check` ends with `value` and `check value` fails,
`validateFold` is rejected with the whole reading
`fillingSoFar inner >>= check`. If that inner whole reading is a `Right`
that passes the check while the value fails it, the result is rejected
with a `Right` whole reading, which breaks the law. Does any lawful fold
do that?

**Guess, written down before running:** the library's own folds always
end with a `Left` whole reading, so `validateFold` over them keeps the
law. A lawful fold that a user writes can end with a `Right` whole
reading other than its value, and then the law breaks.

Run on 2026-12-18 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55).

## Method

`counterexamples.ghci` is a GHCi script. It loads the internals of
`Data.HoleyExp.FillingFoldsSpec`, so it reuses the suite's
`prop_foldLaws` (the six fold laws), `genFoldInput`, `genShortText` and
the property's inner folds (`EndingFold`, `endingFoldOf`) without copying
them. It runs:

1. **A bounded search over the library's folds.** It tries every text of
   up to 4 characters over a small alphabet on each of `naturalFold`,
   `integerFold`, `decimalFold`, `realFloatFold @Double`, `clockFold`,
   `charFold`, `keywordFold`, `spanFold`, `listFold ',' naturalFold` and
   two `orFold`s. It lists the texts on which the fold has ended with a
   `Right` whole reading.
2. **Traces** of `spanFold`, `validateFold` and the tests'
   `delimitedFold`.
3. **`bangFold`**, built with the public `foldFilling`. It reads the text
   before the first x; at the x it ends with that text as its value, but
   its whole reading is that text with a `!` added. Then `prop_foldLaws`
   is run, 3000 tests each, on `bangFold`, and on
   `validateFold needsBang bangFold`, where `needsBang` accepts only a
   text ending in `!`.
4. **`atMostThree`**, built with `foldFilling`: any text, with a state
   rejected past 3 characters, and every state's result `Right` of its
   text, a rejected state's too. `prop_foldLaws` is run on it.
5. The inner folds of the property "validateFold over folds clean at
   their end", each reading `ab,ax`.

From the repo root, after `make bt`:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/validatefold-rejection/counterexamples.ghci
```

`logs/run.txt` holds the output from the first heading on, with GHCi's
prompts and the build lines removed.

## Results

1. **The search found no text** on which a library fold ends with a
   `Right` whole reading: every list is empty.
2. **Traces** (whole reading, rejected, ended):

   | Fold | Reads | Outputs |
   |---|---|---|
   | `spanFold` over a, b | `abx` | `Left "unexpected 'x', …"`, `Nothing`, `Just ("ab", "x")` |
   | `validateFold withoutB` of it | `abx` | `Left "unexpected 'x', …"`, `Just "has a b"`, `Nothing` |
   | `delimitedFold forbidNothing "x"` | `axba` | `Left "read past the delimiter"`, `Nothing`, `Just ("a", "xba")` |
   | `validateFold needsBang` of it | `axba` | `Left "read past the delimiter"`, `Just "no bang"`, `Nothing` |

3. **`bangFold` is lawful, and `validateFold` breaks it:**

   | Fold | Reads | Outputs |
   |---|---|---|
   | `bangFold` | `axba` | `Right "a!"`, `Nothing`, `Just ("a", "xba")` |
   | `bangFold` | `a`, `x`, `ba` | `Right "a!"`, `Nothing`, `Just ("a", "xba")` |
   | `validateFold needsBang bangFold` | `axba` | `Right "a!"`, `Just "no bang"`, `Nothing` |

   `prop_foldLaws bangFold` passed 3000 tests.
   `prop_foldLaws (validateFold needsBang bangFold)` failed "a rejection
   is final" on its first test.
4. **`atMostThree` breaks chunking:**

   | Reads | Outputs |
   |---|---|
   | `abcde` | `Right "abcde"`, `Nothing`, `Just ("abc", "de")` |
   | `abcd`, `e` | `Right "abcd"`, `Nothing`, `Just ("abc", "de")` |

   `prop_foldLaws atMostThree` failed within 7 tests.
5. Every inner fold of the property ends on `ab,ax`, with a `Left` whole
   reading: `LettersAB`, `KeywordsAB` and `LettersOrKeyword` with `ab`;
   `BeforeX` and `ListOfLetters` with `ab,a`; `ForbidZBeforeAB` with the
   empty text before its delimiter `ab`.

## Findings

- The guess held. Over the library's folds the search found no ended
  fold with a `Right` whole reading. This is a bounded search, not a
  proof.
- The fold laws don't tie an ended fold's whole reading to its value,
  so `bangFold` is lawful. Under `validateFold` it gives a rejected fold
  with a `Right` whole reading. So "`validateFold` builds a lawful fold
  from every lawful fold" is false.
- `validateFold` keeps the law when the inner fold is also *clean at its
  end*: every time it has ended with a value `v`, its whole reading is a
  `Left` or `Right v`. Then a failing check makes the whole reading a
  `Left`. The suite's property "validateFold over folds clean at their
  end" tests this.
- Not guessed: not every `foldFilling` fold is lawful. When a
  `foldFilling` fold ends, its whole reading is fixed at the result of
  the state the rejecting chunk reached, which depends on where the
  chunks were cut. `atMostThree`, whose rejected states read as `Right`,
  shows it. The library's folds read a rejected state as a `Left`, and
  the search found none of them ending with a `Right` reading.

## Later

`validateFold` was changed after this run. When the check rejects the
value an inner fold has ended with, the fold's whole reading is now the
check's reason, so the second finding no longer holds. On later code the
script's row for `validateFold needsBang bangFold` reading `axba` gives
`Left "no bang"`, and the second `prop_foldLaws` run passes. The suite's
property, renamed "validateFold over folds that can end", now includes a
fold like `bangFold` and no longer asks for folds clean at their end.
`foldFilling` was also changed later, to take a step per character and
to stop at the first rejected state. Given such a step, `atMostThree`'s
machine is lawful, and both readings of `abcde` give `Right "abcd"` (see
`experiments/foldfilling-lawful`). On later code this script doesn't
load, since `foldFilling`'s step type has changed. The suite's
`EndingFold` and `endingFoldOf`, which the script also uses, were later
removed: the property, now "validateFold over any lawful fold", draws its
inner fold from random folds by the text read, delimited folds and
machines, and its check as a random function.
`spanFold` was changed later too, to be built with `foldChunks`. On
2026-12-27 the three `lettersAB` traces were evaluated again, on their
own, with the same fold and pieces and `Test.Helpers`' `observePieces`:
all three give the outputs in `logs/run.txt`. The Rocq example `span_cut`
(`rocq/theories/MachineFolds.v`) proves the same outputs of the Rocq
`spanFold`.
The results above, and `logs/run.txt`, are those of the original run.
