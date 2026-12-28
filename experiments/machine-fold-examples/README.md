# Machine folds: do the Rocq examples agree with the library?

## Question

`rocq/theories/MachineFolds.v` translates the library's `foldChunks`
(`Data.HoleyExp.HExpInternal`) into Rocq, and proves that its fold is
lawful when its step reads in turn and a rejected state stays as it is.
Two machines show that neither condition can be dropped, and their
computations are proved by evaluation in Rocq. Do the same machines,
fed the same pieces, give the same outputs with the library's
`foldChunks`? A disagreement would mean the translation misreads the
library.

The examples cover both of `foldChunks`' ways of ending:

- inside the chunk whose step rejects, at the latest state that makes a
  filling within it (`latestWithin`);
- at the end of an earlier chunk, the last complete state kept
  (`lastComplete`).

`charFold` (in the same module) and `keywordFold`
(`rocq/theories/KeywordFold.v`) are translated too, each as the fold of a
machine that reads a character at a time, and each has a worked example.
The model of `keywordFold` keeps a trie's children in a list of pairs, where
the library has a `Map`, and takes the messages as arguments. Do these
examples agree with the library's folds?

The number folds and `clockFold` (`rocq/theories/NumberFolds.v`) are
translated as well: the machines of `digitsFold` (which `naturalFold`,
`integerFold` and `boundedFold` are), `decimalFold` and `clockFold`, and the
character automaton of `realFloatFold`. The models take the value of the
digits, the limits, the messages and the conversion as arguments. Do their
examples agree too?

`enumFold` is `keywordFold` over the names `show` prints for a type's values.
Rocq proves that it holds its fillings at `Ordering` and `Bool`, for the names
that `shownOrdering` and `shownBool` (`rocq/theories/KeywordFold.v`) give, in
the order the theorems list the values. Are those the names, and the order?

**Guess, written down before running.** All five examples of the chunk
machines agree. So do the five of `charFold` and `keywordFold`, added later,
and the twelve of the number folds and `clockFold`, added after those. The
names are LT, EQ and GT, and False and True, in that order.

First run on 2026-12-27, and again on 2026-12-28, with `charFold` and
`keywordFold`, then with the number folds and `clockFold`, and then with the
names, on an aarch64-darwin machine, with stack's GHC 9.10.3 (lts-24.55).

## Method

`examples.ghci` is a GHCi script. It uses the public API
(`Data.HoleyExp.Text`), the test helpers (`Test.Helpers`, for
`observeFold`), and `foldChunks` from `Data.HoleyExp.HExpInternal`,
imported qualified, since it isn't public. The other folds are public.

| Rocq machine | Step | Rejection |
|---|---|---|
| `chunkBoundaryFold` | the text read, or none once a chunk of more than 3 characters is read | none, with the reason `long` |
| `changingRejectedFold` | keeps each chunk (`keepChunk`) | a text holding a z, with the reason `z` |

Every state makes its text, as a filling.

`dayWords` is `day` = 1, `days` = 2 and `day` = 3: a word that is a prefix of
another, and a repeated word.

| Rocq example | Machine | Pieces |
|---|---|---|
| `chunkBoundary_cut` | `chunkBoundaryFold` | `abcd`; then `ab`, `cd` |
| `changingRejected_cut` | `changingRejectedFold` | `azb`; then `az`, `b`; then `a`, `zb` |
| `char_cut` | `charFold`'s | `a`; then `ab` |
| `keyword_cut` | `keywordFold`'s, over `dayWords` | `da`; then `da`, `yz` |
| | `keywordFold`'s, over no words | none |
| `digits_cut` | `boundedFold`'s, at `Word8` | `256` |
| | `integerFold`'s | `-12`; then `-`, `x` |
| `decimal_cut` | `decimalFold`'s | `-102.5`; then `5.`; then `5.`, `x` |
| `clock_cut` | `clockFold`'s | `1:30:05`; then `1:`; then `1:`, `60` |
| `float_cut` | `realFloatFold`'s, at `Double` | `-1.5e-3`; then `5.`; then `5.`, `x` |

Two Rocq fillings are written differently from the library's. That of
`decimal_cut` is the number without its point, with how many digits follow
the point: `(-1025, 1)` is -1025/10. That of `float_cut` is the number's
text.

The script ends with the names, `map show [minBound .. maxBound]` at both
types.

From the repo root, after `make bt`:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/machine-fold-examples/examples.ghci
```

`logs/run.txt` holds the output from the first heading on, with GHCi's
prompts and the build lines removed. GHCi also warns
`-Wmissing-export-lists` for its own interactive modules (`Ghci1` to
`Ghci3`): the project's warning flags apply to the script's
definitions, and nothing is wrong.

## Results

| Rocq example | Pieces | Rocq's value | Library |
|---|---|---|---|
| `chunkBoundary_cut` | `abcd` | `(inl long, None, Some (abc, d))` | `(Left "long",Nothing,Just ("abc","d"))` |
| | `ab`, `cd` | `(inr abcd, None, None)` | `(Right "abcd",Nothing,Nothing)` |
| `changingRejected_cut` | `azb` | `(inr azb, None, Some (a, zb))` | `(Right "azb",Nothing,Just ("a","zb"))` |
| | `az`, `b` | `(inr az, None, Some (a, zb))` | `(Right "az",Nothing,Just ("a","zb"))` |
| | `a`, `zb` | `(inr azb, None, Some (a, zb))` | `(Right "azb",Nothing,Just ("a","zb"))` |
| `char_cut` | `a` | `(inr a, None, None)` | `(Right 'a',Nothing,Nothing)` |
| | `ab` | `(inl "unexpected 'b', expecting the end", None, Some (a, b))` | `(Left "unexpected 'b', expecting the end",Nothing,Just ('a',"b"))` |
| `keyword_cut` | `da` | `(inl "expecting 'y'", None, None)` | `(Left "expecting 'y'",Nothing,Nothing)` |
| | `da`, `yz` | `(inl "unexpected 'z', expecting 's' or the end", None, Some (1, z))` | `(Left "unexpected 'z', expecting 's' or the end",Nothing,Just (1,"z"))` |
| | none, with no words | `(inl "no words to read", Some "no words to read", None)` | `(Left "no words to read",Just "no words to read",Nothing)` |
| `digits_cut` | `256`, at `Word8` | `(inl "out of range for Word8", None, Some (25, 6))` | `(Left "out of range for Word8",Nothing,Just (25,"6"))` |
| | `-12` | `(inr -12, None, None)` | `(Right (-12),Nothing,Nothing)` |
| | `-`, `x` | `(inl "unexpected 'x', expecting a digit", Some "unexpected 'x', expecting a digit", None)` | `(Left "unexpected 'x', expecting a digit",Just "unexpected 'x', expecting a digit",Nothing)` |
| `decimal_cut` | `-102.5` | `(inr (-1025, 1), None, None)` | `(Right ((-205) % 2),Nothing,Nothing)` |
| | `5.` | `(inl "expecting a digit", None, None)` | `(Left "expecting a digit",Nothing,Nothing)` |
| | `5.`, `x` | `(inl "unexpected 'x', expecting a digit", None, Some ((5, 0), .x))` | `(Left "unexpected 'x', expecting a digit",Nothing,Just (5 % 1,".x"))` |
| `clock_cut` | `1:30:05` | `(inr 5405, None, None)` | `(Right 5405,Nothing,Nothing)` |
| | `1:` | `(inl "expecting a digit from 0 to 5", None, None)` | `(Left "expecting a digit from 0 to 5",Nothing,Nothing)` |
| | `1:`, `60` | `(inl "unexpected '6', expecting a digit from 0 to 5", None, Some (1, :60))` | `(Left "unexpected '6', expecting a digit from 0 to 5",Nothing,Just (1,":60"))` |
| `float_cut` | `-1.5e-3` | `(inr -1.5e-3, None, None)` | `(Right (-1.5e-3),Nothing,Nothing)` |
| | `5.` | `(inl "expecting a digit", None, None)` | `(Left "expecting a digit",Nothing,Nothing)` |
| | `5.`, `x` | `(inl "unexpected 'x', expecting a digit", None, Some (5, .x))` | `(Left "unexpected 'x', expecting a digit",Nothing,Just (5.0,".x"))` |

| Type | Rocq's names, in order | Library |
|---|---|---|
| `Ordering` | LT, EQ, GT | `["LT","EQ","GT"]` |
| `Bool` | False, True | `["False","True"]` |

## Findings

- All twenty-two examples agree with the library, and so do the names. The
  guess held.
- `decimalFold`, `clockFold` and `realFloatFold` gave the same outputs before
  and after their step became one shared function.
- Each chunk machine breaks the first law: reading in pieces changes the
  outputs (`abcd` ends whole but reads on in two pieces; `azb` and
  `az`, `b` end alike but with different whole readings).
- Read whole, `azb` ends inside its one chunk, found by `latestWithin`;
  read as `a` and `zb`, it ends at the end of `a`, the last complete
  state kept, with the same end.
- The first run named a step argument `chunk`, which shadows the
  library's `chunk` (`-Wname-shadowing`); it is `newChunk` now, with the
  same output.
- `keywordFold` ends with 1 and not 3: the first `day` counts.
- At `5.` and at `1:`, `decimalFold`, `realFloatFold` and `clockFold` show
  a reason after a filling, neither rejected nor ended: they don't hold
  their fillings.
- The first three runs took 3.5 s, 2.7 s and 2.5 s, GHCi's load included.
