# Chunk machines: do the Rocq examples agree with the library?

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

**Guess, written down before running.** All five examples agree.

Run on 2026-12-27 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55).

## Method

`examples.ghci` is a GHCi script. It uses the public API
(`Data.HoleyExp.Text`), the test helpers (`Test.Helpers`, for
`observeFold`), and `foldChunks` from `Data.HoleyExp.HExpInternal`,
imported qualified, since it isn't public.

| Rocq machine | Step | Rejection |
|---|---|---|
| `chunkBoundaryFold` | the text read, or none once a chunk of more than 3 characters is read | none, with the reason `long` |
| `changingRejectedFold` | keeps each chunk (`keepChunk`) | a text holding a z, with the reason `z` |

Every state makes its text, as a filling.

| Rocq example | Machine | Pieces |
|---|---|---|
| `chunkBoundary_cut` | `chunkBoundaryFold` | `abcd`; then `ab`, `cd` |
| `changingRejected_cut` | `changingRejectedFold` | `azb`; then `az`, `b`; then `a`, `zb` |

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

## Findings

- All five examples agree with the library. The guess held.
- Each machine breaks the first law: reading in pieces changes the
  outputs (`abcd` ends whole but reads on in two pieces; `azb` and
  `az`, `b` end alike but with different whole readings).
- Read whole, `azb` ends inside its one chunk, found by `latestWithin`;
  read as `a` and `zb`, it ends at the end of `a`, the last complete
  state kept, with the same end.
- The first run named a step argument `chunk`, which shadows the
  library's `chunk` (`-Wname-shadowing`); it is `newChunk` now, with the
  same output.
- The run took 3.5 s, GHCi's load included.
