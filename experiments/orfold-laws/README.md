# orFold: does it keep the fold laws over any lawful folds?

## Question

A `FillingFold` shows three outputs after the text it has read: its
*whole reading* (`fillingSoFar`, what all the text read makes), its
rejection (`fillingRejected`) and its end (`fillingEnded`: the value and
the text read past the end). Two of the fold laws:

- **chunking doesn't matter** (law 1): reading a text in pieces shows
  what reading it whole shows;
- **where it ends** (law 6): an ended fold's value is the whole reading
  of the text before its end.

`orFold left right` reads both folds. Before this experiment, once a side
rejected, `orFold` stopped reading it and kept the reason it had then.
Does `orFold` keep these two laws over every lawful pair of folds?

**Guess, written down before running (by reading the code):**

1. Law 1 breaks for a left fold whose reason changes after it rejects:
   the reason is kept from the chunk where the side rejected, so it
   depends on where the input is cut.
2. Law 6 breaks with library folds only:
   `eitherFold (validateFold atMost100 naturalFold) (keywordFold
   [("10", ())])`. Reading `1000,`, the left fold shows the filling 10
   at `10` and rejects once `naturalFold` ends at 1000; the keyword
   fold ends at `10`. So `orFold` ends with the keyword's value, though
   its whole reading of `10` was the left fold's filling.

Run on 2026-12-24 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55): once on the code before the fix, once after.

## Method

`run.ghci` is a GHCi script. It imports the public API, the test
helpers (for `observeFold`) and, qualified, the internal module (for the
`FillingFold` constructor). It runs:

1. **Law 6:** the `eitherFold` above. It prints its end after reading
   `1000,` whole, and `runFold` of `10`, the text before that end.
2. **Law 1:** `zReasonFold`, a lawful fold whose whole reading is the
   text read, until that text holds a z; from then on it is rejected,
   with the text read as its reason. `orFold zReasonFold naturalFold`
   reads `z` then `a`, and `za` whole; the script prints the three
   outputs of each.

From the repo root, after `make bt`:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/orfold-laws/run.ghci
```

`logs/before-fix.txt` and `logs/after-fix.txt` hold the output from the
first heading on, with GHCi's prompts and the build lines removed.

## Results

| Case | Before the fix | After the fix |
|---|---|---|
| `eitherFold …` end after `1000,` | `Just (Right (), "00,")` | the same |
| `runFold` of `10` | `Right (Left 10)` | the same |
| `orFold zReasonFold …`, `z` then `a` | reason `z; unexpected 'z', expecting a digit` | reason `za; …` |
| the same, `za` whole | reason `za; unexpected 'z', expecting a digit` | reason `za; …` |

## Findings

- Both guesses held.
- **Law 1** broke: the two readings of `za` gave two reasons. `orFold`
  now reads a rejected side on, so its reason follows that side's fold.
  After the fix both readings give `za; …`.
- **Law 6** breaks with library folds only, and the fix doesn't change
  it. The end's value is `Right ()`, the right fold's, but the whole
  reading of `10` is `Right (Left 10)`, the left fold's. Avoiding it
  needs the left fold as it was at the right fold's end point, which can
  lie chunks back. The metatheory (`lem:or-fold-lawful`) claims `orFold`
  lawful only when the left fold *keeps its fillings*: once it shows a
  filling, it never rejects, nor ends before that filling's text.
  `validateFold` doesn't keep its fillings, as this case shows.
