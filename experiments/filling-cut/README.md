# Delimited fillings: retry or cut?

## Question

Many matcher properties (`HExpSpec`) need fillings that end where their
hole's delimiter starts: the first occurrence of the delimiter `d` in
the filling followed by `d` starts right after the filling. The
generator `genFillingEndingAt` used to draw candidates with
`suchThatMaybe` and, when none fitted, fall back to the empty filling.
`genBracketFilling` instead drew one candidate and cut it before the
first occurrence of `d` in the candidate followed by `d`.

How often does the fallback fire? If both generators cut instead, does
what they produce change? And does the property written for the cut,
"a cut filling ends where its delimiter starts"
(`prop_cutEndsAtDelimiter`), catch a wrong cut?

**Guesses, written down before running.**

1. The fallback fires rarely, since most candidates already fit.
2. The cut leaves the covers of "genFilledInput is non-trivial" about
   where they are, with slightly shorter fillings.

Run on 2026-12-23 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), QuickCheck 2.15.0.1, on top of commit `b465837`.

## Method

Both scripts load the internals of `Data.HoleyExp.HExpSpec`, and copy
what they compare, so that they measure the same thing whatever the
spec holds.

- `measure.ghci` draws 10 cases of `genFilledInput`'s shape at each size
  from 0 to 99, as a 1000-test run draws them. For each empty hole it
  draws the old way (`suchThatMaybe`, `Nothing` when it gives up) and
  the cut way (`cutBefore`), from the same candidate generator. It
  prints the fallback rate, the share of cut draws that end where their
  delimiter starts, and, for each way, the four covers of
  "genFilledInput is non-trivial", the share of empty fillings and the
  mean filling length.
- `mutants.ghci` runs the check of `prop_cutEndsAtDelimiter`, over a
  copy of its generator `genCutCase`, with the cut replaced: by the
  spec's cut (the control), by a cut of the text alone (the delimiter
  not appended), by no cut, and by a cut with no guard for the empty
  delimiter, where `breakOn` throws. Each runs three times, at 1000
  tests. The spec itself is not mutated: the project never mutates its
  specs.

From the repo root:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/filling-cut/measure.ghci
stack ghci holeyexp:test:holey-expression-test \
  < experiments/filling-cut/mutants.ghci
```

`logs/measure.txt` and `logs/mutants.txt` hold each script's results,
with GHCi's prompts and build lines removed.

## Results

Over 12,638 holes:

| | Old (`suchThatMaybe`) | Cut |
|---|---|---|
| falls back to the empty filling | 0.008% (1 hole) | never |
| ends where its delimiter starts | (by the filter) | 100% |
| 2+ empty holes | 83.0% | 83.0% |
| a long filling (4+ characters) | 87.6% | 86.6% |
| a filling holds a delimiter start | 80.3% | 80.9% |
| a filling ends in part of a delimiter | 73.1% | 73.2% |
| empty fillings, of holes | 1.40% | 1.65% |
| mean filling length | 35.7 | 35.2 |

A first run, while planning, gave 0.008% (1 of 12,521), and the same
covers within a point.

Mutants, three runs each at 1000 tests:

| Cut | Result |
|---|---|
| control (the spec's cut) | passed 3/3 |
| the text alone | caught 3/3, after 5–33 tests |
| no cut | caught 3/3, after 6–25 tests |
| no guard for the empty delimiter | caught 3/3, after 2 tests |

1. **Guess 1 holds.** The fallback fired once in about 12,600 holes.
2. **Guess 2 holds.** Every cover moves by at most a point, and fillings
   are half a character shorter on average.
3. The property catches each wrong cut. A cut of the text alone fails
   only when the delimiter's first occurrence starts in the text and
   ends in the delimiter appended, which needs a delimiter that
   overlaps itself (`aa`, `aba`); the property's generator draws half
   its delimiters over `ab` for that, and covers the case.

## What changed

`genFillingEndingAt` and `genBracketFilling` both draw through
`genEndingBefore`, the one cut. The generator never gives up and makes
one draw instead of up to n + 1 at size n. The metatheory states the
cut as `lem:cut-before-delimiter`, tested by `prop_cutEndsAtDelimiter`
and four unit tests.
