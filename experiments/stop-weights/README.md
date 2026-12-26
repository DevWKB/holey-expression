# How should a random lawful fold's stop weights be drawn?

## Question

Two covers settled only well past the 1000-test floor, because their
measured rates sat close to their minimums:

- "a random lawful fold" (`FillingFoldsSpec`): "more than 20 characters
  read before the stop", minimum 0.18%;
- "orFold and eitherFold over any lawful folds": "a side rejected, with a
  reason other than its first", minimum 2.2%.

Both cases come from `RandomLawfulFold` (`Test.Helpers`). Its stop is a
random function of the text read, and each value used to be drawn on its
own: reading on 8 times in 10, rejecting once, ending once. So every
prefix stopped with chance about 1/5, independently of the others. Which
way of drawing the weights, once for each fold, makes both cases common,
without shrinking the domain?

**Guess, written down before running.** Drawing three weights for each
fold, each on its own and log-uniform up to the size, would raise both
rates: some folds would read on far, and some would reject again and
again.

Run on 2026-12-26 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), on top of commit `b882f32`, with the change to
`Test.Helpers` and `Test.QuickCheckHelpers` that adds
`genRandomFunction`.

## Method

`run.ghci` runs both properties (`prop_lawfulFoldLaws`,
`prop_orFoldLaws`) at the suite's floor of 1000 tests, with their own
`checkCoverage` and covers. It runs them under seven ways of drawing a
fold's stop weights, three times each, and prints each run's coverage,
its test count and its time. The random folds come from
`genFoldWithWeights`: the weights for reading on, rejecting and ending are
drawn once for the fold, and then the stop at each text is drawn from
them. The orFold cases are drawn as `genOrCase` draws them, with random
folds from the same scheme. "A weight" is `atRandomSize getSize`: from 0
up to the size, of random binary magnitude. "Weight + 1" is that plus 1.

Every scheme keeps the general weights (8, 1, 1) for part of the folds:

1. half the time, three weights + 1, each drawn on its own;
2. half the time, a stop chance and a split drawn apart: reading on a
   drawn weight + 1 times the two stop weights + 1 together;
3. a third each: general, 1 and 2;
4. a third each: general, 1, and reading on a weight + 1 against 1 and 1;
5. half the time, reading on a weight + 1 against 1 and 1;
6. half the time, reading on a weight (which may be 0) against 1 and 1.

The modules are interpreted (`-fbyte-code`), so that the spec's internals
are in scope. Times compare only within this run: compiled, the
properties run several times faster. The log is in `logs/run.log`. The
repository path is shown as `<repo>`, and the home folder as `~`.

## Results

Tests to settle, then the rate of the guarded case, for each of the three
runs:

| scheme | lawful fold: tests | lawful fold: stops late (0.18) | orFold: tests | orFold: reason moved (2.2) |
|---|---|---|---|---|
| HEAD (general only) | 12800, 6400, 25600 | 0.42, 0.52, 0.43 | 12800, 6400, 6400 | 3.06, 3.11, 3.05 |
| 1. each drawn | 6400, 25600, 25600 | 0.50, 0.43, 0.34 | 1000 ×3 | 7.9, 9.8, 8.3 |
| 2. scaled chance | 1000, 1000, 1600 | 2.4, 2.3, 2.69 | 6400 ×3 | 3.25, 3.19, 3.33 |
| 3. a third each: 1 and 2 | 1000 ×3 | 1.7, 1.8, 1.8 | 1000, 1600, 1600 | 7.2, 7.81, 7.69 |
| 4. a third each: 1 and reading on + 1 | 1600, 1600, 3200 | 1.50, 1.12, 1.31 | 1600, 1000, 1000 | 8.44, 7.6, 7.2 |
| 5. half reading on + 1 | 1000 ×3 | 1.5, 1.7, 3.0 | 1600, 3200, 1600 | 4.44, 3.78, 4.38 |
| 6. half reading on (may be 0) | 1000 ×3 | 1.2, 3.0, 1.8 | 1000, 1600, 1000 | 4.8, 4.56, 5.7 |

Times for both properties together, per run: HEAD 45.6–108.5 s;
scheme 6 7.1–9.9 s.

## Conclusion

The guess was half wrong. Weights drawn each on its own (scheme 1) give
mostly high stop chances. They fix the orFold cover, since those folds
reject again and again, but a fold rarely reads far: that needs the
reading-on weight to dwarf both stop weights together, and independent
draws seldom do that. A drawn stop chance (scheme 2) gives the folds that
read far, but few that reject twice.

A single reading-on weight, drawn from 0 up to the size against 1 for
rejecting and 1 for ending, beside the general 8 (scheme 6), reaches both
cases: a weight of 0 or near it gives folds that stop at every text and
reject with new reasons, and a large weight gives folds that read far.
Both properties settle in 1000–1600 tests, where HEAD needed
6400–25600. Scheme 3 is as fast, but it multiplies two drawn weights,
which would overflow a 32-bit `Int` (wasm32) past a size of about 2^15;
scheme 4 needs a type for the kinds of stop and three branches. The tests
use scheme 6. No weight is negative, and rejecting and ending always have
weight 1, so `frequency` always has a positive total.
