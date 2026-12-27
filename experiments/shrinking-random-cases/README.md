# Shrinking the cases that carry random functions

## Question

Many properties draw random functions: a fold for each hole, a check, a
map. Their failing cases used to print as drawn, since `forAllShow` never
shrinks. They now run through `forAllShrinkShow`, which shrinks the schema,
the fillings and the input, and keeps the random functions as drawn.

- How much smaller is the case a failure prints?
- How long does shrinking take, when a property checks every split of its
  input on each candidate?

**Guess, written down before measuring.** Cases get several times smaller.
Time was the open question: a property may check up to 131,072 splits of
one input, and shrinking checks them for each candidate that passes.

Run on 2026-12-27 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), QuickCheck 2.15.0.1 and hspec 2.11.17.

## Method

`measure.py` copies the working tree to an empty folder, and plants one bug
at a time in the copy's library:

- `listFold` hands back one character too few when it ends after 3 or more
  items;
- a literal read in pieces skips a character once 3 are read;
- a filling read in 3 or more pieces loses the first character its fold
  hands back.

It then runs properties that catch the bug with seeds 1 to 10, once with
`--qc-max-shrinks=0` and once with shrinking. For each failure it takes the
characters hspec prints for the case, and hspec's time for the run. The
characters include the names of a record's fields and the tables of the
folds, which don't shrink away.

From the repo root:

```sh
python3 experiments/shrinking-random-cases/measure.py <empty folder>
```

`logs/run.txt` holds the output.

## Results

Every run failed, as it should. Characters shown, over the ten seeds:

| Bug | Property | Median, without → with | Largest, without → with | Longest run with shrinking |
|---|---|---|---|---|
| `listFold` | the fold laws of `listFold` | 332 → 160 | 15,627 → 1,030 | 3.7 s |
| literal | a delimited schema matches | 332 → 114 | 717 → 133 | 0.1 s |
| literal | the matcher recovers fillings | 408 → 141 | 512 → 153 | 0.3 s |
| literal | `ambiguousHoles` agrees with the matcher | 437 → 266 | 741 → 337 | 0.5 s |
| literal | a rejecting fold fails the match | 620 → 515 | 794 → 587 | 2.5 s |
| filling | an empty hole read in pieces | 770 → 410 | 1,287 → 721 | 0.5 s |
| filling | the matcher recovers fillings | 384 → 203 | 1,114 → 292 | 2.1 s |
| filling | a rejecting fold fails the match | 687 → 468 | 1,499 → 528 | 2.1 s |

The smallest cases name the bug almost by themselves. For the literal bug,
"the matcher recovers fillings" shrinks to the schema `aaaa` read as the
pieces `a`, `a`, `a`, `a`. For the filling bug it shrinks to `a$1()aa`,
with the empty filling, read as `a`, `a`, `a`.

## Conclusions

- The largest cases shrink most, from 1.4 to 15 times. The median case is
  1.2 to 2.9 times shorter, field names and tables included.
- Shrinking took under 4 seconds in every run, so no limit on it is needed.

## Limits

- These bugs fail on small inputs, so most cases were small to begin with. A
  bug that needs a long input keeps more of its case, and takes longer to
  shrink.
- Whether each shrinker stays inside its property's domain is not measured
  here. The test suite checks that, in its "shrinking" groups.
- "listFold keeps its fillings when its item fold holds them" was tried with
  the first bug and left out: one run without shrinking had not ended after
  80 seconds. The cause was not looked into.
