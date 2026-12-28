# The cost of one shared step for three folds

## Question

`decimalFold`, `clockFold` and `realFloatFold` each wrote out the same step:
a rejected state stays; any other advances on the character, or is rejected
with a message. Now they share it, as `advanceOrReject`, which takes the
fold's own functions as arguments. If GHC doesn't inline it, every character
costs calls through those arguments, and a `Maybe`. Is reading a character
slower than it was, or does it allocate more?

**Guess, written down before measuring:** no difference beyond the spread
between runs for `realFloatFold`, whose step is in a local function. For the
other two, slower by up to a fifth without an `INLINE` pragma, and no
difference with one.

Run on 2026-12-28 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55, text 2.1.3).

## Method

`StepCost.hs` reads each text with one of the folds, in one chunk, and asks
only whether the fold has stopped. No filling is looked at, so the time is
that of the steps. The texts are built and forced first. There are two shapes:

| Shape | Texts |
|---|---|
| `short` | 500 000 different ones of 12 or 13 characters, such as `-100000.12345`, `100000:30:59` and `-100000.25e-3` |
| `long` | one of 20 000 000 zeros |

It prints the time (`getMonotonicTime`) and the bytes allocated
(`getAllocationCounter`) of each run. It is compiled with
`-fno-full-laziness`: without that, GHC shared one count between the runs, and
every run after the first took no time.

From the repo root, after `make b`:

```sh
libraryId=$(stack exec -- ghc-pkg field holeyexp id --simple-output \
  | grep -v quickcheck | head -1)
stack exec -- ghc -O1 -rtsopts -package-id "$libraryId" -package text \
  -outputdir <build folder> -o <build folder>/StepCost \
  experiments/advance-or-reject-cost/StepCost.hs
sh experiments/advance-or-reject-cost/measure.sh <build folder>/StepCost
```

The "before" program was linked with the library as it was before the change.
The two programs ran in turn, three times each, with 7 runs of each case every
time. The logs are `logs/before.txt` and `logs/after.txt`.

## Results

The median time of 21 runs, with the fastest and slowest, in milliseconds.

| Case | Before | After | Bytes allocated, before and after |
|---|---|---|---|
| `decimalFold`, short | 45.0 (43.8 to 47.9) | 45.1 (44.4 to 46.4) | 568 000 048 |
| `decimalFold`, long | 95.0 (92.6 to 97.4) | 96.8 (93.3 to 97.8) | 1 456 842 360 |
| `clockFold`, short | 35.4 (34.6 to 37.7) | 35.5 (34.6 to 36.8) | 500 000 048 |
| `clockFold`, long | 70.5 (69.5 to 71.2) | 70.1 (69.2 to 71.6) | 1 296 842 360 |
| `realFloatFold`, short | 16.8 (16.4 to 17.5) | 16.8 (16.5 to 17.2) | 236 000 048 |
| `realFloatFold`, long | 29.6 (27.7 to 31.8) | 29.6 (28.1 to 32.1) | 320 000 312 |

The first of each 7 runs allocates 224 or 360 bytes more, the same before and
after.

## Findings

- The shared step costs nothing measurable. Every case allocates the same to
  the byte, and the medians differ by less than the spread between runs. The
  largest difference is 1.9%, for `decimalFold` on the long text.
- The guess was wrong for `decimalFold` and `clockFold`: they are no slower,
  with no `INLINE` pragma. So `advanceOrReject` has none.
- Only stack's GHC 9.10.3 was measured, not cabal's 9.14.1 or the wasm32
  backend.
