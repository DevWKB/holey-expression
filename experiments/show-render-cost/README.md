# Show and render cost: time as expressions grow

## Question

`show` writes an expression in the `$i(f)` syntax, and `render` gives its
text. Both used to walk the structure run by run:

- `show` joined the holes of a run with a left fold of `String` appends,
  so each hole copied the text shown so far;
- `render` joined each run's prefix, holes and the rest with `<>`, which
  for strict `Text` is `append`, a copy of both sides. Every run copied
  the whole text after it.

Now both read one flat list of the expression's chunks and holes: `show`
with one `concatMap`, and `render` with one `mconcat`, which for `Text` is
`concat`.

Does the time each takes grow linearly in the length of the output, for
one long run of holes and for many runs?

**Guess, written down before measuring:** "after" is linear in every case;
"before", `show` is quadratic in the length of a run, and `render` on
`Text` is quadratic in the number of runs.

Run on 2026-12-17 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55, text 2.1.3).

## Method

`ShowCost.hs` builds an expression of plugged holes, each plugged with
`x`, in one of two shapes:

| Shape | Expression |
|---|---|
| `one-run` | `"a"`, then one run of all the holes, then `"b"` |
| `many-runs` | for each hole, the chunk `"c"` and then the hole |

It forces the expression by comparing it with itself, which walks its
whole structure and props. Then it times, with `getMonotonicTime`, only
the forcing of the output: the length of `show`'s `String`, or of
`render FilledAsHole`'s `Text`.

From the repo root, after `make b`:

```sh
libraryId=$(stack exec -- ghc-pkg field holeyexp id --simple-output \
  | grep -v quickcheck | head -1)
stack exec -- ghc -O1 -rtsopts -package-id "$libraryId" -package text \
  -outputdir <build folder> -o <build folder>/ShowCost \
  experiments/show-render-cost/ShowCost.hs
<build folder>/ShowCost show one-run 40000
```

`-package holeyexp` is not enough: the package's `quickcheck` sublibrary
has the same package name, so the main library has to be named by its
unit id.

The "before" runs used the library as it was before the change, with the
same program. Each run was made once, and capped at 120 seconds. The
logs are `logs/before.txt` and `logs/after.txt`.

## Results

Time in seconds, by the number of holes.

| Case | 10 000 | 20 000 | 40 000 | 80 000 | 160 000 |
|---|---|---|---|---|---|
| `show`, one run, before | 0.305 | 1.430 | 7.057 | 37.308 | over 120 |
| `show`, one run, after | 0.001 | 0.001 | 0.002 | 0.005 | 0.009 |
| `show`, many runs, before | 0.001 | 0.002 | 0.003 | 0.007 | 0.013 |
| `show`, many runs, after | 0.001 | 0.002 | 0.003 | 0.007 | 0.014 |
| `render`, one run, before | 0.001 | 0.001 | 0.003 | 0.009 | 0.015 |
| `render`, one run, after | 0.001 | 0.002 | 0.004 | 0.010 | 0.016 |
| `render`, many runs, before | 0.011 | 0.037 | 0.176 | 0.912 | 4.789 |
| `render`, many runs, after | 0.001 | 0.003 | 0.006 | 0.017 | 0.028 |

Every run printed the expected output length: 2 characters more than the
holes for one run, and twice the holes for many runs.

## Findings

- The guess holds. Before, `show` on one run grew about 5 times per
  doubling, and `render` on many runs 3 to 5 times: quadratic.
  After, every case about doubles per doubling: linear.
- At 80 000 holes in one run, `show` went from 37 s to 5 ms. At 160 000
  runs, `render` went from 4.8 s to 28 ms.
- The cases that were linear before, `show` on many runs and `render` on
  one run, cost the same after.
- These are single runs on one machine. They show the growth and its
  rough size, not a benchmark.
