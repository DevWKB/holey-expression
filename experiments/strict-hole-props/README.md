# Strict hole props: memory of the hole operations

## Question

An expression's hole props hold three trees: the set of empty holes, and
the maps of filled and plugged holes. When the props' fields are lazy, a
fold of hole operations such as `plugSome` evaluates the props only to
their outer constructor at each step. Each tree then grows a chain of
pending updates, which are only done when the tree is first used.

Do strict fields, together with `commitAll` and `plugAll` as one map
union each, lower the memory these operations use?

**Guess, written down before measuring:** the maximum residency falls by a
constant factor, not asymptotically, since the trees themselves take
memory linear in the number of holes.

Run on 2026-12-17 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55, containers 0.7).

## Method

`Residency.hs` builds expressions of 200 000 holes with `mconcat`: one of
empty holes, and one of filled holes. It runs a single operation, chosen by
its argument, and prints how many empty, filled and plugged holes the
result has, which forces the result's three trees:

| Argument | Operation |
|---|---|
| `build` | only builds both expressions |
| `plugSome` | `plugSome` on the empty holes, a filling for each |
| `plugAll` | `plugAll` on the empty holes, a filling for each |
| `commitAll` | `commitAll` on the filled holes |

From the repo root, after `make b`:

```sh
libraryId=$(stack exec -- ghc-pkg field holeyexp id --simple-output \
  | grep -v quickcheck | head -1)
stack exec -- ghc -O1 -rtsopts -package-id "$libraryId" -package text \
  -outputdir <build folder> -o <build folder>/Residency \
  experiments/strict-hole-props/Residency.hs
<build folder>/Residency plugSome +RTS -s
```

`-package holeyexp` is not enough: the package's `quickcheck` sublibrary
has the same package name, so the main library has to be named by its
unit id.

The "before" runs used the library with lazy fields, `plugSome` as a
`foldl'` (so it is the strict fields alone that change it), `commitAll` as
a fold of `filledHole2Plugged`, and `plugAll` as a fold in `Maybe`. The "after"
runs used strict fields and the unions. Each run was made once. The logs
are in `logs/`, with the build folder shown as `<scratchpad>`.

## Results

| Run | Max residency before | after | Allocated before | after |
|---|---|---|---|---|
| `build` | 86.0 MB | 45.0 MB | 515 MB | 409 MB |
| `plugSome` | 77.5 MB | 42.4 MB | 425 MB | 345 MB |
| `plugAll` | 73.3 MB | 38.3 MB | 458 MB | 338 MB |
| `commitAll` | 82.3 MB | 40.3 MB | 451 MB | 222 MB |

Every run printed the expected hole counts.

## Findings

- The guess holds: the maximum residency about halves for every operation,
  building included, since composing with `+>` also updates the props.
- `commitAll` allocates half as much, because it does one map union instead
  of a lookup, delete and insert per filled hole.
- These are single runs of one size, on one machine. They show the
  direction and rough size of the change, not a benchmark.
