# normalize and ambiguity: which generator reaches the case?

## Question

The property "normalize resolves ambiguity and adds none"
(`prop_normalizeAmbiguity` in `HExpSpec`) checks that the ambiguous holes
of `normalize e` are a subsequence of those of `e`. A version of
`ambiguousHoles` that skips later occurrences of a repeated empty index
breaks that claim:

```
empty 2 +> empty 1 +> "a" +> empty 1 +> filled 5 "" +> empty 3
```

lists `[2]` under that version, while its `normalize` lists `[1]`.
`normalize` merges the first 1 into 2, so the later 1 becomes a first
occurrence. Yet the property, over `genReachable`, passed this mutant in
3 runs out of 3. How often does `genReachable` give an expression that
catches it, and what branch would?

**Guesses, written down before running.**

1. `genReachable` rarely makes a first occurrence that `normalize`
   merges away, followed by a later occurrence of that index with no
   delimiter.
2. Adding the suite's `genRepeatedEmpty` (each empty occurrence after the
   first may take an earlier one's index) half the time would make the
   case common.

Run on 2026-12-23 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), on commit `729c2bf`.

## Method

`measure.ghci` is a GHCi script. It loads the internals of
`Data.HoleyExp.HExpSpec`, so that it reuses `genRepeatedEmpty`, and
`Data.HoleyExp.HExpInternal`, qualified, to write the mutant. It
defines:

- `mutantAmbiguous`: `ambiguousHoles` that skips an empty hole whose
  index occurred earlier in reading order;
- `mutantCaught`: whether the mutant breaks the subsequence claim on an
  expression;
- `droppedFirstIndices`: the indices whose first occurrence `normalize`
  drops (read from `markedOccurrences`) and that occur again;
- three generators: `genReachable`; `genRepeatedEmptyBranch`, which is
  `genReachable` with `genRepeatedEmpty` applied half the time; and
  `genGadgetBranch`, which one time in four builds three reachable parts
  around an empty index whose first occurrence follows an empty hole,
  and whose later occurrence is followed by a filled or plugged `""` and
  then an empty hole.

`measure` draws 200 expressions at each size from 0 to 99, as hspec does,
and counts five things: those that catch the mutant; those with a
dropped first occurrence; those where that index is ambiguous after
`normalize`; those with two empty holes adjacent in a run; and those
with none.

From the repo root:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/normalize-ambiguity-coverage/measure.ghci
```

`logs/run.txt` holds each measurement's comment from the script and its
result, with GHCi's prompts and build lines removed.

## Results

Out of 20,000 expressions each:

| Generator | Catches the mutant | Dropped first occurrence | Ambiguous after `normalize` | Adjacent empty holes |
|---|---|---|---|---|
| `genReachable` | 11 (0.06%) | 1,294 (6.5%) | 21 (0.1%) | 5,844 (29%) |
| `genRepeatedEmptyBranch` | 8 (0.04%) | 1,094 (5.5%) | 15 (0.08%) | 5,627 (28%) |
| `genGadgetBranch` | 2,019 (10.1%) | 5,164 (25.8%) | 2,659 (13.3%) | 9,050 (45%) |

A first run, during planning, gave 12, 6 and 1,984 caught.

1. **Guess 1 holds.** With `genReachable`, a 100-test run catches the
   mutant only about 6% of the time.
2. **Guess 2 is wrong.** `genRepeatedEmpty` doesn't help. Dropped first
   occurrences are already common under `genReachable`. What is rare is
   the later occurrence being ambiguous *after* `normalize`. `normalize`
   merges directly adjacent empty holes, so that needs a hole whose
   text is the unit between the later occurrence and the next empty
   hole, and `genRepeatedEmpty` never puts one there.
3. The gadget branch, which builds that shape, catches the mutant in
   about 10% of samples, so a 100-test run misses it with probability
   about 0.9¹⁰⁰ ≈ 3·10⁻⁵.

## What changed

`prop_normalizeAmbiguity` runs over `genNormalizeAmbiguityInput`:
`genReachable`, and one time in four `genDroppedFirstRepeat`, the
gadget. It covers "a dropped first occurrence is ambiguous after
normalize" at 6%, about half the measured rate. With that generator the
mutant was caught in 3 runs out of 3, the first after 21 tests.
