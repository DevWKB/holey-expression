# How long a delimiter start does the delimited fold's law test hold back?

## Question

The tests' delimited fold (`delimitedFold` in `Test.Helpers`) holds back
the longest suffix of the text read that is a proper start of its
delimiter, until it knows whether the delimiter follows. The property
"the fold laws / the tests' delimited fold" (`FillingFoldsSpec`) draws
its cases from `genDelimitedFoldCase`, whose delimiters grow with
QuickCheck's size. Does it reach long held-back suffixes, or only short
ones? A held-back suffix counts only while the fold hasn't ended, and a
long text is likely to hold the whole delimiter and end, so long
held-back suffixes might come only from rare short texts.

**Guess, written down before running.** Held-back suffixes of 3 or more
characters are reached (the property's cover measured 4–5%), but long
ones may be rare.

Run on 2026-12-23 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), QuickCheck 2.15.0.1, on top of commit `618ca28` with the
widened `genDelimitedFoldCase`.

## Method

`measure.ghci` loads the internals of `Data.HoleyExp.FillingFoldsSpec`.
It draws 10 cases at each size from 0 to 99, as a 1000-test run draws
them, five times over (5000 cases). For each case it runs the fold on
the text and, when the fold hasn't ended, takes the length of the
longest suffix of the text that is a proper start of the delimiter. It
prints how many cases fall in each bucket of that length, and the
longest.

```sh
make bt
stack ghci holeyexp:test:holey-expression-test \
  < experiments/held-back-lengths/measure.ghci 2>&1 \
  | sed -E 's/^(ghci> )+//' | grep -aE '^\[\(|^[0-9]+$'
```

## Results

`logs/measure.txt`, of 5000 cases:

| Held back | Cases |
|---|---|
| the fold ended | 1779 |
| 0 | 2856 |
| 1–2 | 147 |
| 3–5 | 37 |
| 6–10 | 50 |
| 11–20 | 59 |
| 21 or more | 72 (1.4%) |

The longest held-back suffix was 73 characters. An earlier run of the
same script, before it was copied here, gave 99 cases of 21 or more and
a longest of 92.

Two mutants of `delimitedFold`, each capping the held-back suffix
(`longest = minimum [cap, …]`), were run against the property, 3 runs
each, with `stack test --ta '-m "the tests'"'"' delimited fold"'`:

| Cap | Old generator (delimiters of at most 3 characters) | New generator |
|---|---|---|
| 2 | missed, 0 of 3 | caught, 3 of 3 (after 11–24 tests) |
| 20 | not run | caught, 3 of 3 (after 35–65 tests) |

## Conclusion

The guess was half wrong: long held-back suffixes are not rare enough to
matter. About 1.4% of cases hold back more than 20 characters, which is
enough to catch a cap at 20 within a few dozen tests. The property got a
cover for that region ("the text ends in more than 20 characters that
start the delimiter", minimum 0.7%), so the generator can't drift back
to short held-back suffixes.
