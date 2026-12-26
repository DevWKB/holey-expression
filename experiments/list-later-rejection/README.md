# Where is listFold's later-item rejection cover lost?

## Question

The property "listFold over any lawful fold" (`FillingFoldsSpec`) has a
cover, minimum 0.85%: "an item after a separator is rejected, and what it
shows changes after its rejection". It reaches the case where `listFold`
must keep reading through a rejected later item's fold: if it kept what
that item showed when it first rejected, what the list shows would depend
on where the input was cut.

Once a random lawful fold drew its reading-on weight once per fold
(`experiments/stop-weights/`), the cover measured 1.28–1.53%, and the
property settled only at 6400–12800 tests. Where are the cases lost, and
which way of drawing the list's texts reaches the cover more often,
without lowering the minimum or narrowing the domain?

**Guess, written down before running.** Folds of weight 0 or near it stop
in the first item, so the list seldom reaches a later item.

Run on 2026-12-26 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), on the tree whose `genListCase` draws half its texts
searched (the last section of the results).

## Method

`run.ghci` does two things.

**It counts the outcomes.** It draws 6000 list cases of random lawful
folds, as `genListCase` drew them before the change, at the sizes
quickCheck uses (0 to 99, in turn). For each case it records the fold's
reading-on weight and where the list stops (`Outcome`). It prints the
counts twice: by weight, and by the length of the first item. Only the
random lawful family can reach the cover, since only its outputs move
after a rejection.

**It reruns the property.** It runs `prop_listFoldLaws` at the suite's
floor of 1000 tests, with its own `checkCoverage` and covers, three
times under each way of drawing the texts:

- `genSeparated` as before, (1, 1);
- `genSeparated`'s two branches reweighted: (1, 2) and (1, 3), and
  copies only, (0, 1). The branches are independent parts, and copies of
  the first part before a last part at half the size;
- half the texts drawn as before, and half of one of these shapes:
  - `FirstSearchedLaterSeparated`: a first item searched for, so that
    the list reads on past the separator after it, then later items as
    `genSeparated` draws them at half the size;
  - `FirstAndLaterSearched`: the same, with the later items also
    searched for ones at which the list rejects;
  - `FirstDrawnLastLong`, the control: a drawn first item, then one last
    item at the whole size;
  - `FirstSearchedLastLong`: a searched first item, then one last item
    at the whole size;
- the tests' `genListCase` as changed, which draws as
  `FirstSearchedLastLong` does.

Searches use `searchedOrDrawn` (`Test.QuickCheckHelpers`). It returns a
drawn candidate when none of QuickCheck's `suchThatMaybe` candidates
passes.

The modules are interpreted (`-fbyte-code`), so that the spec's internals
are in scope. Times compare only within this run: compiled, the property
runs several times faster. The log is in `logs/run.log`. The repository
path is shown as `<repo>`, and the home folder as `~`.

## Results

Outcomes of the 6000 cases drawn as before, by the first item's length:

| first item | one item | first stops | rejected at separator | last reads through | later ends | later rejects, still | later rejects, moves |
|---|---|---|---|---|---|---|---|
| 0 | 112 | 361 | 1206 | 211 | 335 | 120 | 102 |
| 1 | 44 | 694 | 905 | 93 | 122 | 78 | 95 |
| 2–3 | 40 | 404 | 277 | 35 | 49 | 22 | 28 |
| 4–7 | 36 | 244 | 60 | 14 | 14 | 7 | 11 |
| 8+ | 73 | 184 | 15 | 4 | 2 | 0 | 3 |
| all | 305 | 1887 | 2463 | 357 | 522 | 227 | 239 |

By weight (a separate draw of 6000), the cover's share is:

| weight | cover |
|---|---|
| 0–1 | 19 of 969 (2.0%) |
| 2–3 | 18 of 454 |
| 4–7 | 17 of 406 |
| 8 | 159 of 3059 (5.2%) |
| 9–15 | 9 of 349 |
| 16–31 | 17 of 328 |
| 32+ | 10 of 435 (2.3%) |

The property, three runs each: tests to settle, the later-item cover
(minimum 0.85%), the first-item cover (minimum 1.5%) and "rejected"
(minimum 16%):

| texts | tests | later item | first item | rejected | time |
|---|---|---|---|---|---|
| before, (1, 1) | 25600, 12800, 12800 | 1.27–1.38 | 3.77–3.86 | 33.1–33.5 | 18.7–37.4 s |
| (1, 2) | 1000, 6400, 3200 | 1.80–2.9 | 3.38–4.5 | 33.5–34.4 | 2.2–8.5 s |
| (1, 3) | 3200, 1600, 1000 | 2.12–2.9 | 3.19–3.72 | 31.4–34.1 | 1.9–4.9 s |
| (0, 1) | 3200, 1600, 1600 | 1.94–3.00 | 3.50–3.81 | 32.1–33.8 | 2.8–5.3 s |
| first searched, later separated | 3200, 1000, 12800 | 1.48–2.9 | 3.90–4.2 | 21.4–22.1 | 2.9–29.4 s |
| first and later searched | 6400, 6400, 3200 | 1.48–1.78 | 3.81–4.30 | 22.3–22.5 | 16.6–34.5 s |
| control: first drawn, last long | 12800, 25600, 12800 | 1.16–1.31 | 6.82–7.01 | 36.9–37.5 | 20.2–45.1 s |
| first searched, last long | 1000, 1000, 1600 | 4.0–4.7 | 3.6–4.31 | 22.0–23.7 | 2.0–3.7 s |
| the tests' `genListCase` | 1000, 1600, 1000 | 3.9–4.9 | 3.56–4.3 | 21.9–25.4 | 2.2–3.2 s |

## Conclusion

The guess was only part of the cause. Folds of weight 0 or 1 do reach
the cover less often (2.0%, against 5.2% at weight 8), but they are not
where most cases are lost.

The biggest loss, 41% of the cases, is an item the fold reads through
whose whole reading at the separator is a reason: the list rejects
there and never reaches a later item. `genSeparated` draws many short,
independent items, and each one is a reason about half the time.

The second loss is the last item. A later item shows something move only
if it rejects before its own end, and short later items seldom do.

So the first item has to be searched for, and the last item has to be
long, and only both together work:

- searching the first item alone, or also searching the later items for
  a rejection, leaves the cover at 1.5–2.9%;
- a long last item without the search (the control) does worse than
  before;
- reweighting `genSeparated` reaches 1.8–3.0%, but still needs up to
  6400 tests, and would change every pair and keeping-list case too.

A searched first item followed by a long last item, for half the cases,
reaches 3.9–4.9% and settles in 1000–1600 tests. It costs "rejected"
(33% down to 22–25%, minimum 16), and the first-item cover is now the one
that settles last. The tests use it.
