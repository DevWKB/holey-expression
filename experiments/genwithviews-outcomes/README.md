# genWithViews: why most matcher views come from a failed match

## Question

`genWithViews` (`test/Test/Helpers.hs`) feeds the normal-form properties
in `NormalFormSpec`. Half its samples are reachable expressions, and half
are views (`incSchema` or `incPrefix`) of a match on a reachable schema
with an empty hole. `/generator-stats` reported that 67% of those matches
fail. Where do the failures come from, and do their views add anything
the reachable half doesn't?

**Guess, written down before measuring:** most failures are built into
the generator. The fold that rejects every filling always fails; the fold
that reads to the end of input leaves any later chunk unmatched; and
ending a cut-short input leaves the rest of the schema unread.

Run on 2026-12-18 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55).

## Method

`Breakdown.hs` draws 4000 samples of `genWithViews` over sizes 0 to 99,
as a 100-test run does (with `samples` from `/generator-stats`), and keeps
the matcher views. It groups them:

- by schema: no ambiguous hole, an ambiguous first empty hole
  (`firstEmptyAmbiguous`), or an ambiguous hole later. An ambiguous hole
  (`ambiguousHoles`) is an empty hole followed by another empty hole with
  no non-empty text between them; the match fails when it reaches one.
  "First" is in the order of the structure;
- by outcome: partial, done, or the kind of the failure message, with the
  hole index and any quoted text removed;
- by fold, whether the end of input was signalled, and outcome;
- by outcome and view kind, with the share of views equal to their schema
  (by `==`), with no hole, and with an empty hole, and the mean number of
  holes in the view against that in its schema.

Last, it counts the views with 2 or more empty holes, and with an empty
run (`hasEmptyRun`: two empty holes next to each other in a run), and how
many of each are new: differ from their schema. A view equal to its
schema adds nothing that the reachable half doesn't already give.

From the repo root, after `make bt`:

```sh
stack ghci holeyexp:test:holey-expression-test
:add .claude/skills/generator-stats/Stats.hs experiments/genwithviews-outcomes/Breakdown.hs
:module Breakdown
main
:module Stats
views
```

Each log holds the output of `main`, then of `/generator-stats`' `views`,
for one run of 4000 samples, with three ways of drawing the matcher's
schema:

| Log | Schema drawn |
|---|---|
| `logs/before.txt` | any reachable schema with an empty hole |
| `logs/filter-all.txt` | three quarters with no ambiguous hole at all, a quarter as before |
| `logs/after.txt` | any reachable schema with an empty hole whose first empty hole isn't ambiguous |

The `before` and `filter-all` draws were recreated by a temporary edit of
`genWithViews`, restored afterwards.

## Results

Matcher views, in each log:

| Measure | before | filter-all | after |
|---|---|---|---|
| matcher views | 2049 | 2034 | 1950 |
| schema: ambiguous first empty hole | 35.0% | 8.5% | 0% |
| schema: ambiguous later empty hole | 10.8% | 2.9% | 18.4% |
| failed: ambiguous hole | 30.6% | 7.5% | 5.2% |
| partial | 25.3% | 30.5% | 31.9% |
| done | 9.3% | 13.8% | 13.0% |
| views with 2+ empty holes: all / new | 356 / 75 | 170 / 32 | 166 / 83 |
| views with an empty run: all / new | 313 / 59 | 81 / 15 | 98 / 70 |
| views with no hole | 13.3% | 10.1% | 4.4% |

Before, by outcome, the views of the ambiguous failures mostly repeated
their schema (89% of their schema views) or held no hole (52% of their
prefix views, with 0.9 holes on average against 5.8 in the schema).

## Findings

- The guess was incomplete. The largest cause was the ambiguous hole,
  which the guess didn't name. A schema whose first empty hole is
  ambiguous fails before reading anything, and that was 35% of the
  schemas.
- The failures the guess did name are useful. A cut-short input that
  ends gives views as rich as a partial match's, through a failure path
  of its own. The rejecting fold's prefix views are where most views with
  an empty hole come from.
- Filtering out every ambiguous schema (`filter-all`) removed the waste,
  but also the useful ambiguous schemas: those whose ambiguous hole comes
  later. Their matches fill holes before they fail or wait, and build the
  views with an empty run that differ from their schema. Those fell from
  59 to 15.
- Filtering out only the schemas whose first empty hole is ambiguous
  (`after`) removes the waste and keeps the useful ones. Ambiguous
  failures fell from 30.6% to 5.2%. The new views with an empty run held
  at 70 (59 before), and those with 2+ empty holes at 83 (75 before).
  Views with no hole fell from 13.3% to 4.4%.
- The ambiguous-failure path stays tested by the schemas whose ambiguous
  hole comes later. `NormalFormSpec` checks this with a coverage minimum
  of 4% for "a matched schema with an ambiguous hole" (8.2% to 11.2%
  measured over three runs).
- These are single runs of a random generator. The shares move by a
  point or two between runs, and the counts by about 10%.
