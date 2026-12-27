# How wide is the claim about the views of a match?

## Question

`thm:match-views` in the metatheory (the conjecture `conj:match-views`
when this experiment ran) makes two claims about the views of a match:

1. emptying again, in the schema view, the holes the match filled gives
   back the schema;
2. every hole of the prefix view has the same kind in the schema view.

It was stated for linear delimited schemas only, matched against a
prefix of their filled text, with every hole read by one of three
delimited folds. Do the two parts hold more widely?

- (a) on the same schemas, with each hole read by the delimited fold or
  by a random fold, and the input cut into random pieces;
- (b) as (a), on delimited schemas with repeated holes, on schemas with
  an ambiguous hole, and on any schema the public API builds, with any
  input.

**Guess, written down before running.** (b) holds. In the model of the
matcher (`def:matcher-views`), every schema view is the schema with some
empty holes made filled. The prefix view takes each hole's kind from the
same props. `lem:matcher-function-views`, proved in Rocq, says that every
view the library's matcher shows is such a view, for every schema, every
fold and every sequence of pieces.

Run on 2026-12-24 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), on top of commit `bde7ef3`.

## Method

`run.ghci` draws cases, each made of:

- a schema, with its fillings and its rendering;
- an input, cut into non-empty pieces (`genNonEmptySplits`);
- random forbidden characters (`genForbiddenOver`, over the schema's
  literals and the fillings);
- a fold for each hole. That is a random fold (`randomFoldOf`), or the
  delimited fold. The delimited fold rejects a forbidden character
  either as soon as it reads one (`delimitedFolds`) or at the filling's
  end (`validateFold` with `rejectForbidden`).

It feeds the pieces in turn and sometimes finishes the match. Then it
checks each part on the result, 10 000 cases for each part and setting:

- (a): schemas from `genFilledInput`, and a random prefix of the
  rendering as input;
- (b): schemas from `genSchemaRendering` (delimited with repeats,
  ambiguous, or reachable, a third each). Three times in four, the input
  is a random prefix of the rendering followed by any text; otherwise it
  is any text.

The tables count the cases by source, by the outcome's kind, by the
number of pieces, and by whether some empty hole has a random fold.

```sh
make bt
stack ghci holeyexp:test:holey-expression-test \
  < experiments/match-views-domain/run.ghci 2>&1 \
  | sed -E 's/^(ghci[>|] )+//' | sed -n '/^== (a) part 1/,/^Leaving GHCi/p'
```

## Results

`logs/run.txt` has the whole output. Every part passes 10 000 tests:

| Setting | Part 1 | Part 2 |
|---|---|---|
| (a) | passed | passed |
| (b) | passed | passed |

In (b):

- about 82% of cases have 3 or more pieces;
- about 80% give some empty hole a random fold;
- each source of schema is drawn about a third of the time;
- about 8% of the outcomes are partial and 7–8% done; the rest fail.

## Conclusion

The guess holds: both parts hold in setting (b). So the claim and its
properties widen to every reachable schema, every fold for each hole,
and any input in non-empty pieces, finished or not.

Most of the matches fail: a random fold's rejection function gives a
reason at most of the texts it reads.
