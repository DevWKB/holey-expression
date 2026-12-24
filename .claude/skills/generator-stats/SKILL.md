---
name: generator-stats
description: Measure what the holeyexp QuickCheck generators actually produce (hole counts and kinds, run lengths, chunk and filling lengths) to catch drift toward trivial data.
---

# Generator stats

Use this before changing a generator in `quickcheck/Test/QuickCheck/HExp.hs`
or a coverage minimum in `test/Data/HoleyExp/GeneratorsSpec.hs`, and after
the change to compare. QuickCheck drifts easily toward trivial data:
mostly empty expressions, one kind of hole, or long chunks that never
collide.

1. **Build first.** `stack ghci` loads Stack's build, which is separate
   from cabal's:
   ```sh
   make bt
   ```
2. **Run the report** with `Stats.hs` from this skill's folder:
   ```sh
   printf ':add .claude/skills/generator-stats/Stats.hs\nStats.main\n' \
       | stack ghci holeyexp:test:holey-expression-test 2>&1 \
       | grep -E '^==|^  '
   ```
   (`stack ghci` refuses a file and a package target together, hence
   `:add`.) `Stats.views` instead of `Stats.main` reports on the
   expressions of `genWithViews` (`Test.Helpers`), the generator of the
   normal-form properties: the share from the matcher, each outcome,
   choice of folds, number of pieces, input source and view kind, then
   the histograms. `samples` and `report` work
   for any new generator of `HExp Text Text`.
3. **Read the histograms.** There are 1000 samples over sizes 0–99, as in
   a 100-test run. Look for:
   - a large share with 0 holes;
   - a kind of hole (empty, filled, plugged) that is rare;
   - runs of length ≥ 2 that are rare;
   - few chunks of 1–3 characters (short chunks are what collide with
     delimiters).
4. **Fix the generator, not the minimum.** After a change, run the report
   again, then `/verify`. Keep the minimums in `GeneratorsSpec` well below
   the measured rates, so they don't fail by chance.
