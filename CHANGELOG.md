# Changelog for `holeyexp`

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to the
[Haskell Package Versioning Policy](https://pvp.haskell.org/).

## Unreleased

### Added
- Support for GHC's WebAssembly backend (wasm32-wasi), where `Word` and
  `Int` are 32 bits: the library, `holeyexp:quickcheck` and the tests build
  there, and the tests pass under wasmtime.
- `incSchema`: the whole schema of an incremental result, with the holes
  matched so far filled in.
- Filling folds, which read a hole's filling a chunk at a time:
  `FillingFold` (with `fillingSoFar`, `fillingRejected` and `foldMore`),
  `foldFilling` (from a state machine that reads a character at a time),
  `wholeFold`, `textFold` and `runFold`.
- `rejectedFold`, a fold that rejects every filling, for a hole that takes
  no filling.
- The module `Data.HoleyExp.FillingFolds`, re-exported by
  `Data.HoleyExp.Text`, with ready-made folds for numbers: `naturalFold`,
  `integerFold`, `boundedFold` (any bounded integral type, such as `Int8`
  or `Word`, range-checked on each digit) and `realFloatFold` (`Double`,
  `Float`).
- `decimalFold`, an exact decimal as a `Rational` (`102.5` is `205 % 2`),
  and `clockFold`, a duration `ss`, `m:ss` or `h:mm:ss` as seconds.
- Ready-made folds for words and text: `keywordFold` (one of a list of
  words, rejected as soon as no word fits), `enumFold` (the values of an
  enumeration, as `show` prints them), `charFold`, `nonEmptyFold` and
  `spanFold` (a non-empty text whose every character passes a test).
- Fold combinators: `orFold` and `eitherFold` (alternatives, the left one
  first), `validateFold` (a check on the filling, such as a range),
  `pairFold` (two parts split at a separator: `pairFold ' ' naturalFold
  units` reads `4 week`) and `listFold` (items split at a separator).
- `HoleFilling Text` instances for `Natural`, `Word`, `Float` and `Bool`.
- `HoleFilling Text Integer` has a fold: an optional `-` and digits.
- `fillingEnded`: a fold reports where its filling ends, with its value
  and the text it read past its end.
- `fillingStopped`: whether a fold has rejected its filling or ended it.
- `HoleIndex`, the type of hole indices.
- The module `Data.NatSet`: a set of `Word`s backed by `Data.IntSet`.
- `genLargeIndex` in `Test.QuickCheck.HExp`: a large hole index, on any
  word width (64-bit, or 32-bit such as wasm32). Half the time it is at
  most 2 above the least index with its top bit set, or at most 2 below
  `maxBound`; otherwise it is within 2 of a power of two, or any index, so
  that every magnitude is reached.
- `topBit`, `topBitIndex`, `hasTopBitSet` and `genNearTopBit` in
  `Test.QuickCheck.HExp`: the value of a fixed-width type whose only set
  bit is its top bit (`minBound` for one of base's signed types), that
  value for hole indices, whether a value's top bit is set (for one of
  base's signed types, whether it is negative), and a generator of values
  near it or
  near `maxBound` for any fixed-width type.
- `atRandomSize` in `Test.QuickCheck.HExp`: runs a generator at a size
  of random magnitude, up to the current size, so that short values are
  common and every size is still reached.
- `Show`, `Eq` and `Functor` instances for `NatMap`. `show` lists the
  `Word` keys in ascending order, as `Data.Map` does:
  `fromList [(0,"a")]`.
- `normalize`: merges each stretch of consecutive empty holes in a run
  into its first, keeping the indices. `normalize e == e`, and matching
  `normalize schema` reads such a stretch as one hole.
- `genHoleIndex` (`Test.QuickCheck.HExp`): a hole index, half the time 0
  to 5 so that indices are shared, now and then up to the size, and a third
  of the time large (`genLargeIndex`): near the top bit, where a key conversion that
  wraps would collide, near a power of two, or any index. Every generator
  of the module draws its indices with it.
- `genIndexPool` (`Test.QuickCheck.HExp`): a few hole indices, at least one,
  for the holes of one expression to draw from, so that they share indices
  at every magnitude.
- `genInjectiveRenaming` (`Test.QuickCheck.HExp`): a one-to-one renaming of
  the given distinct indices, onto those indices and fresh ones.

### Changed
- megaparsec 10.0 is allowed: the bound is now `megaparsec < 10.1`. On
  wasm32 it stays below 10, since megaparsec 10.0.0 misreads long numbers
  where a `Word` has 32 bits.
- `ambiguousHoles`' documentation: it is exact whenever no empty index
  repeats, not only when no index repeats. With a repeated empty index it
  can list a later occurrence that the matcher reads as a literal; such a
  hole stays listed, since matching respects `==` only on schemas with none
  listed: `$1()-$1()$3()` is `==` to `$1()-$1()`, and the two match
  differently.
- `genReachable` (`Test.QuickCheck.HExp`) gives a bare chunk one time in
  eight, at any size, so that a law over several expressions sees the
  chunks of its operands join. Its type is unchanged.
- The generators of `Test.QuickCheck.HExp` draw wider values; their types
  are unchanged, so tests that use them see new distributions:
  - `genLinear` and `genLinearDelimited` number their holes with any
    distinct indices, 0 and indices near the top bit included, instead of
    always `1` to `n`;
  - the pool that one expression's chunks share, the number of pool
    texts in a chunk, each pool text and each filling are drawn at a size
    of random magnitude (`atRandomSize`) most of the time, so that they
    are often short and still grow with the size, instead of at most 3
    texts of size 2 and fillings of size 3; a chunk is sometimes a single
    pool text;
  - `genHExp` draws its indices with `genHoleIndex`, so a third of them are
    large: a sixth near the top bit or `maxBound`, instead of a tenth, and a
    sixth near a power of two or anywhere in the range; the small ones
    grow with the size, instead of lying in 0 to 5;
  - the holes of one expression (`genHExp`, `genReachable` and their
    family) take their indices from a shared pool half the time, so that
    indices repeat at every magnitude, large ones included.
- **Breaking:** `plugSome` returns `HExp text filling`, not
  `Maybe (HExp text filling)`. It never failed, so the `Nothing` case its
  callers handled could not happen.
- **Breaking:** `IncPartial` and `IncFail` carry the filled schema
  (`incSchema`) before the prefix matched so far (`incPrefix`). `IncDone`
  is unchanged: there the two are the same expression.
- **Breaking:** `matchIncrementalWith` takes each hole's `FillingFold`
  from a function of the hole's index, instead of a parser. Use `const`
  for one fold for every hole, and wrap a parser of a whole filling with
  `wholeFold`.
- **Breaking:** the `HoleFilling` method `parseFilling` is replaced by
  `fillingFold`. `parseFilling` is now a function that reads a whole
  filling with it.
- **Breaking:** the matcher fails as soon as a fold rejects a filling, not
  when the filling's delimiter arrives.
- **Breaking:** the fold decides where its hole's filling ends, not the
  first occurrence of the text after the hole. The match goes on from the
  text the fold hands back, so a filling may hold that text (a quoted
  `"Ana to Lam"` before ` to `). A fold that never ends, such as
  `textFold`, now reads to the end of input, so a literal after it fails.
  A last hole may end before the input does: the rest is `IncDone`'s
  leftover.
- **Breaking:** a fold built with `foldFilling` (every ready-made fold)
  ends at the longest text it has read that makes a filling, instead of
  rejecting, when a character can't follow: `naturalFold` on `4x` ends
  with `4`, handing back `x`. It rejects only when no text read makes a
  filling. `runFold` and `fillingSoFar` are unchanged. The combinators end
  with their parts: `orFold` at the longer reading.
- A stopped fold built with `foldFilling` no longer calls its step.
- **Breaking:** `foldFilling` takes a step per character, not per chunk,
  and the fold it builds keeps the fold laws whatever its state machine
  does. It never steps a rejected state, so it stops at the first one,
  and a rejected fold's `fillingSoFar` is its reason. Before, the step
  took whole chunks, so where a hole ended could depend on how the input
  was cut.
- When `validateFold`'s check rejects the filling a fold has ended with,
  the fold's `fillingSoFar` is the check's reason:
  `runFold (validateFold percent naturalFold) "250x"` gives
  `Left "above 100"`.
- When `validateFold`'s check accepts the filling a fold has ended with,
  the fold's `fillingSoFar` goes on following the inner fold's
  `fillingSoFar` through the check as more text is read. Before, it kept
  the reading from the end, so for an inner fold whose whole reading
  changes after its end, it depended on how the input was cut.
- `pairFold` rejects a first part that has ended before the separator
  also when the separator comes in the same chunk. Before, reading
  `ax;b` in one chunk, with a first part whose fold ends at the `x` and
  whose whole reading of `ax` is a filling, went on with that reading as
  the first value, while reading `ax` and then `;b` rejected.
- Once `pairFold`'s first part has ended before the separator, the pair's
  reason goes on following the first part's fold as more text is read.
  Once `listFold` has stopped at an item that ended or was rejected, its
  `fillingSoFar` (and, for a rejected first item, its reason) goes on
  following the item's fold. Before, both kept what they showed at the
  chunk where they stopped, so for an inner fold whose whole reading or
  reason changes after it stops, they depended on how the input was cut.
- Once one of `orFold`'s alternatives has rejected, its reason in the
  fold's reasons goes on following its fold as more text is read. Before,
  it kept the reason from the chunk where the alternative rejected, so
  for a fold whose reason changes after it rejects, the result depended
  on how the input was cut.
- `orFold` and `eitherFold` keep the fold laws over any lawful folds. When
  the end is the right fold's, its value is the left fold's filling at the
  text before that end, if the left fold shows one there: `eitherFold
  (validateFold percent naturalFold) (boundedFold @Int8)` reading `1000,`
  ends with `Left 100`, handing back `0,`. Before, it ended with the right
  fold's value, `Right 100`, though its `fillingSoFar` after `100` is
  `Left 100`. Until the right fold ends or rejects, the fold keeps the
  chunks it has read.
- The `Int` and `Double` fillings are read by folds, with short messages
  such as `unexpected 'x', expecting a digit` instead of megaparsec's. They
  accept the same texts as before. The `Int`, `Double` and `Integer`
  instances moved to `Data.HoleyExp.FillingFolds`; `Data.HoleyExp.HExp`
  imports it, so they are in scope as before.
- Matching reads each character of a filling once. It used to parse the
  whole filling again on every step whose result was looked at: O(n²) per
  filling, now O(n).
- **Breaking:** hole indices are `HoleIndex`, which is `Word`, instead of
  `Natural`. Literal indices work as before. Convert a `Natural` with a
  range check, since `fromIntegral` wraps above `maxBound`.
- **Breaking:** `Data.NatMap`'s keys are `Word`s instead of `Natural`s.
- **Breaking:** `NatMap` is a newtype instead of a synonym for `IntMap`.
  `IntMap` functions and instances no longer apply to it: they saw the
  map's internal keys, not its `Word` keys, so `Data.IntMap.lookup 0` on a
  `NatMap` with key 0 gave `Nothing`.
- The `$i(f)` parser rejects an index above `maxBound :: Word` with
  `out of range for Word`.
- **Breaking:** `emptyHoles` lists the empty holes in ascending order, and
  so does `allHoles` for its empty holes. The order used to depend on how
  the expression was built. The list that `plugAll` and `plugSome` give the
  plug function is ascending too.
- Empty holes are kept in a set: looking one up, filling, plugging or
  emptying it, and composing with `+>`, no longer take time linear in the
  number of empty holes. `mconcat` of h empty holes is now linear in h
  instead of quadratic. `emptyHoles` is now O(h) instead of O(1).
- `plugSome`, `plugAll`, `commitAll` and every other hole update build
  the hole sets and maps as they go, instead of leaving a chain of pending
  updates. `commitAll` takes time linear in the holes instead of a lookup,
  delete and insert per filled hole. `plugAll` stops at the first empty
  hole without a filling.

### Removed
- **Breaking:** `Natural`, `naturalToInt` and `intToNatural` from
  `Data.NatMap`.
- **Breaking:** `subset` and `diff` from `Data.NatMap`. The library never
  used them, and `diff` was wrong for a container whose `<>` isn't
  concatenation: `diff (Identity [1]) (Identity [1])` was `Identity []`,
  an element its first argument doesn't hold. For lists, use
  ``all (`elem` ys) xs`` and ``filter (`notElem` ys) xs``; for `Ord`
  elements, `Data.Set`'s `isSubsetOf` and `difference`.
- **Breaking:** the module `Data.HoleyExp.HExpInternal` is no longer
  exposed. It was hidden from the documentation and never part of the
  API, and it let code build expressions and folds that break the
  library's laws.

### Fixed
- On 32-bit targets such as wasm32, the number folds (`naturalFold`,
  `integerFold`, `boundedFold`, `decimalFold`, `clockFold`) read numbers of
  more than 9 digits wrongly, and `parseHExp` read a hole index above
  `maxBound` as a smaller one instead of rejecting it.
- A rejected filling is parsed once, not twice.
- Two hole indices that differ by a multiple of 2^64 no longer share one
  hole: they used to share a key, so one could lose its filling or be left
  with no kind, and `show` then failed.
- A filled or plugged hole with an index of 2^63 or more no longer throws
  an arithmetic underflow in `+>`, the expression after the first run of a
  `Compose`, `filledHoles`, `pluggedHoles`, `allHoles` or `commitAll`.
- `update`'s documentation said it gives `Nothing` for a filled hole. It
  refills a filled hole; it gives `Nothing` for a plugged or undefined one.
- `show` takes time linear in its output. It was quadratic in the
  length of a run of holes. `render` and `renderWith` on `Text` are
  linear too; they were quadratic in the number of runs.
- The documentation said matching respects `==` only on schemas where
  `isLinearDelimited` holds. It does on every schema with no ambiguous
  hole, repeated indices included.

## [0.4.0.0] - 2026-12-07

### Added
- Plugged holes: `plugged`, `pluggedHoles`, `numberOfPluggedHoles` and
  `holePlug`.
- `plugSome`, `commit`, `commitAll` and `fillingInHole`.
- `allHoles`, `emptyHoles` and `numberOfEmptyHoles`.
- Rendering: `render`, `renderWith` and `FilledAs`.
- Incremental matching, which reads text against an expression used as a
  schema: `IncResult (..)`, `matchIncremental`, `matchIncrementalWith`,
  `feedIncremental`, `finishIncremental` and `incPrefix`. A repeated hole
  index must match the same text each time.
- Schema checks: `repeatedHoles`, `ambiguousHoles` and `isLinearDelimited`.
- `printAST`.
- Instances: `HoleFilling Text Integer`, `HoleFilling String String` and
  `TextLike ()`.
- `Data.NatMap`: `member`, `filterKeys`, `subset` and `diff`.
- The module `Data.HoleyExp.Text.Helpers`, which also adds `parens`,
  `quotes` and `singleQuotes`.
- The public sublibrary `holeyexp:quickcheck`: `Test.QuickCheck.HExp`, with
  generators and an `Arbitrary` instance for `HExp`.
- Haddock for every export, and module guides to plugging, rendering,
  matching and the `$i(f)` syntax.

### Changed
- Composition (`+>`, `<>`): when both sides share a hole index, the right
  one decides its kind and filling, so each index is exactly one of empty,
  filled or plugged. `+>` and the `Semigroup` and `Monoid` instances need
  `(Monoid text, Eq text)`.
- `==` and `==>` compare normal forms: the same chunks and hole runs, up to
  a one-to-one renaming of hole indices. Consecutive empty holes count as
  one, and filled and plugged holes compare their fillings. Before, they
  ignored where the holes were, and compared the lists of empty-hole
  indices exactly, in order.
- `plug` and `plugAll` leave a plugged hole, which keeps its index, where
  they used to replace the hole with a chunk; `render` gives its text.
  `plugAll` returns `Maybe (HExp text filling)`, not `Maybe text`. `plug`
  and `plugAll` no longer need `HoleFilling`.
- The patterns `Empty`, `Chunk` and `Compose` are bundled with the type:
  import `HExp (..)`. `Compose` matches a chunk and a `NonEmpty Natural` run
  of hole indices, needs `(Monoid text, Eq text)`, and only matches. The
  rest it gives keeps only its own holes.
- `HoleFilling` has the superclass `Eq text`.
- `showAST` has the type
  `(Show text, Show filling) => HExp text filling -> Text`. It shows the
  raw structure and hole properties, plugged holes included, as a derived
  `Show` would, indented.
- `show` escapes `$` and `\` in chunks, and `$`, `(`, `)` and `\` in
  fillings, so `parseHExp` reads its output back.
- The `HoleFilling Text Text` filling parser takes the filling as it is;
  escapes belong to the `$i(f)` syntax. `matchIncremental` now accepts
  `(`, `)`, `\`, `{` and `}` in a `Text` filling.
- `cabal-version: 3.0`, the new dependency `lens`, and `containers < 0.9`.
- `tested-with`: GHC 9.10.3 and 9.14.1.

### Deprecated
- `unfilledHoles` and `numberOfUnfilledHoles`: use `emptyHoles` and
  `numberOfEmptyHoles`.

### Removed
- `Hole`, `HoleProps` and the patterns `EmptyHole`, `FilledHole` and
  `UndefHole`. Use `emptyHoles`, `filledHoles`, `pluggedHoles`,
  `fillingInHole` and `holePlug`.
- From `Data.HoleyExp.Text`: `between`, `braces`, `brackets`,
  `prettyList`, `doubleQuote` and `prettyDouble`. Import them from
  `Data.HoleyExp.Text.Helpers`.

### Fixed
- The parser and its docs agree on four escapes, `\$`, `\(`, `\)` and
  `\\`, in chunks and fillings. `'` is an ordinary character: it was
  rejected, and `\'` read as `'`. `\\` is accepted, and `\'` is no longer
  an escape.
- A `Text` filling with an escaped `(` or `)` was cut short: `$1(x\(y)` gave
  the filling `x`.
- A filling must be read whole: `$1(12x)` read as `12`, and `$1(1.5x)` as
  `1.5`.
- `Int` fillings: `$1(abc)` threw an exception, negative numbers were
  rejected, and numbers out of range wrapped around.
- `Double` fillings: `3`, `-3.0` and `1.0e-2` (what `show` prints) were
  rejected, and `$1(.)` threw an exception.
- These fixes also apply to `matchIncremental`, which uses the same filling
  parsers.

## [0.3.0.2] - 2026-09-10

### Changed
- Exposed the hole pattern synonyms.
- Fixed the show instance for `HExp` to use parens for holes instead of
  brackets.

## [0.3.0.1] - 2026-09-04

### Changed
- We migrated to the hole syntax `$i(f)` from `$i{f}`, but we forgot to
  migrate the parser combinators.

## [0.3.0.0] - 2026-09-02

### Changed
- Now builds with GHC 9.8.4. This required the removal of the
  TypeApplications extension in the Test.QuickCheck.HExp. In order to
  continue building we had to add new constraints to the genHExpNat,
  genHExp, and the Arbitrary instance for HExp.

## [0.2.0.0] - 2026-09-02

### Added
- New documentation and complete Haddock docs on all definitions.
- New cabal package.

### Changed
- Better naming of combinators.
  - `Data.HoleyExp.HExp.empty` is now `emptyExp`
  - `Data.HoleyExp.HExp.hole` is now `empty`
  - `Data.HoleyExp.HExp.plugHole` is now `plug`
  - `Data.HoleyExp.HExp.fillHole` is now `update`
  - `Data.HoleyExp.HExp.placeInHole` is now `place`
- Moved template haskell and JSON out of this package and into their own
  packages.

## [0.1.0.0] - 2026-08-14

- First complete implementation.
