# holeyexp plan

holeyexp's own task list: its tasks and decisions are tracked here.

## Workflow

Each task goes: explain → propose types → the user confirms → implement
→ the user reviews → close. Closing ticks the task here and records its
decisions under it, as "Done" notes. No code is written before the user
confirms. A task that grows is split first. Each task closes with
`/verify`.

## Constraints

- Total functions: failures return `Either` or `Maybe` with a reason.
- Generality: the library stays general over `HExp text filling`.
  Nothing specific to one user goes in.
- Quality: clear code, explicit types, descriptive names
  (`/naming-style`), the style in CLAUDE.md.
- Testability: each law gets a QuickCheck property, and each property is
  shown to catch a bug (`/mutation-check`).
- Efficiency: no needless passes over an expression.
- Minimal dependencies: a new dependency must be necessary.
- WebAssembly (2026-12-17, your call): holeyexp must be supported on GHC's
  wasm32-wasi backend, from now on. Nothing may assume a 64-bit `Word` or
  `Int`, and every dependency must build for wasm32. Checked by `make wasm`
  (build and test under wasmtime), a required step of `/verify`; no CI.
- No duplicated code.
  - Each proposal names the existing functions it reuses, from the
    library, `Test.QuickCheck.HExp`, `Test.Helpers` and
    `Test.QuickCheckHelpers`.
  - Duplicate only when it is unavoidable, and say why.
  - A local instantiation is fine, unless it is used across modules.

## History

Tasks before R1 were tracked outside this repo; git history is the
record.

- 2026-12-08: 0.4.0.0 released (`bf7d505`, tag `v0.4.0.0`).
  Milestone R1 is done.

## R1: release 0.4.0.0 (done 2026-12-08)

Hackage stops at 0.3.0.2 (uploaded 2026-09-10, commit `5e5a410`).
0.4.0.0 was set in `holeyexp.cabal` on 2026-12-07 (`cd46675`) but never
published, so this release is 0.4.0.0, measured against 0.3.0.2.

### Findings (2026-12-08)

- The `[0.4.0.0]` CHANGELOG section is wrong in both directions:
  - It lists removals of things 0.3.0.2 never had: `match`,
    `matchPrefix`, `feed`, `attoparsec` and `bytestring`.
  - It leaves out most of the real changes: the rewrite of `HoleProps`
    and `IHExp`, the pattern synonyms changing arity, the moved `Text`
    helpers, `showAST` leaving the public API, the `lens` dependency, the
    `NatMap` additions, the quickcheck sublibrary, `renderWith`, the
    schema predicates, and `cabal-version: 3.0`.
- Every CHANGELOG entry is indented 4 spaces, so Hackage renders them as
  code blocks.
- `numberOfUnfilledHoles` is DEPRECATED with "renamed to
  numberOfEmptyHoles", but `Data.HoleyExp.HExp` doesn't export
  `numberOfEmptyHoles`.
- `PluggedHole` is in the `COMPLETE` pragma but not exported.
- The Haddock sections of `HExp.hs` don't render: the export list uses
  `-- __* Patterns` and similar, which Haddock treats as plain comments.
  The pattern example there uses the old arity.
- The parser's escape rules don't match its docs. This bug predates
  0.3.0.2. `Text.hs` treats `'\''` where `'\\'` is meant, and the
  `Text Text` filling parser escapes `{ }`, a leftover from `$i{f}`.
- `showAST` is commented out (`HExpInternal.hs:581-611`). It is partial,
  written for the old `HoleProps`, and ignores plugged holes.
- The README is a stub.
- `tested-with` lists GHCs that are never built (9.8.4, 9.12.*).
- The cabal build still has the old `pattern` warnings.

### Decisions

- The six moved `Text` helpers: no shims. The CHANGELOG lists each one
  with its replacement, `Data.HoleyExp.Text.Helpers`.
- `showAST` comes back as a debugging tool, fully rewritten (R1.3).
- Empty-hole naming: a full rename.
  - Add and export `emptyHoles` and `numberOfEmptyHoles`.
  - Deprecate `unfilledHoles` and `numberOfUnfilledHoles`, both pointing
    at exported names.
- The parser escape bug is fixed in this release, with tests.

### Tasks

- [x] **R1.0 holeyexp's own project files.**
  - This file.
  - CLAUDE.md's task workflow and release notes now point here.
- [x] **R1.1 Baseline audit** (report only, no code). Done 2026-12-08.
  - **Stack (GHC 9.10.3):** `stack clean holeyexp`, then
    `stack build --test --no-run-tests` compiles 14 modules with no GHC
    warnings.
    - The only warning is from macOS `ld` (`-U option is redundant`).
      It comes from the toolchain, not from us.
    - `--ghc-options=-fforce-recomp` alone doesn't make stack rebuild;
      clean the package first.
  - **Cabal (GHC 9.14.1):** `cabal build all --enable-tests
    --ghc-options=-fforce-recomp` gives 10 warnings, all
    `-Wpattern-namespace-specifier`:
    - `src/Data/HoleyExp/HExp.hs:142-147`: the six `pattern` exports;
    - `test/Test/Helpers.hs:20`: `pattern Chunk` and `pattern Compose`
      (each reported twice).
    - GHC's suggested fix (`data` with `ExplicitNamespaces`) doesn't
      work under stack's GHC 9.10, so it is a decision for R1.2.
  - **Formatting:** fourmolu 0.21 `--mode check` is clean on all 13
    `.hs` files, and no line is over 80 columns.
    - One trailing space, in the string gap at `HExpInternal.hs:331`.
    - `holeyexp.cabal` has 29 lines with trailing spaces.
  - **Tests:** 63 examples with 0 failures in every run: 13 runs of
    `stack test` and 5 of `cabal test`. No insufficient-coverage
    results.
  - **Haddock:** `make d` and `cabal haddock all` both succeed.
    - Coverage: `HExp` 100% (54/54), `Text` 100% (18/18),
      `Text.Helpers` 100% (11/11), `NatMap` 97% (missing `diff`) and
      `Test.QuickCheck.HExp` 85% (missing `genHExp`).
    - Warning: `'HExp' is ambiguous`, from the doc of
      `HExpInternal.hs:295`, "Construct an `HExp`…". Use t'HExp'.
    - Warnings about missing link destinations for `lens` come from the
      local docs not being installed. They are harmless and resolve on
      Hackage.
    - The cabal docs of the sublibrary go to
      `dist-newstyle/.../l/quickcheck/doc/html/holeyexp/quickcheck`.
      Check that `--haddock-for-hackage` includes them (R1.8).
    - `--haddock-options=--print-missing-docs` makes cabal's haddock 9.14
      exit with an empty error. Run it without that flag; the coverage
      report already lists the missing docs.
- [x] **R1.2 API fixes and the deprecation audit.** Done 2026-12-08.
  - **Decisions made during planning:**
    - **Hole patterns:** `Hole`, `HoleProps`, `EmptyHole`, `FilledHole`
      and `UndefHole` are no longer exported. They were unusable:
      `HoleProps` is abstract, no public function returns one, and
      nothing outside `HExpInternal` used them. They stay internal.
      `PluggedHole` is not exported either; this replaces the earlier
      plan to export it.
    - **`NatMap.subset` and `NatMap.diff`** were fixed and kept, not
      deleted.
  - **Pattern warnings:**
    - `HExp.hs` exports `HExp (Empty, Chunk, Compose)`, a bundle with no
      `pattern` keyword. `Data.HoleyExp.Text` re-exports it.
    - `test/Test/Helpers.hs` imports `HExp (Chunk, Compose)`. Its import
      block was re-laid out in `/import-style`.
    - Result: `cabal build all --enable-tests --ghc-options=-fforce-recomp`
      gives 0 warnings (10 before). The clean stack build gives 0 GHC
      warnings.
  - **The empty-hole rename:**
    - `emptyHoles` is the definition; its doc now says O(1), not O(0).
    - `unfilledHoles` is a deprecated alias.
    - Exported: `emptyHoles`, `numberOfEmptyHoles`, and a "Deprecated"
      group with `unfilledHoles` and `numberOfUnfilledHoles`.
    - 17 uses moved to `emptyHoles`, in `quickcheck` and three specs.
  - **NatMap:**
    - `subset xs ys` is now xs ⊆ ys. It was ys ⊆ xs.
    - `diff` keeps the order of `xs`: its local `filter` uses `foldr`.
      It was `foldl`, which reversed the result.
    - Both are documented, with their O(n·m) cost. `NatMap` Haddock
      coverage is 100%.
    - New `test/Data/NatMapSpec.hs`, with three properties: `subset`
      against `Set.isSubsetOf`, `subset xs (xs <> ys)`, and `diff`
      against a list comprehension.
      - **Follow-up, the generator.** The first generator gave `diff`
        "keeps 2+" only 21.75% coverage, against a 30% minimum, so every
        run failed with insufficient coverage. `diff` itself was never
        wrong.
        - The first fix, `genDiffPair` with `ys` drawn by
          `sublistOf [0..9]`, narrowed the data: `ys` was always sorted,
          had no duplicates, and held at most 10 elements. The mutation
          "`diff` looks only at the first 10 of `ys`" passed it 3/3.
        - The `subset` "not a subset" case also passed only just: 24–31%
          against 20%.
        - Now all three properties use `genListPair [0 .. 9]` from the
          new `Test.QuickCheckHelpers`. `ys` takes its values from a
          random part of the range, with repeats and in any order. One
          time in three, `xs` is a sublist of `ys`.
        - Measured over 5 runs: not a subset 59.5–64%, a subset
          35.8–40.5%, strict extension 38–49%, removes 84–87%, keeps 2+
          56–65%, removes and keeps 50–57%.
        - Minimums are now about half the lowest measured rate, capped
          at 30: 15, 25, 15, 30, 25 and 25.
        - Unit tests pin the edge cases: `diff xs []`, `diff [] ys`,
          `subset [] ys` and `subset [1] []`.
        - The lesson, now in CLAUDE.md: measure a new property's
          coverage before setting its minimums.
    - `/mutation-check`, all caught 3/3:
      - swapped `subset` arguments;
      - `diff` reversed (`foldl`);
      - `diff` looking only at the first 10 of `ys` (the old generator
        missed this one 0/3);
      - `allHoles` dropping plugged holes.
      - Judge by the exit status of `stack test`, not by grepping its
        output. A counterexample with random `Text` can make `grep`
        treat the output as binary and miss the match.
  - **Follow-up, `Test.QuickCheckHelpers` and duplicates** (your
    request):
    - The new test module `test/Test/QuickCheckHelpers.hs` holds `Check`,
      `atLeast`, `covering`, `nonTrivial` (moved from GeneratorsSpec and
      generalized over `a`) and `genListPair`.
    - New library API, which removes the duplicates that crossed the
      boundary between the sublibrary and the tests:
      - `allHoles`, every hole index of any kind, replaces 3 copies
        (quickcheck `genReachable.step`, HExpInternalSpec `indices` and
        NormalFormSpec `props`);
      - `plugged i f`, a plugged-hole combinator built directly like
        `filled`, replaces 2 copies (quickcheck `genLinear.plugged` and
        HExpInternalSpec `pluggedHole`).
    - `testParseHExp` moved to `Test.Helpers`. It had been defined in
      both TextSpec and HExpInternalSpec.
    - New tests:
      - the property `commit (e +> filled i f) i == Just (e +> plugged i f)`;
      - the property that `allHoles` is every index in the structure,
        each once, over `genReachable`;
      - two `plugged` unit tests.
    - Left alone on purpose: the one-off `checkCoverage . cover` chains
      in HExpInternalSpec and NormalFormSpec, and the HExp-specific
      checks in GeneratorsSpec.
    - The suite now has 74 examples.
  - **Cleanup:**
    - Deleted the dead `compose` (deprecated, unused, never public).
    - Stripped the trailing spaces in `holeyexp.cabal`. `git diff -w`
      shows only the new test module.
  - **Checks:**
    - 66 examples, 0 failures: 9 stack runs and 6 cabal runs.
    - `/verify` passes: fourmolu, 80 columns, import style, module
      lists.
  - **API comparison** for R1.7, 0.3.0.2 (its Hoogle file under
    `dist-newstyle/.../holeyexp-0.3.0.2-docs/`) against HEAD:
    - **Removed:**
      - `showAST`; it returns in R1.3 with a new type.
      - `Hole`, `HoleProps`, `EmptyHole`, `FilledHole` and `UndefHole`.
        The replacements are `emptyHoles`, `filledHoles`,
        `pluggedHoles`, `fillingInHole` and `holePlug`.
      - From `Data.HoleyExp.Text`: `between`, `braces`, `brackets`,
        `prettyList`, `doubleQuote` and `prettyDouble`. They moved to
        `Data.HoleyExp.Text.Helpers`.
    - **Changed:**
      - `plugAll` returns `Maybe (HExp text filling)`, not `Maybe text`;
        use `render` for the text.
      - `plug` and `plugAll` drop their `HoleFilling` constraint.
      - `Compose` takes a `NonEmpty Natural` run, not
        `(Natural, Maybe filling)`. It needs `(Monoid text, Eq text)`
        and only matches; it doesn't construct.
      - `Empty`, `Chunk` and `Compose` are exported bundled, as
        `HExp (..)`.
      - `+>` and the `Semigroup`/`Monoid` instances need
        `(Monoid text, Eq text)`. The right operand decides a hole's
        kind.
      - `HoleFilling` gains the superclass `Eq text`.
      - `==` and `==>` compare normal forms, up to renaming hole
        indices.
    - **Added:**
      - In `HExp`:
        - plugged holes: `pluggedHoles`, `numberOfPluggedHoles` and
          `holePlug`;
        - `plugSome`, `commit`, `commitAll` and `fillingInHole`;
        - `plugged`, a plugged-hole combinator, and `allHoles`;
        - `emptyHoles` and `numberOfEmptyHoles`;
        - `FilledAs`, `render` and `renderWith`;
        - `IncResult (..)`, `matchIncremental`, `matchIncrementalWith`,
          `feedIncremental`, `finishIncremental` and `incPrefix`;
        - `repeatedHoles`, `ambiguousHoles` and `isLinearDelimited`.
      - Instances: `HoleFilling Text Integer`,
        `HoleFilling String String` and `TextLike ()`.
      - In `NatMap`: `member`, `filterKeys`, `subset` and `diff`.
      - The module `Data.HoleyExp.Text.Helpers`, which also adds
        `parens`, `quotes` and `singleQuotes`.
      - The public sublibrary `holeyexp:quickcheck`.
    - **Deprecated:** `unfilledHoles` and `numberOfUnfilledHoles`.
    - **Packaging:** `cabal-version: 3.0`, the new `lens` dependency,
      and `containers < 0.9`.
- [x] **R1.3 Rewrite `showAST`** (debugging). Done 2026-12-08.
  - `showAST :: (Show text, Show filling) => HExp text filling -> Text`
    and `printAST`, exported under a new `-- __* Debugging` group in
    `HExp.hs`.
  - **Format** (your choice): the raw structure and the raw `HoleProps`
    shown separately, in derived-`Show` style, with the real constructor
    and field names and two spaces per nesting. Nothing is normalized
    (e.g. `_emptyHolesHP = [1,0]`), so a broken invariant shows.
  - `Show`, not `TextLike`: quoting and escaping make whitespace and empty
    chunks visible.
  - **Total by construction:** the closing parens are passed down
    (`structure close`); no lookups, no `error`. `L.unsnoc` was avoided:
    it needs base >= 4.19. Reuses `parens` and the `Show` of `NonEmpty`
    and `IntMap`, so `NatMap` gained nothing.
  - **Tests:** three golden unit tests (an escaped chunk, every kind of
    hole, an unmerged run) and "showAST is total" (`total` over
    `genReachable`).
    - Coverage over 6 runs: a filled hole 51–68%, a plugged hole 46–59%.
      Minimums 25 and 20.
  - `/mutation-check`, all caught 3/3:
    - `error` on any plugged hole;
    - `error` only with 2+ plugged holes (a generator blind spot);
    - the `_pluggedHoleHP` line dropped;
    - no indent per nesting.
  - **Checks:** 78 examples, 0 failures: 5 stack runs and 3 cabal runs.
    0 warnings. `/verify` passes. Haddock coverage 100% (`HExp` 52/52).
- [x] **R1.4 Parser escapes** (Fixed). Done 2026-12-08.
  - **Bugs found** (probed in ghci):
    - `it's` was rejected and `a\'b` parsed as `a'b`: the char parser
      excluded `'\''` where `'\\'` was meant, so `a\\b` was rejected.
    - Escapes were handled twice: `hExpCharParser True` unescaped a
      filling, then the `Text Text` `parseFilling` parsed it again with
      `\{ \} \\` rules (a `$i{f}` leftover) and no `eof`. So `$1(x\(y)`
      silently became the filling `x`.
    - `show` didn't escape, so `parseHExp . show` couldn't round-trip.
  - **Decisions** (yours):
    - `Show` itself escapes; there is no second printer.
    - `\'` is dropped: exactly four escapes.
  - **The rule:**
    - `\$`, `\(`, `\)` and `\\` are accepted in chunks and fillings; `\`
      before anything else is a parse error.
    - A chunk must escape `$` and `\`; a filling `$`, `(`, `)` and `\`.
      `'`, `{` and `}` are ordinary.
    - Escaping belongs to the syntax only. `parseFilling` gets unescaped
      text, as in the matcher.
    - Defined once, in `HExpInternal`: `chunkSpecial`, `fillingSpecial`,
      `escapeWith` and `chunkToS`. Both `show` and `Text.hs` use them.
  - **Behaviour changes for the CHANGELOG (R1.7):**
    - `show` escapes `$ \` in chunks and plugged text, and `$ ( ) \` in
      fillings.
    - `\'` is no longer accepted; a bare `'` parses.
    - `HoleFilling Text Text` has `parseFilling = Just Right`, so
      `matchIncremental` accepts `( ) \ { }` in matched input.
  - **Known limit**, documented on `parseHExp`: `$i()` is an empty hole, so
    a filled hole with an empty filling parses back as empty. Plugged holes
    show as text.
  - **Tests:**
    - `TextSpec`: 15 unit tests (chunk escapes, filling escapes, bad
      escapes, a `show` golden test) replace the placeholder.
    - The property "parseHExp . show round-trips": `genHExp` plus a chunk
      and a filled hole drawn from text biased to `$ ( ) \`, with empty
      fillings mapped to `"x"`.
      - Coverage over 5 runs: chunk with `$`/`\` 76–82%, filling with
        `(`/`)` 68–84%, filling with `$`/`\` 75–83%, 2+ holes 93–97%.
        Minimums 35, 30, 35 and 45.
    - `HExpInternalSpec`: "agrees with show when every hole is plugged"
      became "show parses back to it when every hole is plugged", because
      escaping breaks the text comparison.
  - `/mutation-check`, all caught 3/3, each by a falsified counterexample
    (none by coverage):
    - `show` not escaping `\` in chunks;
    - the parser dropping the `\\` escape;
    - `show` leaving `( )` in fillings unescaped;
    - `show` leaving a filling's last character unescaped (a generator
      blind spot).
  - **Follow-ups during review** (your requests):
    - Explicit signatures on every local binding. The missing ones were
      old: `showErrorComponent'`, `n` and `let e` in `Text.hs`, and `aux`
      in `Text.Helpers`. `holeFillingParser` and `prettyList` gained a
      `forall`.
    - `ScopedTypeVariables` is now a default extension in the cabal
      `extensions` stanza. Its four per-module pragmas went.
    - Redundant pragmas, tested by removing each and compiling:
      `FlexibleContexts`, `FlexibleInstances` and `MultiParamTypeClasses`
      went from `quickcheck/Test/QuickCheck/HExp.hs`. The 8 in `Text.hs`
      and `HExpInternal.hs` are all needed.
  - Left alone: `show` still calls `error` on a hole index missing from
    the props. The invariants rule this out.
  - **Checks:** 93 examples, 0 failures on stack and cabal, 0 warnings.
    fourmolu and 80 columns pass, and Haddock coverage is 100%.
- [x] **R1.4b `Int` and `Double` filling parsers** (Fixed; split from
  R1.4). Done 2026-12-08 (`ba7f033`).
  - **Bugs:**
    - `runParsec` had no `eof`, so `$1(12x)` parsed as `12`, and `$1(1.5x)`
      as `1.5`.
    - `$1(abc)` at `HExp Text Int` threw `Prelude.read: no parse`, `Int`
      had no sign, and a huge number wrapped.
    - `Double` needed a `.`: it rejected `3`, `1.0e-2` and `-3.0`, and
      `$1(.)` threw.
    - The matcher shared all of these through `parseFilling`.
  - **Decisions** (yours):
    - `Double` reads what `show` prints for finite values: an optional
      `-`, digits, an optional fraction and an optional exponent. It
      rejects `.5`, `5.`, `+3`, spaces, `Infinity` and `NaN`.
    - `HoleFilling Text Integer` stays without a parser.
  - **Implementation** (`Text.hs`):
    - `runParsec` parses `p <* eof`.
    - The helpers `negative` (an optional `-` only; megaparsec's `signed`
      also takes `+`) and `natural` (`decimal` at `Integer`).
    - `Int`: an `Integer`, then range-checked with `Left "out of range
      for Int: …"`.
    - `Double`: `negative <*> (try float <|> fromInteger <$> natural)`.
    - No `read`, and no new package: `Text.Megaparsec.Char.Lexer` comes
      from megaparsec.
  - **Tests** (`TextSpec`):
    - Generic helpers: `parsesAs` (specialized as `parses`, `parsesInt`
      and `parsesDouble`), `filledAs`, `roundTrips` and `fillings`. The
      Text round-trip uses `roundTrips` too.
    - 16 unit tests.
    - The properties "Int fillings round-trip" and "Double fillings
      round-trip". The `Double` fillings are scaled by 1, 1e-5 or 1e9, so
      both exponent signs occur.
    - QuickCheck 2.15's `Arbitrary Double` gave no NaN or Infinity in
      200,000 draws, so nothing needs mapping.
    - Coverage over 5 runs:
      - `Int`: a filled hole 89–93%, a negative filling 77–86%;
      - `Double`: a negative filling 80–86%, an exponent 59–72%, a
        negative exponent 35–44%.
      - Minimums 45, 35, 35, 30 and 15.
  - `/mutation-check`, all caught 3/3:
    - no `eof` (unit tests);
    - the `Int` sign dropped (the round-trip);
    - `try float` dropped (the round-trip);
    - no range check (unit test);
    - a 32-bit range check, a generator blind spot because `Arbitrary Int`
      stays small (the `maxBound` unit test);
    - values below 0.1 misread (the round-trip).
  - **Follow-up** (your request): `FlexibleContexts` is now a default
    extension. Its local pragmas in `Text.hs` and `TextSpec` went.
  - **Behaviour changes for the CHANGELOG (R1.7):**
    - fillings must be read whole;
    - `Int` takes a sign and is range-checked;
    - `Double` reads what `show` prints.
    - The matcher gets the same changes.
  - **Checks:** 111 examples, 0 failures on stack and cabal, 0 warnings.
    fourmolu, 80 columns and import style pass. Haddock coverage 100%.
- [x] **R1.5 Haddock.** Done 2026-12-08 (`c635d25`).
  - **`HExp.hs` export list:**
    - The `-- __*` comments are real section headers: Combinators,
      Plugging Holes, Rendering, Incremental Matching, Hole Properties
      (with Deprecated under it), Equality, Useful Helpers and Debugging.
    - The schematic `>>>` lines (`empty 1`, `e1 +> ... +> ei`) are now `>`
      code blocks. They aren't runnable examples.
    - The notes link their identifiers (`'render'`, not `@render@`).
  - **`HExp.hs` module header:**
    - The combinator list has four entries, including `plugged`.
    - New sections: Kinds of holes, Equality, Rendering, and Matching.
      Matching covers the delimiter rule and the `isLinearDelimited`
      boundary.
  - **`Text.hs` module header:** a new section, "The `$i(f)` syntax": the
    escapes, the filling forms (`Text`, `Int`, `Double`), and that `$i()`
    is always empty. It has 4 new `>>>` examples.
    - All 8 examples in `Text.hs` (the 4 old ones and the 4 new) give the
      output shown, checked in ghci.
  - **Fixes:**
    - The ambiguous reference (it had moved to `HExpInternal.hs:322`) is
      now `t'HExp'`.
    - `genHExp` and the internal `genHExpNat` are documented. `NatMap.diff`
      was already done in R1.2.
  - The cabal `description` was rewritten: hole kinds, rendering,
    equality, the matcher, the `$i(f)` parser and the quickcheck
    sublibrary. Cabal 3.0 allows blank lines in it.
  - **Result:** coverage is 100% everywhere: `HExp` 61/61, `Text` 18/18,
    `Text.Helpers` 11/11, `NatMap` 37/37 and `Test.QuickCheck.HExp` 7/7.
    `cabal haddock all` and `stack haddock` give no warnings; the `lens`
    link warnings from R1.1 are gone too. The sections render in the HTML.
- [x] **R1.6 README.** Done 2026-12-08 (`a0f1d06`).
  - Rewritten around the current API: what it is (three kinds of hole),
    building, building expressions, filling, plugging and rendering, the
    `$i(f)` syntax with its escapes and the `Int`/`Double` forms, matching
    (pieces, failure, `isLinearDelimited`), `printAST`, and the
    quickcheck sublibrary. Links to Hackage, GitHub and the licence.
  - Every ghci block was pasted from a real run; the QuickCheck part ran
    in the test target. Plugging is chained with `>>=`, because
    `let Just e1 = …` warns about an incomplete pattern.
  - **Repo URL:** first `heades/holey-expression` (your choice). Then, on
    2026-12-08, back to `DevWKB/holey-expression` everywhere for now:
    `homepage`, `bug-reports`, both `source-repository` stanzas and the
    README. You plan to move the repo later.
- [x] **R1.7 A new CHANGELOG.** Done 2026-12-08 (`a0f1d06`).
  - `[0.4.0.0] - 2026-12-07` was rewritten against 0.3.0.2. The date is
    kept (your choice). The draft was approved in the plan before it was
    written.
  - **Sources:** the 0.3.0.2 tarball's export lists, signatures, class and
    instances, and `NatMap`; the R1.2 API diff; the R1.3–R1.5 notes; and
    `git log 5e5a410..HEAD`.
  - **The recheck** (your request) added three things: `plug` now keeps a
    plugged hole (it used to become a chunk); what `==` did before; and
    that the matcher requires a repeated index to match the same text.
  - The older sections are un-indented, the 0.2.0.0 renames nested, and
    one typo fixed. The dates agree with the history.
  - **Tags** (found here, fixed 2026-12-08 at your request):
    - Before: no `0.2.0.0` tag (`a9af6f1`); no `0.3.0.2` tag (`5e5a410`);
      `0.1.0.0` on `bea1344` (08-28), while the CHANGELOG says 08-14
      (`v0.1.0.0-alpha`). All four tags were lightweight.
    - Now: annotated `v` tags, one per Hackage release, each dated at its
      upload (from the local Hackage index):
      - `v0.2.0.0` on `a9af6f1`. The upload had uncommitted changes, so
        this is the closest commit, and the tag message says so.
      - `v0.3.0.0` on `a06fbc3`; its `.cabal` file matches the index's.
      - `v0.3.0.1` on `9e56be3` and `v0.3.0.2` on `5e5a410`: every file
        matches the cached tarballs.
    - Deleted: `0.1.0.0`, `v0.1.0.0-alpha`, `0.3.0.0` and `0.3.0.1`.
      0.1.0.0 was never on Hackage as `holeyexp`.
    - Local only; you push. The remote still has `0.1.0.0`, `0.3.0.0` and
      `0.3.0.1`.
    - The CHANGELOG now dates 0.2.0.0 to its upload, 2026-09-02, not
      08-28.
    - `holeyexp.cabal` has `source-repository this` with `tag: v0.4.0.0`.
  - **Checks:** `cabal check` is clean, and the sdist includes `README.md`
    and `CHANGELOG.md`. Both suites pass.
- [x] **R1.8 Release build** (`/release-prep`). Done 2026-12-08
  (`bf7d505`, tag `v0.4.0.0`, uploaded with docs).
  - The version stays 0.4.0.0.
  - Trim `tested-with` to the GHCs actually built.
  - `make hackage`, then check:
    - the sdist contents (`quickcheck/`, the tests, `example-data` if the
      tests read it);
    - that the docs include the sublibrary.
  - In a scratch directory, `cabal build all && cabal test` from the
    sdist.
  - From R1.5:
    - ~~`QuickCheck > 2.15.0` should be a `>=` lower bound.~~ Fixed by you
      (2026-12-08): now `>= 2.15.0 && < 2.19`, and `cabal check` is clean.
    - ~~The test suite's `ghc-options` line is over 80 columns.~~ Fixed
      (2026-12-08): one flag per line, like the library stanzas; the same
      flags. No line in `holeyexp.cabal` is over 80 columns.
  - After the upload, tag the uploaded commit `v0.4.0.0` (annotated),
    matching `source-repository this`. Push it when you say so.
  - Commit, tag and upload only when asked.
  - **Before R1.8 (2026-12-08):**
    - `harley-dev` was merged into `main` (`b072f3e`) without rewriting
      history. Every hash recorded here is still valid.
    - The four v-tags are pushed, and the old tags were deleted from the
      remote.
  - **Results (2026-12-08):**
    - `tested-with` is now GHC 9.10.3 and 9.14.1, with a CHANGELOG line
      under Changed.
    - `cabal check` is clean.
    - The sdist holds every `src` module, `quickcheck/`, all 8 test files,
      and the README, CHANGELOG and LICENSE. `example-data` isn't needed,
      because no test reads it.
    - Unpacked in a scratch directory, `cabal build all` gives 0 warnings,
      and `cabal test` gives 111 examples, 0 failures.
    - `/verify`: 3 stack runs and 1 cabal run, 111 examples, 0 failures.
    - Haddock coverage is 100% for every module. `HExpInternal` is
      `OPTIONS_HADDOCK hide` on purpose.
    - **Docs tarball bug:** `make hackage` haddocks both libraries, and
      each one writes `dist-newstyle/holeyexp-0.4.0.0-docs.tar.gz`. The
      sublibrary's runs last, so the tarball held only
      `Test.QuickCheck.HExp`.
      - `cabal v2-haddock --haddock-for-hackage --enable-doc lib:holeyexp`
        gives the right tarball: `HExp`, `Text`, `Text.Helpers` and
        `NatMap`.
      - The tarball can hold only one library's docs, so the
        sublibrary's docs aren't uploaded.
      - Fixed (2026-12-08): the Makefile's haddock line now targets
        `lib:holeyexp`. A rerun of `make hackage` gives the right docs
        tarball, and the sdist.
  - **Release (2026-12-08):** `bf7d505` is on `main` and `harley-dev`,
    tagged `v0.4.0.0` (annotated, pushed). The tarball on Hackage is
    byte-identical to the local sdist, and every file in it matches
    `bf7d505`. The docs are up.

## R2: release 0.5.0.0

### Decisions (2026-12-09)

- The incremental matcher returns the whole schema with the holes
  matched so far filled in, not only the prefix matched so far.
  - `IncPartial` and `IncFail` carry both views: the schema view first,
    then the prefix view (which shows how far the match got).
  - `IncDone` carries one expression, the fully filled schema, as before:
    there the two views are equal.
  - New accessor `incSchema`. `incPrefix` keeps its meaning; nothing is
    deprecated.
  - The hole being read is filled tentatively in the schema view when its
    text so far parses, as it already is in the prefix view.
- The constructors change arity, so this is a breaking change: 0.5.0.0.
  The version is bumped in `/hackage-release`.
- Descriptive names (`/naming-style`, new 2026-12-09) apply to the R2.1
  diff: every short name on a changed line is renamed in its scope, so
  the incremental section of `HExpInternal.hs` (from the `Show` instance
  to `scan`) and the new test code follow the rule. Older code changes
  only when a later task touches it.

### Efficiency findings (2026-12-09)

Efficiency in time and space is a top goal. Each finding below was
checked against the code and measured in `stack ghci holeyexp:lib`
(interpreted, so absolute times are pessimistic; the growth rates are
what count). Scratch scripts: `bench1`–`bench8.ghci` in the session
scratchpad.

**Confirmed; tasks below:**

1. **Empty holes are a list** (`_emptyHolesHP :: [Natural]`). `union`
   (every `+>`) uses `L.union` and `elem`, both O(h) per hole. Every
   `caseHole` lookup (`decomposeEmptyHole`) is an `elem`, and
   `emptyHole2Filled`/`filledHole2Empty` use `L.delete`/`L.insert`.
   `decompose` restricts props with `` (`elem` holeIndices t') ``, which
   is O(h²) per call.
   - Measured: `mconcat` of h `empty i +> ","` allocates 110 MB, 405 MB
     and 1.56 GB for h = 1k, 2k and 4k (×3.7, ×3.85: quadratic). The same
     shape with 4k *filled* holes (an `IntMap`) allocates 69 MB in 0.04 s.
2. **The matcher re-parses the whole filling on every step.** While a hole
   is being read, each `IncPartial`'s tentative views run
   `joinReversed fillingParts` and then `fillingParser` over all the text
   read so far: O(n) per step, O(n²) per filling. The views are lazy, so
   the cost is paid only when a caller forces them, and a caller that
   shows the views forces them on every step.
   - Measured, counting parser calls: unforced, a 100-character filling
     gives 1 call over 100 characters. Forcing `incSchema` each step
     gives 101 calls over 5,150 characters (200 characters: 201 calls over
     20,300). That's ~n²/2.
   - Measured, Int parser, forcing only `fillingInHole` (no rendering):
     170 MB, 652 MB and 2.56 GB for 1k, 2k and 4k digits (×3.8, ×3.9).
     Unforced, 2k digits allocate 5.4 MB.
   - Rendering a view each step is O(n) too, so a caller that shows the
     view stays O(n²) whatever we do. The fix pays off for callers that
     read fillings without rendering, and it removes the parser's
     constant factor (megaparsec), which dominates rendering.
   - With an opaque `Text -> Either Text filling`, the parse can't resume.
     O(1) amortized per character needs an incremental filling parser (a
     stepping/resumable parser kept between chunks), which is an API
     change.
3. **`finish` parses a rejected filling twice**: once to fail, then again
   inside `tentativeViews` to build the failure's views. Measured: one
   rejected filling, 2 parser calls.

**Checked, and not worth a task:**

- `overlap` in `scan` is O(d²) per chunk in theory (d is the delimiter's
  length): it tries every suffix length. Measured: d = 2k, 4k and 8k
  allocate 1.1, 1.8 and 3.1 MB in ≤ 0.02 s (linear in practice).
  text-2.1's `takeEnd` and `isPrefixOf` are vectorized C, and real
  delimiters are short.
- `lit`'s `seen <> input`, and building the prefix view: O(size) per
  forced step, but only when the view is forced, which is the same order
  as rendering it.
- `asSchemaText = fromString . DT.unpack` takes a round trip through
  `String` on each forced chunk view. That's a constant factor only. A
  `fromText` method on `TextLike` would remove it, but it changes the
  class. Revisit only if profiling shows it.

### Tasks

- [x] **R2.1 IncResult carries the filled schema.** Done 2026-12-09
  (reviewed; decisions above). Tests: `test_matchSchemaView`,
  `prop_schemaViewShape`, `prop_viewsAgree`; `NormalFormSpec` checks
  both views. Three mutations were caught.
- [x] **R2.2 Empty holes as an `IntSet`-backed set** (finding 1).
  - `_emptyHolesHP` becomes a set: a `NatSet` wrapper over `IntSet`, like
    `NatMap`. `union`, the lookups, and fill/empty become
    O(min(h, W)).
  - `decompose` restricts with a set of `holeIndices`.
  - To decide: `emptyHoles` would return ascending order instead of the
    current list order. Is that order part of the API? Check the specs
    and the `==`/`normalForm` code that reads the list.
  - Benchmark the same `mconcat` before and after.
  - 2026-12-16 (P1): goes over `Word` keys after R2.10, and lands before
    P1.2, so the Rocq model translates the set once.
  - **Done 2026-12-16 (reviewed; `c6d18dc`).**
    - Decisions (2026-12-16, with you): new public module `Data.NatSet`
      (abstract `newtype NatSet = MkNatSet IntSet`: `empty`, `fromList`,
      `insert`, `delete`, `member`, `null`, `size`, `union`, `filter`,
      `toAscList`); the encoding moved to the hidden `Data.NatKey`, imported
      by `Data.NatMap` and `Data.NatSet`. `NatMap` as a newtype is R2.11.
    - Decision: `emptyHoles` is ascending, documented. Found first (ghci):
      the old order was an artifact, `empty 0 +> empty 1 +> empty 2` gave
      `[2,1,0]`, and `update … Nothing` re-inserted sorted. `plugAll`/
      `plugSome` hand the plug function the ascending list. Signatures
      unchanged.
    - Decision: `restrictHP` keeps its predicate (now `S.member`), not
      `withoutKeys`: building the right operand's key set per `+>` would be
      O(h_right) and make `foldr`'s `mconcat` quadratic again. `decompose`
      binds `S.fromList (holeIndices rest)` once.
    - Benchmark (`stack ghci`, `mconcat` of h `empty i +> ","`, forcing
      `numberOfEmptyHoles`): before 110 MB / 405 MB / 1.56 GB (0.04 / 0.14 /
      0.53 s) for h = 1k / 2k / 4k; after 18.5 / 36.7 / 73.0 MB (0.02 /
      0.02 / 0.04 s): linear.
    - Tests: `test_emptyHolesAscend`, `prop_emptyHolesAscend` (2+ empty
      holes measured 44–54%, minimum 22); `Data.NatSetSpec` "agrees with
      Data.Set" over random insert/delete/union/filter steps (3+ elements
      69–77%, minimum 35; an index >= 2^63 51–54%, minimum 25) and a unit
      test. `genLargeIndex` is now exported. `test_showASTRun`'s expected
      `_emptyHolesHP` changed from `[1,0]` to `[0,1]`: the approved order
      change, not a weakened test.
    - Mutations, all caught 3 of 3 runs: `toAscList` without `keyToWord`
      (42 failures); plain `fromIntegral` both ways in `NatKey` (5, incl.
      both new order tests and the NatSet model); `delete` a no-op (15);
      `filter` ignoring its predicate (33); `union` dropping the right
      operand's empties (58); blind-spot probe, the key dropping bit 40 (8).
    - Checks: 220 examples, 0 failures, stack ×3 and cabal ×1; no warnings
      (forced rebuild); fourmolu and 80 columns pass; Haddock 100%
      (`Data.NatSet` 19/19); plan-reference check clean.
    - Findings, not fixed: a left-nested append (`foldl (+>)`) still costs
      O(h_left) per step (the left filter); walking a schema by `Compose`
      recomputes `holeIndices` of the rest, O(k²) over the walk.
- [x] **R2.3 Incremental filling folds** (findings 2 and 3; R2.4 is
  folded in). Done 2026-12-09 (reviewed).
  - Measured after the fix:
    - 100 characters read for a 100-character filling (was 5,150);
    - the `Int` hole takes 7.7, 14.8 and 29.2 MB for 1k, 2k and 4k
      digits (linear; was 2.56 GB at 4k);
    - a rejected filling costs 1 parse (was 2).
  - Tests:
    - fold laws and oracles (`readMaybe` for `Double`, the bounds for
      `Int`) in `TextSpec`;
    - `prop_fedTextsArePieceSuffixes`, `prop_earlyFailure`,
      `prop_rejectsOnItsStep` and `test_matchRejectsAtOnce` in
      `HExpInternalSpec`.
  - Mutations: 5 caught, after 2 test gaps were fixed (a rejection is
    now checked on its own step; the generator reaches `Int`'s bounds).
  - Haddock refers to the type as `t'FillingFold'`, because the
    constructor has the same name.
  - Decisions (2026-12-09):
    - New type `FillingFold filling`, our own:
      - fields `fillingSoFar :: Either Text filling` (lazy) and
        `fillingRejected :: Maybe Text` (O(1), checked every step), plus
        `foldMore :: Text -> FillingFold filling`.
      - Not the `Reader` monad: that is a function of one fixed input,
        which is today's whole-text parser. Not `foldl`'s `Fold` or
        attoparsec either: no early rejection, and a new dependency.
    - Building folds: `foldFilling`, `wholeFold`, `textFold`, `runFold`.
    - `matchIncrementalWith` takes a `FillingFold`.
    - `HoleFilling`'s method `parseFilling` becomes `fillingFold`;
      `parseFilling` is now a function.
    - A fold can reject for good; the matcher fails at once when it does.
    - Native `Int` and `Double` folds with short messages of their own
      (megaparsec's messages go).
    - `finish` parses once (was R2.4).
- [x] ~~R2.4 Parse a rejected filling once~~: folded into R2.3.
- [x] **R2.5 Ready-made filling folds.** Proposed and approved 2026-12-09;
  done 2026-12-09 (all four sub-tasks reviewed).
  - **Decisions** (yours):
    - A new public module `Data.HoleyExp.FillingFolds`, re-exported by
      `Data.HoleyExp.Text`. Folds read `Text` whatever the schema's text
      type is.
    - Every group goes in: numbers, words and enumerations, text shapes,
      combinators, and exact decimals with clock durations.
    - Instances: `HoleFilling Text` for `Natural`, `Word`, `Float` and
      `Bool` (through `enumFold`). `Integer` gets `integerFold`, which
      reverses the R1.4b decision. No `Rational` instance, because `show`
      doesn't round-trip.
    - No `Applicative` or `Alternative` instance for `FillingFold`.
    - Law for every instance: `runFold fold (fillingToText x) == Right x`.
  - [x] **R2.5a Numbers:** `naturalFold`, `integerFold`, `boundedFold` and
    `realFloatFold`, on one shared digit core. The `Int` and `Double`
    instances move onto them, with the same behaviour.
    - Done 2026-12-09 (reviewed; `0756b13`).
    - After review (your request): `FillingFold`'s Haddock says it is a
      Moore machine over chunks, which `foldFilling` builds from an
      explicit state.
    - **Changes from the plan:**
      - The number instances live in `FillingFolds`, not `Text.hs`.
        `HExp.hs` imports the module, so `HoleFilling Text Integer` (moved
        out of `HExpInternal`) stays in scope for users of `HExp` alone.
      - `boundedFold` needs `Typeable`, so that its message names the type
        (`out of range for Word8`).
    - **Tests:** a new `FillingFoldsSpec` gets the fold tests from
      `TextSpec` and adds, for 8 folds, the laws, an oracle, and prompt
      rejection (a fold rejects exactly when neither the text nor the text
      followed by `0` is valid). It also has round-trips for 6 instances,
      and 7 unit tests.
      - `genExponentScale` is now in `Test.QuickCheckHelpers`, shared with
        `TextSpec`.
      - Over 5 runs, the lowest rates were 12.5% accepted (Word8) and 36.2%
        rejected. The minimums are 6 and 18. More than 19 digits: 61–66%,
        with a minimum of 30.
    - **Mutations:** 7 of 7 caught, 3 of 3 runs each: the block base,
      wrong in 2 ways; the limit check ignoring the high digits; a minus
      allowed for unsigned types; the negative limit off by one; the
      exponent's `-` dropped; and no early rejection. The `-` mutation
      first slipped past the oracles, so `genNumberText` now shows scaled
      Doubles.
    - **Measured** (O1 in ghci, fed one character at a time, 64k digits):
      `integerFold` 118 MB and 0.02 s, against 1.65 GB and 0.15 s for a
      per-digit `Integer` fold.
  - [x] **R2.5b Words and text shapes:** `keywordFold` (a trie built once),
    `enumFold`, `charFold`, `nonEmptyFold` and `spanFold`.
    - Done 2026-12-09 (reviewed; `6a5816a`).
    - `keywordFold` builds a `Map Char` trie once, by `foldr`, so the first of
      two equal words wins (as `lookup` does). With no words, it rejects
      before reading anything. Its messages list the characters that can
      come next, and "the end" where a word ends: `unexpected 'x',
      expecting 's' or the end`.
    - `enumFold` is `keywordFold` over `show`. `nonEmptyFold` is
      `spanFold "a character" (const True)`. `spanFold` skips empty chunks,
      checks each chunk with `DT.find`, and builds the text only when it is
      looked at.
    - `HoleFilling Text Bool` goes through `enumFold`; its text is `True` or
      `False`.
    - **Tests:** `numberChecks` is now a case of `foldChecks`, which takes a
      text generator, an oracle and a test of whether a text can still be
      completed. `genFoldInput` takes the text generator.
      - Oracles: `lookup` for random keyword lists over `ab`, which are
        often repeated or prefixes of each other; `Ordering` for `enumFold`.
        `charFold` and `spanFold` have direct oracles. `nonEmptyFold`
        never rejects.
      - Bool round-trips, and 6 unit tests.
      - Over 5 runs, every rate was at least 21% accepted and 33% rejected,
        far above the shared minimums of 6 and 18. Repeated words: 30.5–39.5%,
        with a minimum of 15.
    - **Mutations:** 7 of 7 caught, 3 of 3 runs each, every one by a
      property: the last equal word winning; a word that starts another
      word not accepted; no early rejection; no rejection for an empty word
      list; `charFold` keeping the last of several characters; `spanFold`
      checking only the first character of a chunk; empty chunks kept.
    - **Checks:** 179 examples, 0 failures: 3 stack runs and 1 cabal run.
      No warnings. fourmolu and 80 columns pass. Haddock coverage is 100%
      (`FillingFolds` 13/13).
  - [x] **R2.5c Combinators:** `orFold`, `eitherFold`, `validateFold`,
    `pairFold` and `listFold`.
    - Done 2026-12-09 (reviewed; `e16ea84`).
    - `orFold` steps both sides until one of them rejects. From then on it
      reads only the other side, through `mapReasons`, and keeps the
      rejected side's reason for the final message. So a rejected
      alternative costs nothing per chunk. When both accept, the left one
      wins. Two reasons are joined with `"; "`.
    - `eitherFold` is `orFold` over `Left <$>` and `Right <$>`.
    - `validateFold` runs its check only when the filling is looked at, so
      a filling that fails the check isn't rejected early. This is
      documented.
    - `pairFold` and `listFold` split at the first separator with
      `DT.break`. A part that isn't a filling when its separator arrives is
      rejected at once, through `rejectedFold`. After its separator, the
      pair's second part is `fmap` over the second fold. `listFold` reads
      one or more items, so the empty text is rejected with the item's
      reason.
    - New internal helpers: `rejectedFold`, `mapReasons` and `bothReasons`.
    - **Tests:** `foldChecks` with exact oracles:
      - `orFold`: a number, or the words `one`, `1` and `two`. `1` is both,
        so the number must win.
      - `eitherFold`: a number or a unit.
      - `validateFold`: at most 100.
      - `pairFold`: `4 week`.
      - `listFold`: comma lists.

      Each test has an exact test of whether a text can still be completed.
      There are 4 unit tests. `completesWithZero` is now a top-level helper.
      - The first pair generator made a valid pair only 4% of the time, so
        the oracle check failed on coverage (the fold agreed with the
        oracle in every test). It now draws a number and a unit most of the
        time: 39–45% valid.
      - Over 5 runs, the lowest rates were 11.6% accepted (`listFold`) and
        29.8% can't, at least twice the shared minimums of 6 and 18.
    - **Mutations:** 8 of 8 caught, 3 of 3 runs each, every one by a
      property:
      - `orFold`: the right side winning; rejecting when only one side
        rejects; not rejecting when both do.
      - `validateFold` rejecting early.
      - `pairFold`: an incomplete first part not rejected; the separator
        passed to the second fold.
      - `listFold`: items reversed; only one separator handled per chunk.
    - **Checks:** 198 examples, 0 failures: 3 stack runs and 1 cabal run.
      No warnings. fourmolu and 80 columns pass. Haddock coverage is 100%
      (`FillingFolds` 19/19).
  - [x] **R2.5d Exact decimals and clock durations:** `decimalFold` and
    `clockFold`.
    - Done 2026-12-09 (reviewed; `045008b`).
    - **Shared digits:** the 19-digit block arithmetic moved out of
      `digitsFold` into `Magnitude`, with `noDigits`, `pushDigit`,
      `magnitudeValue` and `digitValue`. `digitsFold`, `decimalFold` and
      `clockFold` all use it, along with `withSign`. The 64k-digit
      `integerFold` benchmark is unchanged: 117 MB and 0.02 s (118 MB
      before).
    - **`decimalFold`:** an optional `-`, digits, and an optional `.` and
      digits. It rejects `5.`, `.5`, `+3` and exponents. All the digits go
      into one `Magnitude` that also counts the digits after the point. The
      value is `withSign … % 10 ^ fractionLength`, built only when it is
      looked at.
    - **`clockFold`:** `ss`, `m:ss` or `h:mm:ss`, as seconds.
      - The first field has any number of digits.
      - Each later field has exactly two digits, and its tens digit must be
        0–5, checked on that digit.
      - A fourth field is rejected at its `:`.
      - Messages: `expecting a digit from 0 to 5`, `expecting ':' or the
        end`.
    - **Tests:** `foldChecks` for both folds.
      - `decimalFold`'s oracle splits at the point and reads one `Integer`
        over a power of 10. Its texts are the number texts plus decimals of
        up to 25 digits on each side, with some near-miss endings.
      - `clockFold`'s oracle splits at `:`. A clock text can still be
        completed when adding `""`, `0` or `00` makes it valid.
      - Unit tests for the messages, and for a 48-digit decimal that spans
        three blocks.
      - **Generator gaps fixed:**
        - At first, decimals were rejected only 23–33% of the time, too
          close to the minimum of 18. The near-miss endings and a 2:1 mix
          with the number texts raised it to 38–49%.
        - Valid clock texts whose last field is cut short were rare, so the
          oracle caught a mutation that accepts them in only 2 of 3 runs.
          The generator now also gives structured clock texts with 1 or 2
          characters cut off the end, and the oracle catches that mutation
          in 5 of 5 runs.
      - Rates over 5 runs: decimals at least 38% rejected and 51% accepted;
        clock at least 34% can't and 39% accepted.
    - **Mutations:** 8 of 8 caught, 3 of 3 runs each:
      - a 20-digit block, which overflows;
      - the fraction counting one digit too many;
      - `5.` accepted;
      - the decimal's sign dropped;
      - a tens digit of 6 allowed;
      - four clock fields allowed;
      - clock fields joined in base 100;
      - a later clock field of fewer than two digits accepted (see above).
    - **Checks:** 206 examples, 0 failures: 3 stack runs and 1 cabal run.
      No warnings. fourmolu and 80 columns pass. Haddock coverage is 100%
      (`FillingFolds` 22/22).
- [x] ~~R2.6 A rejected fold skips its input~~: folded into R2.9
  (2026-12-10); `test_stoppedSkipsStep` checks it. Added 2026-12-09, from
  R2.5.
  - **Finding:** once a fold built by `foldFilling` rejects, `foldMore`
    still calls the step on every later chunk. Most steps are
    `DT.foldl' readCharacter`, which walks every character of a rejected
    state and leaves it unchanged, so each later chunk costs O(length of
    the chunk) for nothing. The matcher stops at the first rejection, so
    only code that feeds a fold directly pays this. That includes the
    combinators: `orFold` stops stepping a rejected side, but
    `pairFold` before its separator and `listFold` within an item still
    step a rejected inner fold.
  - **Fix (sketch, to be proposed):** in `foldFilling`, look at the
    rejection once per state. Once it is `Just`, `foldMore` returns the
    same fold without calling the step. The law "a rejection is final"
    already allows this. Each later chunk then costs O(1).
  - **Check:** the folds keep their laws, so the existing properties must
    still pass.
    - A new test: a fold whose step fails loudly (`error`) when it is given
      a rejected state must survive being fed more text after it rejects.
      This makes skipping the step observable, so `/mutation-check` can
      check it.
  - **Measure:** feed a rejected `naturalFold` 1 MB of further text, one
    chunk and many chunks, before and after the change.
- [x] **R2.7 One fold per hole in `matchIncrementalWith`.** Added and
  proposed 2026-12-09; done 2026-12-09 (reviewed; `056f248`).
  - **Decisions** (yours):
    - `matchIncrementalWith :: HExp text filling -> (Natural -> FillingFold
      filling) -> Text -> IncResult text filling`. Hole `n` is read by
      `holeFold n`, started fresh when the match reaches the hole.
    - A hole with no fold gets `rejectedFold reason`, now public. It moved
      from `FillingFolds` into `HExpInternal` and is exported by `HExp`.
      The type is not `Maybe`. The match fails with `hole n: reason` as
      soon as it reaches the hole.
    - `HoleFilling`'s `fillingFold` stays a single fold, and
      `matchIncremental` passes it as `const`.
    - Dropping combinators is deferred to R2.8.
  - **Tests:** every existing call passes `const fold`. `stepResults` and
    `feedAll` take `Natural -> FillingFold Text`.
    - Unit tests `test_matchFoldPerHole` (`rejectZFold` on hole 2 only)
      and `test_matchNoFoldForHole` (it fails on `a1b`, before the end of
      the input).
    - `prop_foldPerHole`: a sublist of the holes of `genFilledInput` get
      `rejectedFold`. The match fails at the first of them in schema
      order, and with none it reads every filling. Measured over 3 runs:
      a later hole rejected 37–43%, no hole rejected 14–16%. The minimums
      are 20 and 7.
  - **Mutations:** 3 of 3 caught, in 3 of 3 runs each:
    - `holeFold 1` and `holeFold (hole + 1)`: all three tests fail;
    - `holeFold (min hole 4)`: wrong only for large indices, caught by
      the property alone.
  - **Checks:** 209 examples, 0 failures: 3 stack runs and 1 cabal run.
    No warnings. fourmolu and 80 columns pass. Haddock coverage is 100%.
- [x] **R2.8 Fewer `FillingFolds` combinators.** Added 2026-12-09, from
  R2.7; deferred. Closed 2026-12-18 with no change (your call).
  - Now that each hole has its own fold, see which combinators are still
    needed: `orFold`, `eitherFold`, `pairFold`, `listFold`.
  - Finding (from reading the code; nothing measured): the use R2.7
    removed, different kinds across holes, needs no combinator: `fmap` per
    hole (`Left <$> naturalFold`, `Right <$> clockFold`) does it. Inside
    one hole each combinator still does what nothing else does: an
    alternative (`orFold`, a number or `none`); an optional compound part
    (`pairFold` inside `orFold`, as in `durationHoleFold`, `create$1()
    program`: holes can't be optional); a varying count (`listFold`,
    `1,2,3`). `eitherFold` is one line over `orFold` and `fmap`, kept as a
    convenience: removing it would break users (a PVP major version) for
    about three lines.
- [x] **R2.9 The fold decides where its hole ends.** Done 2026-12-10
  (reviewed; `ee6804c`).
  - **Checks:** 214 examples, 0 failures: 3 stack and 3 cabal runs, about
    1.2 s each. No warnings. fourmolu and 80 columns pass. Haddock
    coverage is 100%.
  - **Mutations:** 7 of 7 caught, in 3 of 3 runs each: end at the
    shortest prefix; `orFold` always left; the matcher ignores
    `fillingEnded`; no finish at end of input; a rejected fold keeps
    stepping; `pairFold` accepts an early-ended first part; `listFold`
    rejects instead of ending.
  - **Found and fixed:** `listFold` looped when its first item was
    rejected and the rest began with a separator; the generators gained
    near misses (`genTrailing`) so every combinator reaches its end.
  - **Decisions** (yours):
    - A new field `fillingEnded :: Maybe (filling, Text)`: the filling,
      once the fold has ended, and the text it read past its end. Chosen
      over replacing `fillingRejected` with one sum-typed field, so the
      public API only grows.
    - Laws: an end is final (more text is appended to what is handed
      back), never both rejected and ended, and the text before the
      hand-back reads as the filling.
    - `foldFilling` keeps its signature and ends a fold at its longest
      complete prefix when it would reject; it rejects only with none.
      `runFold` and `fillingSoFar` keep their meaning.
    - The matcher feeds each piece to the fold and goes on from the text
      it hands back; at the end of input the filling ends there and the
      rest of the schema is finished. `breakOn`, `overlap` and the
      held-back text are gone; adjacent empty holes still fail.
    - Free text (`textFold`, `wholeFold`) never ends, so it reads to the
      end of input.
    - R2.6 is folded in: an ended or rejected `foldFilling` fold no
      longer calls its step.
  - Combinators: `orFold` ends at the longer reading (left on a tie);
    `pairFold` ends with its second part and rejects when its first part
    ends before the separator; `listFold` ends with an item, or at the
    items before a separator when the next item is rejected;
    `validateFold` checks the ended value.
  - Tests: the fold laws cover the end; every ready-made fold stops where
    a longest-prefix oracle says (`prop_promptStop`); R2.6's step test;
    the matcher's generated properties read each hole with
    `delimitedFold` (Test.Helpers), and M1.9 reads "respects `==` when
    folds end at delimiters"; new unit tests for a quoted name holding
    ` to `, `create program` / `create 4 week(s) program`, a partial
    `create 4 week`, and free text.
- [x] **R2.10 Hole indices become `Word`.** Added 2026-12-16, from P1
  (finding P1-1). Breaking.
  - Order: P1.0, then R2.10, R2.2, P1.1 onward.
  - First, a failing unit test for the trace in P1's finding 1, to confirm it.
  - `Natural` → `Word` across the public API and `NatMap`, with a bijective
    key conversion. To propose: an order-preserving one (flip the sign bit),
    so `keys` ascend in `Word` order; what becomes of `NatMap`'s name.
  - `genReachable` (and `genHExp`) also draw indices near `maxBound`. Add
    `fmap`/`plugAll` steps if `genReachable` lacks them; re-measure coverage.
  - `/mutation-check`: reintroduce the wrapping conversion; the large-index
    generator must catch it.
  - CHANGELOG.
  - **Done 2026-12-16 (reviewed; `76703df`).**
    - Bug confirmed first: `fillingInHole (filled 0 "x" +> filled (2^64)
      "y") 0` gave `Just "y"`; `filledHoles (filled (2^63) "x")` threw
      `arithmetic underflow`.
    - `type HoleIndex = Word` (exported by `HExp`); `NatMap` keeps its name,
      keys are `Word`; private `wordToKey`/`keyToWord` flip the sign bit
      (order-preserving bijection). `Natural`, `naturalToInt`,
      `intToNatural` are gone from `Data.NatMap`.
    - `holeIndexParser` uses `runFold (boundedFold @HoleIndex)`: no partial
      `read`; `$18446744073709551616()` is rejected.
    - Found during the change: `showAST` showed the raw `IntMap` keys; it now
      lists the maps through `NatMap.foldrWithKey`.
    - Generators: `genLargeIndex` (2^63 + k, maxBound - k), used by
      `genHExp` (1 in 10) and `genReachable` (2 in 10); a `plugAll` step;
      `genHExpNat`'s count is an `Int`, drawn by `arbitrarySizedNatural`.
      No `fmap` step (it changes the filling type).
    - Tests: `test_largeIndicesKeepKinds`, `test_parseIndexBounds`;
      `GeneratorsSpec` "an index >= 2^63 and a smaller one", measured
      67–75% (`genHExp`) and 54.5–61% (`genReachable`), minimums 33 and 27.
    - Mutations: 3 of 3 caught, 3 of 3 runs each: plain `fromIntegral` both
      ways (only the unit test catches it: no property checks key order);
      the top bit dropped (13 failures); `keyToWord` without the `xor` (25).
    - Checks: 216 examples, 0 failures, stack ×3 and cabal ×1; no warnings;
      fourmolu and 80 columns pass; Haddock 100%.
    - Names: short names on changed lines were renamed; older short names on
      lines that changed only through a neighbouring rename were left.
    - Added at your request: `>+>` lost its unused `HoleProps` argument
      (`IHExp text -> IHExp text -> IHExp text`); `+>` passes only the two
      structures. Its names were made descriptive. Internal only, so no
      CHANGELOG entry. Rechecked: 216 examples, 0 failures, stack ×3 and
      cabal ×1, no warnings.
    - Open (your call): `NatMap` is `type NatMap f = IntMap f`, so any
      `IntMap` function or `Show` on a `NatMap` sees the encoded keys. That
      is a trap the encoding made worse; a `newtype` would make it a
      compile error.
- [x] **R2.11 `NatMap` becomes a newtype.** Added 2026-12-16, from R2.10's
  open question (your call, during R2.2): done right after R2.2. Breaking.
  `type NatMap f = IntMap f` lets any `IntMap` function or `Show` see the
  encoded keys; an abstract newtype makes that a compile error.
  - **Done 2026-12-16 (reviewed; `8df3048`).**
    - Confirmed first (ghci): `show (NatMap.singleton 0 1)` printed
      `fromList [(-9223372036854775808,1)]`; `Data.IntMap.lookup 0` on it
      gave `Nothing`.
    - Decisions (2026-12-16, with you): `newtype NatMap value = MkNatMap
      (IntMap value)`, constructor hidden; instances `Show` (`Word` keys,
      `Data.Map`'s format and precedence), derived `Eq` (sound: the encoding
      is a bijection) and `Functor` (`fmap = map`; `HExp`'s `Functor` uses
      it). `(!)` stays exported, but its only use, `HExp`'s `show` on a
      plugged hole, now uses the filling the pattern already matched.
      `subset`, `diff`, `filter` left as they are (finding below).
    - Tests: `NatMapSpec` "agrees with Data.Map" (insert/delete/union/
      filterKeys/fmap steps against `Data.Map Word Int`, compared on `show`,
      `keys`, `size`, `null`, `!?`, `member`; 3+ entries measured 67–73%,
      minimum 35; a key >= 2^63 47–57%, minimum 24), and 4 unit tests (show
      order, show precedence, `==`, `/=`). `genIndex` moved from
      `NatSetSpec` to `Test.QuickCheckHelpers` as `genWordKey`, shared.
    - Mutations, all caught 3 of 3 runs: `show` with the raw `Int` keys (3
      failures); `delete` a no-op (10); `union` right-biased (1: only the new
      model property); `fmap` empties the map (3; "ignores its function"
      doesn't type-check); blind-spot probe, `filterKeys` dropping keys from
      2^63 up (14).
    - Checks: 225 examples, 0 failures, stack ×3 and cabal ×1; no warnings
      (forced rebuild); fourmolu and 80 columns pass; Haddock 100%;
      plan-reference check clean.
    - Finding, not fixed: `subset`, `diff` and `filter` in `Data.NatMap` are
      general `Foldable` list helpers, O(n·m), unused by the library (only
      `NatMapSpec`); released in 0.4.0.0, so a later task would deprecate
      them, then remove them.
- [x] **R2.12 Width-independent large-index tests (GitHub issue #14).**
  Added 2026-12-17. `genLargeIndex` and the specs hard-code 2^63 and
  64-bit digits; on a 32-bit `Word` (every wasm32 build) the generator
  gives 0–2 and several unit tests fail or check nothing. The library is
  width-independent.
  - Approved plan: `~/.claude/plans/vast-nibbling-flask.md`.
  - Decisions (2026-12-17, with you): `topBit`/`topBitIndex` defined once
    and exported from `Test.QuickCheck.HExp`; generic `genNearTopBit`,
    with `genLargeIndex` its `HoleIndex` instance, property-tested natively
    at `Word8`/`Word16`/`Word32`/`HoleIndex`; the real 32-bit run is R2.13.
  - Not run on 32 bits: the PR must say so and list the width-dependent
    tests.
  - **Done 2026-12-17 (reviewed; `464b954`, `b850527`).** Not run on 32
    bits; that is R2.13. GitHub issue #14 closed by you 2026-12-17.
  - Gaps from the rules check (2026-12-17, done after approval):
    - Trap, fixed 2026-12-17 (`b850527`): `topBit`,
      `genNearTopBit` and `GeneratorsSpec`'s `nearTopBit` compiled at signed
      types, and `nearTopBit` then expected the wrong value. Decision (with
      you): correct at any sign rather than forbidden. `topBit` is "the value
      whose only set bit is the top bit" (`minBound` when signed);
      `nearTopBit` computes it from `minBound`/`maxBound`; new tests at `Int8`
      and `Int`, and `topBit @Int8 == minBound`. Coverage 49–51% per branch
      at every width (minimum 25). Mutations, all caught 3 of 3: the five
      earlier ones, and a signed-only probe (`complement (shiftR (complement
      zeroBits) 1)`), caught only by the three signed tests. Checks: 235
      examples, 0 failures, stack ×3 and cabal ×1; no warnings; fourmolu, 80
      columns, Haddock 100%, plan-reference check and width grep clean.
    - Metatheory claim, for P1.1 to carry into
      `docs/metatheory/metatheory.tex`: the library is width-independent.
      `wordToKey` is an order-preserving bijection `Word -> Int` at every
      word width, and `boundedFold @HoleIndex` accepts exactly
      `[0, maxBound]` at every width. Status: conjecture. Covered at 64 bits
      only (`NatSetSpec`/`NatMapSpec` model properties, `test_parseIndexBounds`);
      32 bits is a gap until R2.13 runs.
      **Refuted 2026-12-17 by R2.13a** for `boundedFold`: on wasm32,
      `"$4294967296()"` parses as index 0 (`blockDigits = 19` assumes a
      64-bit `Word`). `wordToKey` is not implicated. The metatheory should
      state the corrected claim once R2.13b fixes the code.
      **Restated 2026-12-17 after R2.13b**: the digit folds hold a block in a
      `Word64`, so they read the same at every word width;
      `boundedFold @HoleIndex` accepts exactly `[0, maxBound]`; `wordToKey`
      is an order-preserving bijection at every width. Status: conjecture.
      Covered at 64 bits natively and at 32 bits by the wasm32 run (full
      suite); carry into the metatheory in P1.1.
      **Carried in 2026-12-17 (P1.1)**: the metatheory's "Word keys keep
      their order", "A digit block fits a 64-bit word" (proved on paper) and
      "Index reading is exact".
- [x] **R2.13 wasm32-wasi support.** Done 2026-12-17 (`30646fe`). Added 2026-12-17, from R2.12; wasm
  support is now a constraint (your call). Approved plan (split, toolchain
  choice, R2.13a): `~/.claude/plans/vast-nibbling-flask.md`. Enforced by
  local checks only, no CI (your call).
  - Decision (2026-12-17, with you): toolchain = ghc-wasm-meta's Nix flake,
    pinned to a commit of its GitHub mirror (`all_9_14`); hash-checked
    downloads, nothing deleted. Outside paths confirmed by the approval:
    `/nix/store` and `~/.ghc-wasm` (wasm cabal store). If the flake fails
    on aarch64-darwin, stop and choose again (no silent switch to
    `setup.sh`).
  - [x] **R2.13a Experiment** (scratchpad copy of the repo, no repo
    changes): install, build lib / `quickcheck` / test suite, probes
    (no `-threaded`; native `hspec-discover` on `PATH`), run the suite
    under `wasmtime` ×3; report here.
    - **Ran 2026-12-17; reviewed, committed in `30646fe`.** Repo at `b850527`, copied with
      `git archive` into the scratchpad; repo unchanged.
    - Toolchain: ghc-wasm-meta `6e9d734` (GitHub mirror, 2026-12-13, has
      `flake.lock`), `#all_9_14`; already in `/nix/store` before this task
      (build took 1 s), closure 6.7 GiB (incl. Node, Playwright, clang).
      `wasm32-wasi-ghc` 9.14.1.20261206, its cabal 3.18.2.0, wasmtime
      51.0.1. `~/.ghc-wasm/.cabal` (wasm cabal store) already existed, 1.8
      GB, with every dependency built; its Hackage index is 21 days old.
    - `lib:holeyexp`: builds (6 s), no warnings. `lens`, `extra` and the
      rest build for wasm32 (prior 3 confirmed).
    - `holeyexp:quickcheck`: builds (1 s).
    - Test suite, cabal file unchanged: fails, "could not execute:
      hspec-discover". The store holds `hspec-discover.wasm`: cabal builds
      build tools for wasm (prior 2 confirmed).
    - Probe 1, native `hspec-discover` on `PATH` (stack's), cabal file
      unchanged: all 11 test modules compile for wasm32; the link fails,
      `unable to find library -lHSrts-1.0.3_thr` (no threaded RTS; prior 1
      confirmed).
    - Probe 2, also without `-threaded -with-rtsopts=-N` (kept `-rtsopts`):
      builds and links, `holey-expression-test.wasm` 12 MB (3 s).
    - Run, `wasmtime` ×3: 3–4 s each (limit 30 s); **235 examples, 12, 13,
      12 failures**. Natively 0. All in number reading:
      `naturalFold`/`integerFold`/`boundedFold @Int`/`@Word`/`decimalFold`
      (oracle and "stops as soon as …"), the `Natural`/`Integer` round
      trips, unit "Long numbers: Integer, across blocks" (e.g.
      `9999999999999999999` read as `2313682943`), unit "decimalFold", and
      "an index up to maxBound": `parseHExp "$4294967296()"` gives index 0
      instead of failing.
    - **Cause, a library bug** (not a test bug):
      `src/Data/HoleyExp/FillingFolds.hs:167-169`, `blockDigits = 19`
      ("Any 19 digits fit in a 64-bit 'Word'"). On a 32-bit `Word` a
      19-digit block wraps silently; 9 digits is the safe block there.
      The index parser uses `boundedFold @HoleIndex`, so an out-of-range
      index silently becomes another index. Native tests can't see it.
    - Failure signal: `wasmtime <binary>` and `wasm32-wasi-cabal test
      --test-wrapper=wasmtime` exit 1 on failures, 0 on success; a filter
      that matches nothing ("0 examples") also exits 0, so check the count.
    - For R2.13b: (1) fix `blockDigits` for any width, with a test that
      catches it natively (e.g. the block word type as a parameter, tested
      at `Word32`); (2) `if arch(wasm32)` drop `-threaded
      -with-rtsopts=-N`; (3) `hspec-discover` for wasm builds: a native one
      on `PATH` works, how to provide it is to be proposed.
  - [x] **R2.13b Make it build and pass**: proposed from R2.13a's findings
    (likely `arch(wasm32)` conditionals in `holeyexp.cabal`).
    - **Done 2026-12-17** (`30646fe`). Approved plan:
      `~/.claude/plans/vast-nibbling-flask.md`.
    - Decisions (with you, via the plan): the digit block is a `Word64`
      (same width everywhere, so the native suite tests the wasm code
      path), not a width-derived `blockDigits`; `if !arch(wasm32)` around
      `-threaded -with-rtsopts=-N` (`-rtsopts` kept) and around
      `build-tool-depends: hspec-discover` (wasm builds take a native one
      from `PATH`). CHANGELOG "Fixed" entry added.
    - Native: stack ×3 and cabal ×1, 235 examples, 0 failures; no warnings;
      the cabal test binary's RTS way is `rts_thr` (condition false
      natively). fourmolu, 80 columns, naming, Haddock 100%, plan-reference
      check, `cabal check` clean.
    - wasm32 (`--builddir` in the scratchpad, stack's native
      `hspec-discover` on `PATH`): `build all` passes, no warnings (6 s);
      `test --test-wrapper=wasmtime` ×3: 235 examples, 0 failures, exit 0,
      2.8–3.9 s per run (before the fix 3.3–4.1 s with failures: no
      measurable `Word64` cost).
    - Mutations (`FillingFolds.hs`), each caught 3 of 3: a `Word32` block
      (21 failures natively, incl. "an index up to maxBound"), and
      `blockDigits = 20` (12 failures).
  - [x] **R2.13c Enforce it**: `make wasm`, a wasm step in `/verify`, the
    CLAUDE.md toolchain notes and contract (outside paths), README,
    CHANGELOG; ask about an experiments folder.
    - **Done 2026-12-17** (`30646fe`). Decision (with you): a tracked `experiments/`
      folder, now the contract's "Experiments folder".
    - `make wasm` (alias `w`): pinned flake `6e9d734#all_9_14` via `nix
      shell`, native `hspec-discover` from `stack build hspec-discover`,
      `--builddir=dist-wasm`, `test --test-wrapper=wasmtime`. `\#` expands
      correctly under GNU Make 3.81. From an empty `dist-wasm`: 18 s, 235
      examples, 0 failures. With one unit test broken (scratch copy):
      exit 2, FAIL.
    - `.gitignore`: `dist-wasm`. `/verify`: new step 3 (wasm32, once);
      later steps renumbered. CLAUDE.md: three builds, `make wasm`, the
      32-bit rule in Style, `dist-wasm` and `experiments/` in Layout;
      contract Build/Test/Generated/Experiments folder updated, confirmed
      outside paths `/nix/store` (through `nix`) and `~/.ghc-wasm/.cabal`;
      Releases gains "`make wasm` passes". README Building and CHANGELOG
      Added entries.
    - `experiments/wasm32-number-folds/`: README (standalone) and 13 logs,
      scrubbed of the home and scratchpad paths (grep clean), named `.txt`
      because `.gitignore` ignores `*.log` (deviation from the plan's
      wording, which kept them as logs). Not in the sdist
      (`cabal sdist --list-only`).
    - `/verify`: stack ×3, cabal ×1, wasm ×1 all 235 examples, 0 failures
      (wasm 3.0 s); no warnings; fourmolu, 80 columns, naming clean; no new
      modules. Plan-reference check clean.
- [x] **R2.14 `plugSome` returns `HExp`.** Done 2026-12-17: reviewed by you
  (`0161eb6`). Added 2026-12-17, from P1.3b
  planning: `plugSome` never returns `Nothing` (its fold starts at `Just`
  and every step is `pure`), so `Maybe` is a trap. Breaking; your call to
  fix it before P1.3b. Its approved plan was in
  `~/.claude/plans/vast-nibbling-flask.md`, since overwritten by R2.15's.
  - Implemented 2026-12-17. `plugSome` folds with
    `L.foldl'` over the ascending empty indices; generators drop
    `fromMaybe`/`keep` around it (locals renamed). Spec `HExpInternalSpec`
    "plugging": two properties over `genReachable` plus the unit test
    "plugSome gives its function the empty holes ascending". Coverage
    measured 44/47/77/64%; minimums 22/23/38/32. CHANGELOG Changed entry,
    breaking.
  - Checks: stack 238/0 ×3, cabal 238/0, wasm 238/0 (3.8 s), metatheory
    and rocq (31 closed) pass; fourmolu, 80 columns, naming and
    plan-reference checks clean; haddock 100% (its five warnings are
    pre-existing, not in the diff). Mutations (plug nothing, descending
    list, fold over every hole, first empty hole only) each caught 3/3.
  - Findings: `plugAll`/`commitAll` used lazy `foldl`; `fromHoleIndexList`
    unused. Both rolled in (below).
  - Rolled in at your request: the five haddock warnings, all in
    `FillingFolds.hs` docs: `t'Data.Word.Word8'` (not imported; type
    anchor), `t'Magnitude'` (type vs constructor), escaped quotes in
    `alternatives`' `@…@`. Stack and cabal haddock: no warnings, 100%.
  - Rolled in at your request, plan approved 2026-12-17: the findings.
    - Correction: the note above that `plugSome`'s `foldl'` holds no thunk
      chain was wrong. `HoleProps`'s fields were lazy, so `foldl'` forced
      only `MkHProps`, and each field kept a chain of pending updates.
    - Decision: `HoleProps`'s three fields are strict (`!`). With
      `NatSet`/`NatMap` over spine-strict `IntSet`/`IntMap` (containers
      0.7), WHNF of the props is its three trees. Values stay lazy.
    - Decision: `commitAll` is one `M.union` (filled wins, as `insert`
      did), O(f+p). `plugAll` is `traverse` (stops at the first missing
      filling), then `M.fromList` + `M.union` and the empty set cleared.
      `plugSome` keeps its `foldl'`.
    - `fromHoleIndexList` deleted (never public, partial; no CHANGELOG
      entry, as for other internal changes).
    - Tests: "plugAll plugs every empty hole or fails" (covers 17/14/7,
      measured ~35/28/15%) and "commitAll plugs exactly the filled holes"
      (32, measured 65–74%); `genFillingsFor`, `genChosenFillings` and
      `holeSummary` lifted to the spec's top level. Five mutations
      (guard dropped, missing filling skipped, empties not cleared, filled
      not cleared, union left out) each caught 3/3.
    - Metatheory: conjecture "Plugging and committing" (`conj:plugging`)
      with the laws of `plugSome`, `plugAll` and `commitAll` over
      Reachable, tests named, Rocq none; summary row.
    - Experiment `experiments/strict-hole-props/` (200 000 holes, stack,
      `+RTS -s`): max residency about halves for build, plugSome,
      plugAll and commitAll (86/77/73/82 MB → 45/42/38/40 MB); commitAll
      allocation halves.
    - Checks: stack 240/0 ×3, cabal 240/0, wasm 240/0 (3.3 s), metatheory
      (only the two pre-existing underfull boxes), rocq (31 closed),
      fourmolu, 80 columns, naming, plan references, haddock: clean.
    - New finding, not fixed: the `Show (HExp …)` instance folds a run
      with a lazy left `foldl` of `String` appends, quadratic in the run's
      length, and calls `error` on an undefined index. Now R2.15.
- [x] **R2.15 `Show (HExp …)`: linear and total.** Done 2026-12-17
  (`6b0e39b`, reviewed). Added 2026-12-17, from
  R2.14's finding; your call to do it next, after R2.14's review and
  before P1.3b resumes. Approved plan (fourth draft):
  `~/.claude/plans/vast-nibbling-flask.md`.
  - Decisions (with you, via the plan):
    - an undefined index is shown as `$i?`, which `parseHExp` rejects;
      ruling it out by construction (kinds stored in the structure) was
      costed at O(N) per fill and rejected;
    - one classifier, `holeKind` (lifted from `normalForm`), and one flat
      walk, `Piece`/`expressionPieces`, shared by `show` (one
      `concatMap`) and `renderA` (one `mconcat`); `render` and
      `renderWith` were quadratic in runs on `Text` too, and are fixed by
      the same walk;
    - every new or touched definition documented, `normalForm`'s locals
      renamed.
  - Departures from the plan's sketches: `@parseHExp@` in plain text (the
    sketch's link can't resolve from `HExpInternal`); `forall` on
    `expressionPieces`; a typed `parsedBack` local in the undefined-index
    test; `NormalFormSpec`'s whole import block moved to the house layout;
    the experiment program written fresh and timed with
    `getMonotonicTime` after forcing the build, "before" re-measured with
    it.
  - Tests: unit tests "a run with every kind of hole" (`TextSpec`),
    "holes across runs, in order" (`HExpInternalSpec`), "show marks an
    undefined index, and the parser rejects it" (`NormalFormSpec`). Seven
    mutations (run reversed, filled/plugged swapped, plugged shown as
    `$i(f)`, filling escaped as chunk, chunks dropped, placeholder under
    `FilledAsPlugged`, `$i?` → `$i()`) each caught 3/3.
  - Experiment `experiments/show-render-cost/`: `show` on one run 37.3 s →
    0.005 s at 80 000 holes; `render` on many runs 4.79 s → 0.028 s at
    160 000; every case linear after.
  - Metatheory: section "Cost" with design facts "Showing and rendering
    are linear" (cost a gap, measured by the experiment) and "Showing an
    undefined index"; references to text 2.1.3 (source and docs) and
    ghc-internal 9.1003.0, all fetched 2026-12-17. Cabal's build also uses
    text 2.1.3; its base 4.22 list instance was not read.
  - Checks: stack 243/0 ×3, cabal 243/0, wasm 243/0 (3.2 s), metatheory
    (only the two pre-existing underfull boxes), rocq (31 closed),
    fourmolu, 80 columns, naming, plan references, haddock: clean.
  - Also done: "Everything is documented" added to the global
    `engineering.md` (documentation says what; inline comments say only
    why), with the global and project CLAUDE.md lines to match (project
    CLAUDE.md is gitignored, so that change is local).
  - Finding still open: `caseHole`'s `UndefHole` branch repeats all three
    lookups (six on that branch).
  - The instance (`src/Data/HoleyExp/HExpInternal.hs`, `instance … Show
    (HExp text filling)`) shows a run with `foldl (\acc hindex -> acc <>
    …) "" holeIndexList`. The appends nest to the left, so each hole
    copies the text shown so far: O(k²) characters copied for a run of k
    holes, and a lazy fold that builds k thunks first. Across runs it
    recurses through `show (HExp rest hprops)`, which nests to the right
    and is fine.
  - Its `UndefHole` case calls `error "unrecognized hole index: …"`. Under
    the invariants (every index in the structure is defined in the
    props) it is unreachable from the public API, but `show` is partial
    on any expression that breaks them.
  - To decide in the proposal: how to make it linear (a right fold, or
    `showsPrec`/`ShowS` so runs compose without copying); what a total
    `show` prints for an undefined index, or whether the case can be
    ruled out by construction; whether `Show (IncResult …)` and the
    other renderers (`render`, `renderWith`) share the problem or code
    that the fix should reuse; the cost of each option; the tests (a
    property that `show` agrees with the current output on
    `genReachable`, and a check that a long run is linear, measured as
    in `experiments/strict-hole-props/`).
- [x] **Export `genIndexPool`.** Added and done 2026-12-28 (your request,
  from the offers in the handoff; reviewed; nightly pending).
  - `Test.QuickCheck.HExp` exports `genIndexPool :: Gen [HoleIndex]`, the
    few indices that the holes of one expression draw from. Its code is
    unchanged. Its Haddock no longer links private functions, and says
    that the pool is never empty and that an index can occur twice.
  - Decision: `genPooledIndex` and `genSmallCount` stay private, since
    `elements` draws safely from a pool that is never empty.
  - Test: `prop "genIndexPool"` (`GeneratorsSpec`), at least 1 index and
    at most `max 1 size`. Covers, measured and minimum: an index with its
    top bit set and a smaller one 49.5/24, 4+ indices 47.2/23, a single
    index 37.1/18. `mixesTopBit` is `largeIndex`'s local test, moved to
    the top level so that both share it.
  - Mutations, each caught 3/3: a pool that can be empty, one index over
    the size (1 draw in 10), small indices only, one index repeated.
  - Checks: stack 377/0 (731 s); `make d` has no haddock warnings;
    fourmolu, 80 columns and plan references clean. Skipped: wasm
    (nothing depends on the word width), metatheory and rocq (nothing
    they check changed).

## P1: Rocq proofs of the main properties

### Context

Soundness (no two empty holes adjacent in a normal form, no undefined
index) is only QuickCheck-tested (`prop_noEmptyRun`). It rests on three
invariants the `HExp` constructor doesn't enforce: maximal runs, one kind
per index, structure and props agree. Goal: prove in Rocq that soundness
holds for every `HExp` the public API can build, then the monoid laws, the
hole-kind laws, and the `allHoles`/`update`/`decompose` laws.

### Decisions (2026-12-16)

- Branch `claude-dev`. Contract: any branch but `main`; confirm the branch
  at the start of each task; never write on `main`.
  - 2026-12-17 (your call): the branch is confirmed once per session, at
    sign-on (`/signingon`), not at every task. The project's
    `check-branch.sh` SessionStart hook is removed: the global
    `session-start.sh` already reports the branch, and the contract
    keeps "never write on `main`".
- Hole indices become `Word` (R2.10), fixing finding 1.
- Metatheory: `docs/metatheory/metatheory.tex`, standalone; a contract field.
- Soundness first; then monoid laws, hole-kind laws, allHoles/update/
  decompose, all in this milestone.
- "Public API" is `Data.HoleyExp.HExp` and `Data.HoleyExp.Text`, including
  the matcher's `incSchema`/`incPrefix` views (built with the constructor).
- 2026-12-18 (your call): `Data.HoleyExp.HExpInternal` stays in
  `exposed-modules`, though it lets users build unlawful folds with
  `endedFold` and `rejectedWith`. Reversed the same day (your call):
  P1.16 moves it to `other-modules`, and the tests compile its source.
- 2026-12-18 (your call): `test/Test/Helpers.hs` may be changed, and
  mutated by `/mutation-check`, when that makes tests better. The
  contract's "Never mutate" line now names it (you approved the edit).
- 2026-12-19 (your call): `/verify` runs stack once, not three times;
  the stack, cabal and wasm runs are the three runs a green suite needs,
  since each draws its own random cases. Recorded in the verify skill,
  `CLAUDE.md`'s Tests section and `~/.claude/rules/haskell-testing.md`
  (runs on different builds of one tree each count).
- 2026-12-19 (your call): the suite's run time is accepted as it is
  (rare covers make checkCoverage run 800–1600 tests); no further work
  to speed it up. The 300 s watchdog stays.
- 2026-12-19 (your call): a Rocq proof of `lem:prefix-fold-lawful` is
  taken, as P1.18.
- 2026-12-24 (your call): `orFold`'s law-6 break (its end can come from
  the right fold while the left fold's whole reading there is a filling)
  is split off as P1.17a4e. Until then `orFold` and `eitherFold` are
  claimed lawful only when the left fold keeps its fillings.
  - 2026-12-24 (your call): P1.17a4e keeps the left fold's history and
    settles the right fold's end, so `orFold` and `eitherFold` are now
    claimed lawful over any lawful folds.
- 2026-12-24 (your call): the stack, cabal and wasm full suites all run
  in the background, at once, since they have got slower (before, only
  wasm did). Recorded in `/verify` ("Steps 1 to 3 run in the
  background") and in project memory; the global rule against
  backgrounding slow runs is unchanged.
  - 2026-12-24 (your call, at sign-off): made global instead. The
    global engineering rule now says to run full suites in the
    background; `/verify` points to it, and the project memory is
    removed.

### Findings (2026-12-16; from reading the code)

1. **Index keys wrap.** `naturalToInt = fromInteger . toInteger`
   (`NatMap.hs:75`) is modulo 2^64, so two indices can share a key.
   - Hand trace: `update (filled 0 "x" +> filled (2^64) "y") (2^64)
     Nothing` leaves index 0 in the structure but undefined in the props:
     breaks soundness (`NUndef`), `prop_propsAgree`, and `show` (`error`).
   - `intToNatural` of a negative key (index ≥ 2^63) underflows:
     `filledHoles (filled (2^63) x)` crashes.
   - `normalForm`'s relabelling table collides the same way; a `NatSet`
     over `IntSet` (R2.2) would inherit it.
   - Fixed by R2.10 (indices are `Word`, with a bijective key).
2. `genReachable`'s indices are ≤ `size`, so tests never reach 2^63.
   R2.10 added `genLargeIndex` (2^63 + k, maxBound − k); the range
   between was filled by P1.17f's T3 (2026-12-25).
3. `>+>`'s `HoleProps` argument was unused; removed in R2.10.
4. `HExpInternal` is exposed (hidden from Haddock only); the theorem covers
   users of `HExp`/`Text` only. Since P1.16 it is hidden, so users can't
   import it.
5. Guess: soundness needs no monoid law, only the boolean
   `(== mempty)`; the laws are needed from P1.7. Confirmed: `Soundness.v`
   proves it with no law of the text type.

### Approach

- **Setup.** Rocq 9.3.0 (Homebrew) with `Stdlib` (probe compile of `List
  Arith Lia FMapAVL MSetAVL` passed); no other libraries.
  `rocq/_RocqProject` (`-Q theories HoleyExp`), `rocq/theories/*.v`;
  generated `rocq/Makefile.rocq`, `.vo`, `.glob` gitignored. Makefile
  targets `make rocq` and `make metatheory` (approved with this plan).
  `/verify` gains both and the `Print Assumptions` check. Not in the sdist.
- **Text.** A `Section` over `text`, `append`, `unit`, `isUnit : text ->
  bool`. Monoid laws are section hypotheses only where needed (P1.7 on), so
  they become premises, not axioms.
- **Index.** `N` (`N.eq_dec`, `N.leb` for `L.insert`): after R2.10 indices
  are only compared and fresh ones made from 0, so `N` over-approximates
  `Word`.
- **Maps/sets.** Own model: key-sorted association list (sorted list for
  the set) with only the operations used (`insert`, `delete`, `!?`,
  `member`, left-biased `union`, `filterKeys`, `keys`, `map`, `size`,
  `null`); `FMapInterface` lacks `union`/`filterKeys`. Axiom of the model:
  `IntMap`/`IntSet` meet the same spec with `Word` keys. No theorem depends
  on `keys` order.
- **Translation** (`HExp.v`): `HoleProps`, `union`, `restrictHP`, the
  `emptyHole2Filled` family, `caseHole`, `IHExp`, `HExp`, `>+>`, `+>`,
  `chunk`, `empty`, `filled`, `plugged`, `emptyExp`, `holeRuns`,
  `holeIndices`, `decompose`, `NHole`, `NExp`, `normalForm`, `update`,
  `place`, `plug`, `commit`, `plugAll`, `plugSome`, `commitAll`, `fmap`,
  `sepHExpsBy`, `betweenHExp`. Not `Show`, rendering, `TextLike`, folds.
- **Fidelity.** Rocq names follow Haskell; where a shape differs (`merge`
  is made structural) a lemma proves the Haskell equations. The metatheory
  has a translation table (design facts).
- **Invariants** (`Reachable.v`): `RunsMaximal`, `KindsDisjoint` (NoDup
  empties, one kind per index), `PropsAgree`; `WellFormed` is all three.
  `Reachable` has one constructor per HExp-producing public operation
  (`chunk`, `empty`, `filled`, `plugged`, `+>`, `update`, `place`, `plug`,
  `commit`, `plugAll`, `plugSome`, `commitAll`, `fmap`, the rest of a
  `Compose`, matcher views); one preservation lemma each. Reducible ones get
  a lemma or a design fact: `mempty`, `Empty`, `<>`, `mconcat`,
  `fromString`, `Chunk`; `sepHExpsBy`, `betweenHExp`, `bracketHExp`,
  `braceHExp` (given reachable `toHExp`); `parseHExp` builds only with
  `chunk`, `+>`, `empty`, `filled` (`Text.hs:259-269`).
- **Matcher views** (`Matcher.v`): abstract states (schema, `context`,
  `prefixProps`, `schemaProps`, position) and transitions mirroring
  `node`/`holes`/`next`/`filledWith`/`stillEmpty`; `lit`, `scan` and the
  folds only choose transitions. Lemmas: reachable states keep a state
  invariant; `chunkView`, `runView`, `tentativeViews` of such a state are
  `WellFormed`. Design fact: every `IncResult` view is one of these
  (`genWithViews` tests it).
- **Soundness** (`Soundness.v`): `Reachable e -> NoUndefined (normalForm e)
  /\ NoAdjacentEmpty (tokens (normalForm e))`, `tokens` as in the test with
  `isUnit` for `DT.null`. `Assumptions.v` prints the assumptions; only the
  listed axioms may appear.
- **Metatheory**: the model in mathematical terms, the translation table,
  the axioms, the design facts, and each claim (T1 soundness, L1–L15
  preservation, M1–M2 matcher, T2 monoid laws, T3 hole-kind laws, T4
  allHoles/update/decompose) with status, Rocq status, covering properties
  and the conjectures it rests on. Never refers to this plan.
- **QuickCheck cover** (reused): `prop_runsMaximal`, `prop_propsAgree`,
  `prop_noEmptyRun`, `genWithViews` (`NormalFormSpec`);
  `prop_kindsDisjoint`, `prop_rightWins`, `prop_leftSurvives`,
  `prop_allHoles`, `prop_updateRoundTrip`, `prop_decomposeKinds`,
  `prop_associativeCompose`, `prop_identityCompose` (`HExpInternalSpec`).

### Verification (each task, as it applies)

- `make b`, `make t` (several runs), `cabal build all`, `cabal test`, under
  `timeout`; fourmolu; 80 columns.
- `make rocq` with no `Admitted`; `Print Assumptions` lists only the
  documented axioms. `make metatheory` with no errors or undefined
  references.
- Grep changed files for section signs, task ids and "plan".

### Tasks

- [x] **P1.0 Contract and branch rule.** Done 2026-12-16 (reviewed).
  Contract: "Working branch: a topic branch, never `main`; confirm
  it with the user at the start of each task. Never write on `main`: no
  edits, no commits." `.claude/hooks/check-branch.sh`: on `main` warn and
  never write, otherwise report and ask to confirm (checked in a scratch
  repo on `main`, a topic branch and a detached HEAD). The memory
  `work-on-harley-dev` became `confirm-branch-never-main`.
  - Decision (2026-12-16): the "Metatheory file" field and the Rocq build
    lines move to P1.1, because the file and the make targets don't exist
    yet.
- [x] R2.10, then R2.2 (in R2). Done 2026-12-16 (`76703df`, `c6d18dc`).
- [x] **P1.1 Metatheory document and build, soundness core.** Done
  2026-12-17 (`42e9c32`, reviewed). Approved plan:
  `~/.claude/plans/vast-nibbling-flask.md`.
  - `docs/metatheory/metatheory.tex`; `make metatheory` (latexmk `-pdf
    -Werror -halt-on-error`, out-dir `docs/metatheory/build`, gitignored);
    `/verify` step 4; contract "Metatheory file", Generated, commands and
    layout in CLAUDE.md.
  - Claims: axiom (word-keyed maps); design facts (derived operations,
    `Text` units); proved on paper: "Merging leaves no adjacent empty
    holes", "Well-formed expressions are sound", "A digit block fits a
    64-bit word"; conjectures: "Composition keeps the invariants" (leaves,
    `+>`, rest, fmap), "Public expressions are well-formed" (gap: no model
    yet of update, place, plug, commit, commitAll, plugSome, plugAll and
    the matcher views), "Word keys keep their order", "Index reading is
    exact"; theorem "Soundness" holds once "Public expressions are
    well-formed" does. All Rocq status none.
  - Decisions (2026-12-17, your answers): the Rocq build moves to P1.2;
    P1.1 states only the soundness core. Finding: soundness of a
    well-formed expression needs only RunsMaximal and PropsAgree, not
    KindsDisjoint and no monoid law (confirms P1 finding 5).
  - Checks: `make metatheory` exit 0 in about 1.3 s (3 pdflatex passes),
    no LaTeX warnings, 8 pages. Failure signal, in scratchpad copies: an
    undefined `\ref` and an unclosed environment each exit 2 (`-Werror`
    fails the last pass's undefined reference; no `grep` fallback needed).
  - Claims still to add, each with the task that proves it: the models of
    the remaining operations and their preservation (P1.4), matcher views
    (P1.5), monoid laws up to `==` (P1.7), hole-kind laws (P1.8),
    `allHoles`/`update` round trip/`decompose` kinds (P1.9), matcher
    behaviour and rendering (P1.10).
- [x] **P1.2 Rocq build, map and set model**: `rocq/_RocqProject`,
  `make rocq`, `.gitignore` for the Rocq outputs, the `Print Assumptions`
  check and its `/verify` step, the contract's Rocq build line; then
  `NatMap.v` with spec lemmas.
  Done 2026-12-17 (`64c46db`, reviewed).
  - `rocq/theories/NatMap.v`: sorted association list in a record whose
    invariant is a `bool` (`ascendingKeys`, every key below every later
    one), so map equality is `=` with no axiom (`UIP_dec bool_dec`);
    `extensionality`. Operations: empty, lookup (`!?`), member, insert,
    filterKeys, delete (= filterKeys), union (left wins, by inserting the
    left entries), keys, size, null, map. 12 specification lemmas.
  - `rocq/theories/NatSet.v`: `NatMap unit`; 11 lemmas, all from the map's.
  - `rocq/Assumptions.v`: 23 `Print Assumptions`, all "Closed under the
    global context".
  - `make rocq` (phony: the folder shares its name), with
    `--no-rocq-package-warning` in `_RocqProject` (Rocq 9.3.0 deprecates
    omitting `--rocq-package`). Clean build about 1.4 s.
  - Failure signal, in scratchpad copies: `Admitted`, an `Axiom`, a
    classical axiom imported from Stdlib (caught only by Print
    Assumptions), and a proof error each exit 2.
  - Metatheory: axiom reworded and linked to the model; new section "The
    Rocq development"; design facts "Indices in the Rocq model" and
    "Translation of the maps and sets"; lemma "The map and set model meets
    its specification" (proved in Rocq).
  - Decisions (2026-12-17): representation (b), record with a `bool`
    invariant; sets are maps to `unit`; indices are `N`; `member` matches on
    `lookup` (Stdlib has no `isSome`).
  - For P1.3: the translation table lives in the metatheory's design fact
    "Translation of the maps and sets"; extend it there.
- [x] **P1.3 Translate the structural core** (`HExp.v`): equation lemmas,
  translation table. Split 2026-12-17 before any code (about 30
  definitions), along the line the metatheory already draws.
  - [x] **P1.3a Structure and normal form.** Done 2026-12-17 (`ebee5cb`,
    reviewed).
    - `rocq/theories/HExp.v`: `TextMonoid` class (append, unit, `isUnit`;
      no laws); `NonEmpty` as head and tail; `HoleProps`, `restrictHP`,
      `union`, `caseHole`, `IHExp`, `HExp`, `composeStructure` (`>+>`),
      `compose` (`+>`), the leaves, `emptyExp`, `holeRuns`, `holeIndices`,
      `decompose`, `fmap`, `NHole`, `NExp`, `mergeAfter`/`merge`,
      `normalForm` (the Haskell `where` clauses as `let`s).
    - Lemmas `merge_nil`, `merge_emptyEmpty`, `merge_otherwise` (the
      library's equations). Five `Example`s by `reflexivity` over
      `string`; their GHCi twins all print `True` (scratchpad
      `haskell-twins.ghci`).
    - `+>` and `>+>` have no Haskell fixity (so `infixl 9`); the Rocq
      notations are left-associative at level 50 (level 60 is already
      right-associative).
    - `rocq/Assumptions.v`: 31 lemmas, all closed. Metatheory: design fact
      "Translation of the structural core", lemma "The structural merge
      satisfies the library's equations" (proved in Rocq).
    - Not translated: `sepHExpsBy`, `betweenHExp` (the design fact
      "Derived operations" covers them); `==` waits for P1.7.
    - Finding, not fixed: `fromHoleIndexList` (`HExpInternal.hs:327`) is
      used nowhere in `src`, `quickcheck` or `test`; removing it changes
      the exposed internal API, so the user decides.
  - [x] **P1.3b Hole operations.** `emptyHole2Filled`, `filledHole2Empty`,
    `emptyHole2Plugged`, `filledHole2Plugged`, `update`, `place`, `plug`,
    `commit`, `plugAll`, `plugSome`, `commitAll`; their models in the
    metatheory, closing the gap "operations still to model".
    Done 2026-12-17 (`d5b57ca`, reviewed). Approved plan:
    `~/.claude/plans/precious-weaving-milner.md`.
    - Decisions (with you, via the plan): `NatMap.fromList` is modelled
      (a `fold_left` of `insert`), and the map axiom gains it; the hole
      operations get a design fact of their own ("Translation of the hole
      operations"), not rows in the structural-core table.
    - `HExp.v`: `traverseOption` (Stdlib has none; Rocq `Search` found
      nothing); the four moves; the seven operations through `caseHole`
      (section `HoleOperations`, no `TextMonoid`); `propsView`,
      `letterFor`, `onlyHoleOne`; ten examples. `NatMap.v`: `fromList`,
      `fromList_nil`, `lookup_fromList_snoc`, example
      `fromList_keeps_the_last_value`. `Assumptions.v`: 44, all closed.
      Every definition, `let`, lemma and example documented.
    - GHCi twins (scratchpad, `stack ghci holeyexp:lib` with
      `:module Prelude Data.HoleyExp.Text`, since stack ghci puts every
      library module in scope): all 11 print `True`.
    - Metatheory: definition "Hole operations" (moves, a table by kind,
      bulk operations); "Operations still to model" is the matcher views
      only; Reachable and the gap of "Public expressions are well-formed"
      updated; "Plugging and committing" stated over the model; axiom,
      "Translation of the maps and sets" and the map-model lemma gain
      `fromList`; design fact, summary row, assumptions list.
    - `fromList` semantics: docs' examples (containers 0.7, 0.8), then, at
      your request, the source read (raw `Data/IntMap/Internal.hs` and
      `Lazy.hs` by `curl`: `foldl'` of `insert`, which replaces) and cited
      as `[containers-src]`; unit test "fromList keeps a repeated key's
      last value" (`NatMapSpec`); mutation (first value wins) caught 3/3
      by it and by "agrees with Data.Map". Measured: 77% of that
      property's cases (10 000, sizes 0–99) hold a union repeating a key.
    - Checks: stack 244/0 ×3, cabal 244/0, wasm 244/0 (3.1 s), metatheory
      (only the two pre-existing underfull boxes), rocq (44 closed),
      fourmolu, 80 columns, names, plan references: clean.
    - Draft plan, presented 2026-12-17 and deferred for R2.14 (your call):
      translate the four props transitions and the seven operations into
      `HExp.v` (same names and clauses, through P1.3a's `caseHole`; local
      `pf`/`acc`/`fHP`/`plugFun'`/`hprops'` renamed, recorded in the
      translation table); worked examples with GHCi twins (update
      fills; update of a plugged hole is None; place keeps the old
      filling; commit plugs; plugAll plugs all and fails on a filled
      hole; plugSome skips Nothing; commitAll plugs only filled holes).
      Metatheory: new definition "Hole operations" (each props change, in
      caseHole's order, structure unchanged); "Operations still to model"
      shrinks to the matcher views; Reachable closed under each operation
      when it gives Some; the gap note of "Public expressions are
      well-formed" becomes the matcher views only; translation table rows.
      `plugSome` is translated with R2.14's total type.
- [x] **P1.4 Invariants and `Reachable`** (`Reachable.v`): L1–L15,
  `Reachable -> WellFormed` without matcher views. Split 2026-12-17 before
  any code (one preservation lemma per operation, 14, is too big for one
  review), along P1.3's line.
  - [x] **P1.4a Invariants; composition keeps them.** `isDefined` in
    `HExp.v` (used by `union`'s `inRight`); `Reachable.v` with
    `noUnitPrefixes`, `RunsMaximal`, `KindsDisjoint`, `PropsAgree`,
    `WellFormed`; leaves, `+>`, `decompose`'s rest and `fmap` keep them.
    Metatheory: "Composition keeps the invariants" becomes a lemma proved
    in Rocq. Approved plan: `~/.claude/plans/precious-weaving-milner.md`.
    Done 2026-12-17 (`60de4ed`, reviewed).
    - `HExp.v`: `isDefined`; `union`'s `inRight` uses it; comments on
      both of `union`'s `let`s.
    - `Reachable.v`: the five invariants and 17 lemmas, ending in the
      seven `wellFormed_*` (chunk, empty, filled, plugged, compose,
      decompose, fmap).
    - Departures from the approved plan, reported at review: `NatMap.v`
      gained `member_empty`, `member_insert`, `member_union`,
      `member_filterKeys`, `member_map` (file not in the plan's list);
      helpers `holeIndices_ICompose`, `holeIndices_singleHole` (17
      lemmas, not 15); the composition record's three main steps on
      separate lines (long `\texttt` names overflowed inline).
    - Metatheory: `lem:composition` (proved in Rocq, was a conjecture);
      design fact `fact:rocq-invariants`; `conj:reachable` rests on the
      lemma; translation fact notes `isDefined`; map-model record lists
      the `member_*` lemmas.
    - Checks: stack 244/0 ×3, cabal PASS, wasm 244/0 (3.1 s), metatheory
      (two pre-existing underfull boxes), rocq (66 closed), plan
      references clean. No Haskell changed.
  - [x] **P1.4b Hole operations keep them; `Reachable`.** The seven hole
    operations' preservation; inductive `Reachable` without matcher
    views; `Reachable e -> WellFormed e`. Done 2026-12-17 (`c77a657`,
    reviewed). Approved plan: `~/.claude/plans/breezy-zooming-breeze.md`.
    - Decisions (with you, via the plan): named predicates `IsEmpty`,
      `IsFilled`, `IsPlugged`, `IsDefined`, `Pluggable` (defined, not
      filled), `SameIndices`; `KindsDisjoint` renamed `HPropsOk` in Rocq
      and the metatheory (P1.4a lemmas `hPropsOk_union`,
      `hPropsOk_restrictHP`); `KindsDisjoint` and `PropsAgree` restated
      through the predicates; `plugEach_keeps`'s fold result named
      `propsAfterPlugging`. Haskell test names (`prop_kindsDisjoint`)
      unchanged.
    - `Reachable.v`: `caseHole_cases`; a `hPropsOk_`/`sameIndices_` pair
      per props change (the four moves, refill, commitAll);
      `wellFormed_sameIndices` (hole operations keep the structure);
      `plugEach_keeps` (invariant: every index still to visit is
      pluggable, no NoDup needed); the seven `wellFormed_<operation>`;
      `Reachable` (14 constructors, indexed by the filling type, each
      documented); `reachable_wellFormed`. Local tactics `truthTable`,
      `byChangedIndex`. `NatMap.v`: `member_delete`, `member_fromList`.
      `HExp.v`: `traverseOption_some`.
    - Departures, reported at review: 29 lemmas, not 24 (helpers
      `isDefined_kinds`, `isEmpty_pluggable`,
      `pluggable_emptyHole2Plugged`, and commitAll's props pair as
      lemmas); the preservation section needs `TextMonoid` (`WellFormed`
      uses `isUnit`); `plugEach_keeps` sits with the props lemmas; P1.4a
      proofs gained unfolds (two `reflexivity` became `discriminate`),
      statements unchanged; plugAll's key lemma types keys as `N` so the
      rewrite matches `member_fromList`.
    - Metatheory: `\Reachable_0` in `def:reachable`;
      `lem:hole-operations` and `lem:reachable-without-views` (proved in
      Rocq); `conj:reachable` open only for the matcher views;
      `fact:rocq-invariants` table gains the predicates and `Reachable`;
      map-model record gains the two lemmas; summary rows. Finding: no
      per-operation coverage minimum in `genReachable` (recorded as a
      gap).
    - Checks: stack 244/0 ×3, cabal 244/0 (no warnings), wasm 244/0
      (3.4 s), metatheory (two pre-existing underfull boxes), rocq (95
      closed), 80 columns, plan references clean. No Haskell changed.
- [x] **P1.5 Matcher views** (`Matcher.v`): M1–M2; adds `R_matcherView`.
  Split 2026-12-17 before any code, along P1.3's and P1.4's line. Done
  2026-12-17: P1.5a and P1.5b both closed (ticked 2026-12-18).
  - [x] **P1.5a Model the views; widen `genWithViews`.** States,
    transitions and views in `Matcher.v`, worked examples with GHCi twins,
    metatheory model and translation fact; `genWithViews` matches with
    three folds (reads all, ends after x's, rejects) and covers the
    stillEmpty prefix view, a rejection and an early end. Approved plan:
    `~/.claude/plans/merry-roaming-sky.md`. Done 2026-12-17 (`68d0004`,
    reviewed).
    - Decisions: `Position` renamed `SchemaPosition` (your call; record
      field stays `statePosition`); `stringTextMonoid` is `#[export]` (and
      documented) so `Matcher.v`'s examples reuse it.
    - `Matcher.v`: `SchemaPosition`, `MatchState`, `inContext` (+
      `inContext_snoc`), `filledWith`, `stillEmpty`, `nextProps` (through
      `caseHole`), `MatcherStep` (4), `chunkView`/`runView`/
      `tentativeViews` (schema as section variable), `ViewPair` (4),
      `ReachableState`, `MatcherView`; five examples on
      `ab$1().$2(y)`; GHCi twins all `True` (scratchpad
      `matcher-twins.ghci`). `Assumptions.v`: 96, all closed.
    - Metatheory: `def:matcher-views` replaces the gap; `def:reachable`
      closed under View; `fact:matcher-translation`,
      `lem:in-context-snoc`, `fact:matcher-views-modelled`;
      `conj:reachable` record (model given, proof pending; new coverage).
    - Tests, departures from the plan: the early-end label is "prefix
      view has a schema-empty hole filled with something after it,
      unfinished" (the IncDone form is capped near 1%); the matcher
      branch draws schemas with an empty hole (44% have none), is 1:1
      with the direct branch, and weights the x's fold and the prefix
      view 2:1; the `FillingFolds` import dropped (`Text` re-exports it).
      Rates over 3000 tests: rejected 8.3%, ended early 6.4%, prefix
      with empty hole 5.7%; minimums 4/3/3.
    - Mutation (stillEmpty drops the hole): survived 3/3 before, caught
      3/3 after ("structure and props agree").
    - Checks: stack 244/0 ×3, cabal 244/0 (no warnings), wasm 244/0
      (4.6 s), metatheory (two pre-existing underfull boxes), rocq (96
      closed), fourmolu, 80 columns, names, plan references clean.
  - [x] **P1.5b Prove the views well formed.** Schema view as a `place`
    chain; state invariant (index-wise restriction); truncation lemma;
    `R_matcherView`; `conj:reachable` closed. Layout (b), your call:
    `MatcherInvariants.v` and `PublicExpressions.v` (Reachable moved
    there). Approved plan: `~/.claude/plans/merry-roaming-sky.md`
    (overwritten from P1.5a's). Done 2026-12-17 (`6de65de`, reviewed).
    - `MatcherInvariants.v`: `matchedIndices`, `reachedIndices`,
      `SameAt`, `AgreesOn`, `SchemaShape`, `ViewInvariant`,
      `StateInvariant` (4th part: no reached hole empty in the schema
      props, needed for repeated empty holes); `wellFormed_agreeing`
      (the truncation lemma); `stateInvariant_step`/`_reachable`;
      `chunkView_`/`runView_wellFormed`, `viewInvariant_stillEmpty`;
      `matcherView_wellFormed`.
    - `PublicExpressions.v`: `Reachable` + `reachable_wellFormed` moved
      verbatim, then `R_matcherView` and its one-line case.
    - Departures: `caseHole_cases` not reused (it gives kinds, not the
      lookups the agreement needs), `nextProps_cases` instead; the
      `Reachable.v` local tactics left alone, a local `projections`
      tactic instead; helpers `isDefined_sameAt`, `agreesOn_add`,
      `runsMaximal_inContext_cut`, `notReached_lookups`,
      `lookups_of_kinds`.
    - Metatheory: `lem:matcher-views` (paper proof of the invariant),
      `conj:reachable` → `lem:reachable` (proved in Rocq), soundness
      "proved on paper", $\Reachable_0$ and
      `lem:reachable-without-views` removed, table and summary.
    - Checks: stack 244/0 ×3, cabal 244/0, wasm 244/0 (4.6 s),
      metatheory (two pre-existing underfull boxes), rocq (99 closed),
      80 columns, plan references clean. No Haskell changed.
- [x] **P1.6 Soundness** (`Soundness.v`, `Assumptions.v`): T1.
  Done 2026-12-17 (`b7906dc`, reviewed). Option (a), your call: `NoAdjacentEmpty`
  is a recursive predicate.
  - `Soundness.v`: `Tok` (`TEmpty`/`TSep`/`TUndef`), `tok`, `tokens`,
    `textTokens`, `Sound`, with the names of `NormalFormSpec`'s test
    (Fidelity). `Sound` is `TUndef ∉ tokens /\ NoAdjacentEmpty`, as in
    `def:sound`, rather than the Approach's `NoUndefined (normalForm e)`
    (the same claim: `tok` sends exactly undefined holes to `TUndef`).
  - `lem:merge` through `mergeAfter` generalized over its flag:
    `merge_noAdjacentEmpty`, `merge_head`, `merge_incl`.
  - `normalized_sound` (section `Normalized`) is proved for any
    `normalize`/`kind`/`relabel` with `normalForm`'s equations;
    `wellFormed_sound` takes `normalForm`'s local `go` from the goal
    by Ltac after `cbv zeta`, so `HExp.v` is untouched and the
    renumbering table never enters the proof (probed in a REPL before
    the plan). `reachable_sound` is the theorem.
  - Departures: the section is `SoundExpressions` (`Soundness` masked
    the module name); `fact:rocq-soundness` sits in the Rocq section
    with the other translation facts, not after `fact:text-units`.
  - Metatheory: `lem:merge`, `lem:well-formed-sound` and
    `thm:soundness` proved in Rocq (paper proofs kept); new
    `fact:rocq-soundness`; assumptions list and summary.
  - Checks: stack 244/0 ×3, cabal 244/0, wasm 244/0 (3.8 s),
    metatheory (two pre-existing underfull boxes), rocq (104 closed),
    80 columns, plan references clean. No Haskell changed.
- [x] **P1.7 Monoid laws up to `==`** (T2), under the monoid laws.
  Done 2026-12-17 (`7aaa72e`, reviewed).
  - Findings: right identity needs maximal runs (counterexample
    `ICompose "a" [1] (ICompose "" [2] (IChunk "b"))`, which only
    `HExpInternal` builds); associativity and left identity hold for every
    expression, even as equal structures (GHCi probe, 20,000 raw
    structures each); union kinds compose with no invariant; no
    hypothesis on `isUnit` is needed.
  - `MonoidLaws.v`: `holeKind_union` (and `_assoc`, `_empty_l`,
    `_empty_r`), `normalForm_ext` (no funext: the table is rewritten as a
    closed term, then generalized), `composeStructure_assoc`/`_unit_l`/
    `_unit_r`, `compose_assoc`, `compose_emptyExp_l`/`_r`,
    `reachable_compose_emptyExp_r`. The text laws are section
    hypotheses. `HExp.v` gained `holeKind` (the library's), used by
    `normalForm`; `Soundness.v` needed one `unfold holeKind`.
  - Metatheory: section "Monoid laws": `fact:equality`,
    `lem:union-kinds`, `lem:nf-kinds`, `lem:structure-monoid`,
    `thm:monoid-laws`. The text laws are an assumption for `Text`:
    `base` 4.20.2.0 says instances "should satisfy" them, and `text`
    2.1.3 states no law for its instance (sources logged).
  - Tests: associativity and identity over `genReachable` with
    `checkCoverage`; the unit test "right identity needs maximal runs".
  - Decision (your call): fix `genReachable` rather than a local operand
    generator. A bare chunk inside the recursion dropped "8+ distinct
    indices" to 3.1% (minimum 4), so it is at the top only, one time in
    eight. Stats before/after: no hole 7.4%/21.3%, 8-15 distinct
    12.5%/12.2%, all three kinds 31.3%/25.6%. CHANGELOG entry.
  - Mutations (3 runs each): chunks appended in reverse, associativity
    3/3 (1/3 before the generator fix), identity 0/3 (equivalent for
    it); left's plugged holes dropped, both 3/3; union left-wins, both
    0/3 (still a monoid), right-wins property 3/3.
  - Checks: stack 245/0 ×3, cabal 245/0, wasm 245/0 (4.0 s), rocq (118
    closed), metatheory (two pre-existing underfull boxes), fourmolu, 80
    columns, plan references clean.
- [x] **P1.8 Hole-kind laws** (T3). Done 2026-12-17 (`c3944dd`,
  reviewed).
  - Scope (approved plan): the commit law, `conj:plugging` (stated
    earlier with no owning task), and the metatheory statement of the
    already-proved laws (one kind per index, right decides / left keeps,
    `emptyHoles` ascends).
  - Finding: the guess held. Neither the commit law nor the plugging laws
    need an invariant; both hold for every expression, as equalities of
    expressions (the map model is canonical, so no `normalForm_ext` and
    no proof irrelevance). `fold_plugStep` needs no `NoDup` either: a
    repeated index gets the same filling each time.
  - `HoleKindLaws.v`: `commit_compose_filled`, `plugSome_props`,
    `plugAll_plugSome`, `plugAll_filled`, `plugAll_missing`,
    `commitAll_props`; helpers `hasFilling` (Stdlib has no `isSome`),
    `plugStep`, `fold_plugStep`, `existsb_toAscList`, `chosenEntries`,
    `lookup_fromList_chosen`. `HExp.v` gained `traverseOption_succeeds`
    and `traverseOption_fails` beside `traverseOption_some`.
    `Assumptions.v`: 124, all closed.
  - Metatheory: `conj:plugging` became `lem:plugging`, for every
    expression, with a paper proof; new section "Hole-kind laws",
    `thm:hole-kind-laws` (four parts), records and paper proof; summary
    rows.
  - Mutations (3 runs each): `filledHole2Plugged` keeps the filled entry,
    caught 3/3 by "a plugged hole is a committed filled hole"; `union`
    keeps the left's empties, 3/3 by "each index has exactly one kind";
    `emptyHoles` reversed, 3/3 by "emptyHoles ascends". No Haskell
    change.
  - Checks: stack 245/0 ×3, cabal 245/0, wasm 245/0 (3.9 s), rocq (124
    closed), metatheory (two pre-existing underfull boxes), plan
    references clean.
- [x] **P1.9 `allHoles`, `update` round trip, `decompose` kinds** (T4).
  Done 2026-12-18 (`9ec3f6e`, reviewed).
  - Decisions (yours): the expression `decompose`/`Compose` gives after
    the first run is `expAfterFirstRun` ("the expression after the first
    run"), everywhere: Haskell, Rocq (`R_expAfterFirstRun`), metatheory
    (`def:exp-after-first-run-and-mapping`), CHANGELOG. Expression-valued
    names take the `exp` prefix (project memory). Structure binders keep
    `rest`. Add the converse round trip; both round trips are corollaries
    of one general law.
  - Finding: the guesses held. allHoles needs `WellFormed`; update
    restore needs only `HPropsOk`, and only in the fill-then-empty case;
    decompose kinds holds for every expression. All exact equalities.
  - `HoleQueries.v` (new): `allHoles_structure`, `reachable_allHoles`,
    `HoldsForUpdate`, `update_restore` (four cases), corollaries
    `update_fillThenEmpty` and `update_emptyThenRefill` (reachable),
    `decompose_kinds`. `HExp.v`: `emptyHoles`, `filledHoles`,
    `pluggedHoles`, `allHoles`; example renamed
    `decompose_keeps_holes_after_first_run`. `NatMap.v`: `keys_noDup`,
    `insert_delete`, `delete_insert`, `insert_insert`; `NatSet.v`:
    `toAscList_noDup`, `insert_delete`, `delete_insert` (map lemmas put
    with the maps, not in the new file). `Assumptions.v`: 137, all closed.
  - Haskell: new property "emptying then refilling a hole changes
    nothing" over `genHExp` (93% with a filled hole, minimum 45);
    `prop_updateRoundTrip` renamed `prop_fillThenEmpty`; the decompose
    prop text shortened to "…keeps its hole kinds" for 80 columns.
    `update`'s Haddock fixed (it said a filled hole gives `Nothing`; a
    plugged one does), with a CHANGELOG entry.
  - Metatheory: `def:hole-queries` (with $\mathrm{held}$), new section
    "Hole queries and updates": `thm:hole-listing`,
    `lem:update-restore`, `cor:fill-then-empty`,
    `cor:empty-then-refill`, `thm:decompose-kinds`; a corollary claim
    kind; `lem:map-model` extended; summary rows.
  - Mutations (3 runs each, full suite): `allHoles` repeats empties, 3/3
    (allHoles, agree); drops plugged, 3/3 (same); `filledHole2Empty`
    doesn't re-insert, 3/3 (both round trips, allHoles, agree); filling
    an empty hole leaves it empty, 3/3 **only by the converse**;
    `decompose` swaps filled/plugged, 3/3 (kinds); probe: `decompose`
    unrestricted, missed by kinds as expected, caught 3/3 by "structure
    and props agree" and 25 others.
  - Gap noted: update restore's other two cases (refill twice, empty
    twice) are proved but not tested.
  - Checks: stack 252/0 ×3, cabal 252/0, wasm 252/0 (3.7 s), rocq (137
    closed), metatheory clean, fourmolu, 80 columns, naming, plan
    references clean.
- [x] **P1.10 The matcher's behaviour and rendering.** Split 2026-12-18
  (approved plan `~/.claude/plans/smooth-doodling-octopus.md`). Findings:
  `Matcher.v` is a relational superset (enough for well-formed views, not
  for which result or fillings); behaviour needs a text model, a fold
  model with its laws, and a functional matcher. About fifteen tested
  claims (rendering, schema analysis, fold laws, matcher behaviour) are
  in no metatheory entry: a gap against the metatheory rule.
  - [x] **P1.10a State the missing claims in the metatheory** (doc only,
    ~350 lines): paper model of pieces and rendering, schema analysis
    (`repeatedHoles`, `delimiter`, `ambiguousHoles`, linear and
    delimited), input text, folds and the predicate *lawful*, and the
    matcher as a function (`lit`, `scan`, `node`, `holes`, feed,
    finish); axiom "`Data.Text` is a sequence of characters"
    (version-pinned, verified references); design fact for the paper
    matcher's translation; every claim a conjecture with its covering
    properties; summary rows. Done 2026-12-18 (`41ec840`, reviewed).
    - Size: 663 lines of LaTeX, against the ~350 guess; the matcher's
      cases written out took most of it.
    - Definitions: `def:rendering`, `def:schema-analysis`,
      `def:input-text`, `def:folds` (six-part *lawful*, the delimited
      fold), `def:matcher-function`. Axiom `ax:text-sequences`, backed by
      the `text` 2.1.3 docs (the version stack and cabal resolve), fetched
      2026-12-18; guess written first, one disconfirming question (code
      units, normalization); caveat: U+FFFD for non-scalar `Char`s, only
      on conversion from `String`. Design facts
      `fact:matcher-function-translation` (four named differences) and
      `fact:repeated-holes`.
    - New section "Rendering, schemas and matching". Proved on paper,
      not conjectures: `lem:render-defined`, `lem:render-with`,
      `lem:repeated-compose` (Rocq: none yet). Conjectures:
      `conj:show-parse`, `conj:folds-lawful`, `conj:round-trip`,
      `conj:prefix-partial`, `conj:delimited-matches`,
      `conj:ambiguous-matcher`, `conj:match-views`, `conj:own-fold`,
      `conj:rejects-on-step`, `conj:fed-suffixes`, `conj:early-failure`,
      `conj:respects-eq`.
    - Summary split into two tables (it outgrew a page); the
      hole-listing record reworded (an overfull line from P1.9).
    - Checks: `make metatheory` exit 0, no undefined references (two
      overfull boxes near the end predate this change); all 20 quoted
      property names match the spec text; stack 252/0 once; plan
      references and task-id grep clean.
  - [x] **P1.10b Rendering and schema analysis in Rocq** (~300): `Piece`,
    `expressionPieces`, `render`, `renderWith`, `repeatedHoles`,
    `ambiguousHoles`, `isLinearDelimited`; the render and `repeatedHoles`
    laws. Needs a. Done 2026-12-18 (`793b425`, reviewed).
    - Decisions: `fillingToText` as a Rocq class `HoleFilling` (only that
      method; the fold can join it later, as in the library); one
      `pieceText` shared by `render` (in `option`, via `traverseOption`)
      and `renderWith` (identity), with `pure` as an argument;
      `repeatedHoles` clause for clause (Stdlib merge sort over `N`,
      structural `groupEqual`), not a `NatMap` count; `delimiter`,
      `ambiguousHoles`, `isLinearDelimited` translated with examples only,
      their lemmas wait for the matcher.
    - Rocq: `HExp.v` gains the translation (header lists five shape
      differences) and five examples, each evaluated in ghci against the
      library with the same values. New `RenderingAndSchemas.v`:
      `render_defined`, `reachable_render_defined`, `renderWith_render`,
      `repeatedHoles_spec` (strictly ascending, membership iff count ≥ 2),
      `repeatedHoles_compose`, `reachable_repeatedHoles_compose`, with
      group helpers. `Assumptions.v`: 143, all closed (mergesort
      axiom-free, checked first in the scratchpad).
    - Pitfall: `count_occ N.eq_dec` elaborates at `N` or at `HoleIndex`
      depending on context, and `rewrite`/`lia` treat the two as
      different; state helper lemmas with `@count_occ HoleIndex`, or
      `change` before `lia`.
    - Metatheory: the three lemmas "proved in Rocq" (paper proofs kept);
      `fact:repeated-holes` records `repeatedHoles_spec`; new
      `fact:rendering-translation`; summary rows; `base-monoid` extended
      to base 4.22.0.0 with the check logged (guess first, one
      disconfirming question).
    - No mutation check: the contract allows mutations only in `src/`
      and `quickcheck/`; faithfulness rests on the ghci-checked examples.
    - Checks: `make rocq` exit 0 (143 closed); metatheory clean (only the
      two older overfull boxes); stack 252/0; plan references clean;
      80 columns.
  - [x] **P1.10c Input text and folds in Rocq** (~300, came to ~1000
    lines of `Folds.v`): text model, `FillingFold` (coinductive) with the
    fold laws as a predicate (`Lawful`, hereditary over pieces), the
    builders `rejectedWith`, `rejectedFold`, `endedFold`, and the tests'
    `delimitedFold`, proved lawful when its rejection keeps its reason
    (`KeepsReason`). `lit` moved to d: it returns `IncResult`. Needs a.
    Done 2026-12-18 (reviewed). Approved plan:
    `~/.claude/plans/smooth-doodling-octopus.md`.
    - Decisions (approved): `FillingFold` a `#[projections(primitive)]`
      coinductive record (probed first: projections of a `cofix` reduce,
      assumptions closed); abstract characters with `CharacterEq`, the
      examples over `ascii`; the ended reason ("read past the delimiter")
      an argument; `lit` and its split lemma moved to P1.10d.
    - Findings: (1) the paper's *lawful* covered only one read
      ($\psi=\phi\langle x\rangle$); `Lawful` and `def:folds` now state
      it over pieces read in turn. (2) `endedFold` and `rejectedWith` are
      not lawful on their own (started with text handed back, or with a
      `Right` reading, they break "where it ends" and "a rejection is
      final"); deviation from the plan: `rejectedFold_lawful` proved in
      their place. (3) the delimited fold needs a rejection that keeps
      its reason; a rejection echoing its text is the counterexample.
      Follow-ups: P1.12 (`validateFold`, possible law break) and P1.13
      (close the `delimitedFold` trap).
    - Rocq: `Folds.v` (new): text (`isPrefixOf`, `breakOn`, `takeEnd`,
      `dropEnd`), folds, `runFold`, `Lawful`, the builders, the delimited
      fold (`readFrom`, `delimiterSplit`, `heldBackFrom`, `heldBack`,
      `certainText`, `delimiterRead`); lemmas on `breakOn` and the
      held-back text (`certainText_extends`: the text known to be filling
      only grows), `readFrom_reached`, `rejectedFold_lawful`,
      `delimitedFold_lawful`; three examples checked in ghci with the
      same values. `Assumptions.v`: 145, all closed.
    - Pitfalls: `lia` doesn't see `set` bodies; `simpl` unfolds a `cofix`
      under a projection, so use `cbn [fold_left concat]` or equation
      lemmas; importing `String` shadows `length` (import it qualified).
    - Haskell: property "the tests' delimited fold" under "the fold laws"
      (`FillingFoldsSpec`): with and without `zRejection`, delimiters
      `""`, `a`, `ab`, `aab`, texts of up to 9 characters over `abz`
      (three `genShortText` pieces; the plan said 8). Measured 23–31%
      ended, 27–31% rejected; minimums 12 each.
    - Mutations (3 runs each, the new property): `endedFold` forgets the
      text past its end, 3/3; `rejectedWith`'s `foldMore` not rejected,
      3/3.
    - Metatheory: `def:folds` (hereditary *lawful*, "keeps its reason");
      new `lem:delimited-fold-lawful` with paper proof and the
      counterexample; new `fact:fold-translation`; `conj:folds-lawful`
      Rocq status "in part"; the ten matching conjectures rest on the new
      lemma; summary rows; `fact:rendering-translation` added to the
      Assumptions section's design-fact list (missed in P1.10b).
    - Checks: stack 253/0 ×3, cabal 253/0, wasm 253/0 (3.1 s), rocq (145
      closed), metatheory clean (only the two older overfull boxes),
      fourmolu, 80 columns, plan references clean.
  - [x] **P1.10d A functional matcher in Rocq** (every subtask done; ~650 as one task; split
    2026-12-18, before it started, into d1–d3, since its parts are
    independent proofs and P1.10c's estimate tripled). `lit` and its
    split lemma moved here from c. The old wording "`lit` over any split
    acts as over the whole" was wrong: it holds where the literal is read
    or the input stops inside it, not where a piece breaks the literal
    (d1's finding).
    - [x] **P1.10d1 The functional matcher and `lit` in pieces** (~550
      Rocq, ~80 Haskell; came to ~830 lines of `MatcherFunction.v`).
      Done 2026-12-18 (reviewed). Approved plan:
      `~/.claude/plans/robust-zooming-sunset.md`.
      - Decisions (approved): a result is a `#[projections(primitive)]`
        coinductive record (`resultViews`, `resultOutcome`,
        `resultMore`) with `Outcome` inductive (option A; the manual for
        9.3.0 advises negative coinductive types); messages as
        `FailureMessage` constructors; `TextLike` for `toText` and
        `fromString . unpack`; `LiteralProgress` and `HoleProgress`
        records for `go`'s arguments (no swappable lists); the views are
        `Matcher.v`'s functions, shared.
      - Probe (scratchpad): an inductive result is refused, both as a
        `Fixpoint` (recursive call on new input, not a subterm) and as a
        `CoFixpoint` (codomain must be coinductive); the record version,
        `literalFrom`, `scanFrom` and the full `node` pass the guard
        checker; examples reduce by `reflexivity`; assumptions closed.
      - Deviations from the plan: (1) the plan's `ax` example was wrong:
        `ax` whole fails with `ax` unread wanting `ab`; only the split
        `a`, `x` leaves `x` unread wanting `b`. (2) A primitive
        coinductive record has no eta and a `cofix` unfolds only under a
        projection (probed), so `lit … = onRest rest` is unprovable; the
        lemma states sameness as `SameResult` (no further pieces tell two
        results apart by views or outcome, a plain `forall`, proofs by
        induction), and is three lemmas `lit_pieces_read`,
        `lit_pieces_partial`, `lit_pieces_failed`. (3) `genPieces` of
        `prop_rejectsOnItsStep` also moved to `Test.QuickCheckHelpers`
        as `genNonEmptySplits` (no duplication). (4) `Matcher.v` gained
        `reachedFilled` and `reachedPlugged`, used by `nextProps`, so the
        new `node` doesn't copy its branches; `MatcherInvariants.v`
        needed two `unfold`s, no statement changed. (5) The translation
        is its own design fact, `fact:matcher-function-rocq`, in the
        Rocq section, as for the folds and `Matcher.v`. (6)
        `lem:lit-pieces` gained part 4 (every input is in one case),
        proved on paper only. (7) The property's literal is up to 6
        characters, not 4.
      - Rocq: `MatcherFunction.v` (new, listed after `Folds.v`):
        `TextLike`, `FailureMessage`, `Outcome`, `IncResult`, `feed`,
        `finish`, `feedPieces`, `matchPieces`, `doneResult`,
        `failedResult`, `SameResult` and its lemmas, `literalFrom`, `lit`,
        `holeFailure`, `scanFrom`, `node`, `matchIncrementalWith`; step
        lemmas `literalFrom_read`/`_partial`/`_failed`,
        `literalPieces_step`, the general pieces lemmas, the three `lit`
        lemmas; five examples over `ascii`. `Folds.v`: `stripPrefix`,
        `stripPrefix_spec`, `stripPrefix_none`. `Assumptions.v`: 150,
        all closed.
      - Pitfall: equalities between results don't hold by computation
        unless one side is under a projection; follow `readFrom_more`'s
        pattern, or use `SameResult`.
      - Haskell: property "a literal read in pieces"
        (`HExpInternalSpec`); `genShortText` and `genNonEmptySplits` in
        `Test.QuickCheckHelpers`; `feedPieces` split out of `feedAll`.
        Measured over 4 runs: read 46–58%, partial 16–21%, failed at the
        first piece 13–17%, at a later piece 13–21%; minimums 20, 8, 6, 6.
      - Mutations (3 runs each, the new property, in `lit`'s `go`): the
        whole literal in the message, 3/3; the failure's views from the
        empty text (blind-spot probe: wrong only at a later piece), 3/3;
        `seen` for `seen'` in the partial views, 3/3.
      - Experiment: `experiments/matcher-function-examples/` (five
        examples, all agree with the library).
      - Metatheory: `def:matcher-function` defines $\approx$; new
        `lem:lit-pieces` (paper proof, record); new
        `fact:matcher-function-rocq`; `fact:matcher-function-translation`
        Rocq status "translated"; `fact:matcher-translation` table gains
        `reachedFilled`/`reachedPlugged`; `fact:fold-translation` lists
        `stripPrefix`; summary rows.
      - Checks: stack 256/0 ×3, cabal 256/0 (no warnings), wasm 256/0
        (3.8 s), rocq 150 closed, metatheory clean (only the two older
        overfull boxes, the 52pt one confirmed on HEAD), fourmolu, 80
        columns, plan references clean.
    - [x] **P1.10d2 The functional matcher's views are `Matcher.v`'s**
      (~400, came to ~270): every view of every result the functional
      matcher reaches is in `MatcherView`; `fact:matcher-views-modelled`
      became `lem:matcher-function-views`. Done 2026-12-18 (reviewed).
      Approved plan: `~/.claude/plans/robust-zooming-sunset.md`.
      - Decisions (approved): new file `MatcherFunctionViews.v`;
        `EveryView` a plain `forall` over further pieces, like
        `SameResult`; `IsModelViewPair` (a reachable state shows the
        pair) rather than two `MatcherView`s; a corollary to `Reachable`
        (so well formed) via `R_matcherView`; no new Haskell property
        (membership in the model's views isn't observable), the record
        names the `genWithViews` properties.
      - Rocq: `EveryView`, `everyView_intro`, `everyView_failed`,
        `everyView_done`, `everyView_literalFrom`, `everyView_scanFrom`,
        `IsModelViewPair`, `node_views`, `matchIncrementalWith_views`,
        `matchIncrementalWith_reachable`. `Assumptions.v`: 152, all
        closed.
      - Pitfalls: the nested `fix holes` unfolds with
        `cbv beta iota zeta` (no lifting needed); after `destruct` on a
        stuck scrutinee, `simpl` again to reduce the projection; give the
        further pieces explicitly (`restHold r (piece :: laterPieces)`):
        `_` can't be inferred through `fold_left`.
      - Metatheory: the design fact removed; `lem:matcher-function-views`
        after `lem:matcher-views`, with paper proof and record; citations
        in `lem:reachable`, `fact:matcher-function-translation` and
        `fact:matcher-translation` moved to it; Assumptions list and
        summary updated.
      - Checks: stack 256/0 ×3, cabal 256/0, wasm 256/0 (4.1 s), rocq
        152 closed, metatheory clean (only the two older overfull boxes),
        80 columns, plan references clean.
    - [x] **P1.10d3 A rejection fails the match on its step** (~500):
      `conj:rejects-on-step` only, in a general form: any opening text,
      any closing text (the delimiter, possibly empty), any set of
      forbidden characters. Two hypotheses, each with a counterexample:
      no forbidden character in the delimiter, and the filling ends at
      its delimiter's first occurrence. The property draws the same
      domain at random, checks every step (and every split of short
      inputs), with every length sized. Needs d1, d2. Decided
      2026-12-18 (option A): `conj:own-fold` and `conj:fed-suffixes` need
      the round trip to reach their hole, so they move to P1.10e.
      Approved plan: `~/.claude/plans/robust-zooming-sunset.md`.
      Done 2026-12-18 (reviewed):
      - Rocq `rejects_on_step` proved, in `MatcherRejection.v`. The
        property is generalized: every split of inputs up to 18
        characters, and 14 covers. The helpers `allNonEmptySplits` and
        `genTextCharacter` moved to `Test.QuickCheckHelpers`. The
        suite's watchdog went to 120 s (your call), with the measured
        times in the contract.
      - The end of input, `rejects_at_end`, is proved as well, in a
        more general form than the conjecture: it needs only hypothesis
        2, and is stated about the filling g. The scan lemmas are
        restated over the fold's certain text. `rejects_on_step` is
        unchanged, and uses hypothesis 1 only at the end. Worked
        examples are added, and replayed in ghci with the same values.
      - The property widened to match: half the closing texts draw on
        the forbidden characters. The end of input is checked in every
        setting, the steps only where the closing text holds none. New
        cover: "the closing text holds a forbidden character" (22).
        "A step after the first forbidden character" now counts only
        where the steps are checked (21).
      - Mutations, 3 runs each: a failure doesn't last, text handed
        back cut short, a rejection delayed one step, and the end of
        input failing a fold that could read on; and, in the test fold
        (`Test.Helpers`), the rejection seeing the held-back text, which
        only a closing text holding a forbidden character reaches. Each
        was caught 3/3.
      - Metatheory: `lem:rejects-on-step` and `lem:rejects-at-end`, both
        proved in Rocq.
  - [x] **P1.10e The round trip on linear, delimited schemas** (every subtask done; ~500 as one
    task; split 2026-12-18, before it started, into e1–e5: d3 alone took
    ~1,100 lines of Rocq for one hole). With folds ending at their
    delimiter, matching the rendering gives back the fillings for every
    split; a delimited schema matches; `ambiguousHoles` agrees with the
    matcher; every proper prefix is partial; then `conj:own-fold` and
    `conj:fed-suffixes`. Needs b, d. Approved plan:
    `~/.claude/plans/robust-zooming-sunset.md`. Findings:
    (1) `conj:round-trip` omits the finish its property applies
    (`feedAll`); without it the claim is false when the last delimiter is
    empty, so it is restated on `finish`. (2) The round-trip, prefix and
    own-fold properties cut input into equal pieces (P1.17b M1); each
    part widens the property it touches to random splits.
    - [x] **P1.10e1 An empty hole read in pieces** (~500–700 Rocq): new
      `lem:scan-pieces`, the counterpart of `lem:lit-pieces`, for any
      lawful fold and any continuation: by the first point the fold has
      ended or rejected, the scan goes on as the continuation, fails, or
      stays partial (and at the end of input, finishes as the
      continuation). d3's scan step restated on it. Property "an empty
      hole read in pieces", folds from the delimited fold and
      `foldFilling` with random functions.
      Done 2026-12-18 (reviewed). Rocq: `lawful_pieces`,
      the step lemmas `scanFrom_ended_same` / `_rejected_same` /
      `_reading`, their induction `scanFrom_pieces_*`, and the lawful
      `scan_pieces_ended` / `_rejected` / `_reading` (157 closed); d3's
      `scanOn_*` proofs are now one-liners on the step lemmas, their
      statements kept. Three worked examples, replayed in ghci. Notes:
      - The schema is `chunk o +> empty 1`, not "rest is a literal": the
        scan only applies κ and returns its result, so one κ that shows
        both its arguments (the done result: v in the views, b left
        over) is enough. Recorded in the metatheory.
      - Every-split bound 14 for this property (measured: about 40 s at
        18, 6–10 s at 14), as `scanAllSplitsLength`.
      - Mutation 2 (`fillingParts'` without `input`) first passed: the
        relative check can't see it, since the joined input is one step
        too. Added the absolute check (the rejecting piece's result
        fails with `hole 1: r` and all the text read); then caught.
        Mutations, 3 runs each: hand back only the last input's text
        3/3, text read not grown 3/3, handed back cut to one character
        3/3; `cmp` identical.
      - The plan's counterexample for lawfulness (`endedFold` started
        with text handed back) isn't one: part 1 then holds. Used a
        fold that rejects on its second non-empty step (breaks law 1).
      - `conj:own-fold` also omitted the finish its property applies;
        restated with `conj:round-trip`.
      - "Hands back nothing" was unreachable: a machine fold hands back
        at least the stopping character, the delimited fold its
        delimiter, and no library fold hands back nothing (only a user
        fold built with `endedFold` can). Decision (the user, 2026-12-18):
        a third family, `firstPrefixFold` in `Test.Helpers` (ends at the
        shortest prefix a test accepts, the empty one included), with
        `PrefixEnd` (9:1) and `prefixFoldOf`. Its laws: "the tests'
        prefix fold" (`FillingFoldsSpec`, sized text of any character);
        `lem:prefix-fold-lawful`, proved on paper (Rocq: not modelled;
        a proof beside `delimitedFold_lawful` can be a task of its own).
        The scan property's minimums were reset at half the new rates
        (the old ones sat near the new rates, and runs took 80–100 s).
        Mutations, 3 runs each: an end handing back nothing hands back
        the input (`src`, blind spot of the two families) 3/3; the
        prefix fold tests only the whole text after a step
        (`Test.Helpers`, breaks law 1) 3/3; `cmp` identical.
      - wasm went from 24.6–52.9 s to 85.9 and 112.6 s. Decision (the
        user, 2026-12-18): the contract's watchdog raised to 180 s. With
        the third family wasm took 211 s: checkCoverage runs 800–1600
        tests to confirm the rare covers (3% against 1.5%). Weighting the
        delimited fold 2:1:1 made it worse (1600–3200 tests), so the
        families stay equal and the watchdog is 300 s (stack 19–62 s,
        cabal 27.8–34.7 s, wasm 88.7–211 s).
    - [x] **P1.10e2 The round trip** (~800–1200): `conj:round-trip`
      (with the finish), induction over the schema through `node` and
      `holes`; `conj:delimited-matches` as its corollary with empty
      fillings. Needs e1. Split 2026-12-19, before any code, into
      e2a–e2c; approved plan `~/.claude/plans/woolly-swimming-gosling.md`
      (now holding e2b's first draft; e2b's approved plan is
      `~/.claude/plans/humming-snuggling-locket.md`).
      Decisions (your call, approving that plan): linearity dropped from
      both claims (each index's fold and delimiter are its first
      occurrence's; hand examples in ghci matched); generic `Text` with
      three stated laws; any rejection accepting every prefix of the
      filling; the property checks the whole done result; one line added
      to `rocq/_RocqProject` for `MatcherRoundTrip.v`.
      Done 2026-12-22 (reviewed, `b0def68`): both claims proved in Rocq,
      now `thm:round-trip` and `cor:delimited-matches`.
      - [x] **P1.10e2a Test and metatheory** (~150 Haskell): repeated
        empty holes (`genRepeatedEmpty`, `genDelimitedInput`), random
        splits, a random forbidden set outside the fillings, the whole
        result checked; `prop_delimitedMatches` over repeated holes too;
        both claims restated in a delimited setting with repeats.
        Done 2026-12-19 (reviewed). Notes:
        - `genBiasedTo` lifted from `genRejectionSetting` to top level,
          shared by `genForbiddenOutside`; `genDelimitedSchema` added for
          `prop_delimitedMatches`, which also got random splits and a
          random forbidden set (its claim is now over every split).
        - `prop_delimitedMatches`'s covers reset at half the new rates
          (40/40/40/15/45), since its generator changed.
        - P1.17b's M1 and M3 are done for `prop_roundTrip` (and
          `prop_delimitedMatches`); the other properties they list remain.
        - Mutations, 3 runs each, all caught 3/3, `cmp` identical: a
          filled hole's literal skipped when the matcher filled it (only
          a repeated hole reaches it); a literal dropping a character
          when a later piece is longer than the one before (only unequal
          pieces); the test fold rejecting without holding back
          (`Test.Helpers`, only a forbidden delimiter character).
        - The existing unit tests "a repeated index, same text" and
          "other text" agree with dropping linearity.
        - Gap recorded in the metatheory: only `Data.Text` as text type.
        - `/verify`: stack 258/0 (60.7 s), cabal 258/0 (46.1 s, no
          warnings), wasm 258/0 PASS (150.7 s), metatheory exit 0, rocq
          157 closed, fourmolu, 80 columns, plan references clean.
      - [x] **P1.10e2b Rocq building blocks** (~300–450): the delimited
        fold on a filling and its delimiter, `delimiter_filled_same`,
        `lit_pieces_read_from`, `renderWith_characters`,
        `firstDelimiter`, `fillEmptyHoles`.
        Done 2026-12-22 (reviewed, `85a87c0`). New
        `rocq/theories/MatcherRoundTrip.v` (one line in `_RocqProject`):
        `delimitedFold_reading` / `_ending`, `certainText_within_filling`,
        `fillEmptyHoles` / `_kind`, `caseHole_kind`,
        `delimiter_same_kinds`, `delimiter_filled_same`, `delimitersFrom`
        and its equations, `firstDelimiter`, `lit_pieces_read_from`,
        `concatTexts_characters` (the plan's `renderWith_characters`),
        two worked examples replayed in ghci. 157 closed; nothing added to
        `Assumptions.v` until e2c. Decisions and notes:
        - The fourth text law (your call, approving the plan):
          `toText(fillingText(f_i)) = f_i` for each repeated index, with
          the counterexample `fillingText` dropping its last character on
          `"a" +> empty 1 +> "b" +> empty 1 +> "c"`, input `axbxc`. In the
          metatheory's setting with repeats; "Repeating an index needs no
          hypothesis" corrected.
        - e2c reads empty holes through `scanFrom_pieces_*` (no
          `KeepsReason`), with the fold lemmas giving their form.
        - `certainText_within_filling` as planned was false: with the
          empty delimiter nothing is held back (filling `a`, text `ab`
          gives `ab`). Added `delimiterText <> [] \/ extra = []`. Not a
          bug: an empty delimiter reads to the end of input, and
          `delimiter` gives the empty text only from the schema's last
          chunk, so the round trip always has `extra = []` there.
        - Helpers beyond the plan: `delimiterSplit_past`,
          `readFrom_before_end`, `readFrom_chunks`, the unfolding
          equations of `delimiter`, `delimitersFrom`, `fillEmptyHoles`.
          `delimiterRead_false_split` (`MatcherRejection.v`) couldn't be
          reused: it carries its section's forbidden-character
          hypothesis; the step is inlined.
        - `lit_pieces_read_from` is in the new file, not
          `MatcherFunction.v`; `Matcher` isn't imported until e2c needs it.
        - Decision (you, 2026-12-22): the fold lemmas get no metatheory
          entry and no property of their own; they are steps of
          `conj:round-trip`'s proof.
        - `/verify`: stack 258/0 (63.8 s), cabal 258/0 (27.1 s, no
          warnings), wasm 258/0 PASS (157.2 s), metatheory exit 0, rocq
          157 closed, plan references clean.
      - [x] **P1.10e2c The theorem** (~400–600; ~800–950 once worked
        out): `matchIncrementalWith_round_trip` by induction through
        `node` and `holes`, `delimited_matches`, `Assumptions.v`,
        metatheory status. Split 2026-12-22, before any code, into
        e2c1–e2c2; approved plan
        `~/.claude/plans/humming-snuggling-locket.md`, which also fixes
        the theorem's statement (`SameResult` with
        `doneResult expFilled []`, a past-delimiter reason per hole, each
        hypothesis only at the empty indices that occur).
        - [x] **P1.10e2c1 The schema side** (~350–450): rendered
          characters from a position (`holeCharacters`,
          `structureCharacters`, `restCharacters`,
          `renderWith_characters`), `delimiter_rest`, `pieces_cut`,
          `ambiguousInRun` / `ambiguousFrom`, the state `SchemaAt` with
          its steps and the facts at a hole; `finish_feedPieces` moved to
          `MatcherFunction.v`, `sameResult_trans`.
          Done 2026-12-22 (reviewed, `a8fd8d0`). Notes and decisions:
          - Size: +550 lines in `MatcherRoundTrip.v` (header doc and
            examples included), over the ~350–450 guess.
          - Helpers beyond the plan: `restCharacters_cons` /
            `_nil_compose`, `schemaAt_occurs`, `holeKind_defined`,
            `holeKind_empty`; `find_app_none` in `Folds.v`.
          - `finish_feedPieces` generalized to any `Text` on its move;
            `MatcherRejection.v`'s copy deleted, its use still builds.
          - Pitfall: `holeKind_empty` picked up the section's unused
            `fillingOf`; it and `holeKind_defined` moved above that
            `Context`. Every new lemma's arguments checked with `About`.
          - `count_occ N.eq_dec` elaborates at `N` or `HoleIndex`;
            `@count_occ_In HoleIndex` keeps `lia` on one term.
          - Decision (you, 2026-12-22): one sentence in the header doc
            says why matching a rendering never meets
            `certainText_within_filling`'s empty-delimiter case
            (`delimiter_rest`).
          - Worked examples replayed in ghci: `"x-y,x"`, `[]`.
          - `/verify`: stack 258/0 (32.9 s), cabal 258/0 (32.1 s, no
            warnings), wasm 258/0 PASS (234.2 s), metatheory exit 0,
            rocq 157 closed, plan references clean.
        - [x] **P1.10e2c2 The induction and the theorem** (~400–500): the
          induction through `node` / `holes`, the theorem,
          `delimited_matches`, `Assumptions.v`, the metatheory's status.
          Approved plan `~/.claude/plans/humming-snuggling-locket.md`
          (rewritten for e2c2). Done 2026-12-22 (reviewed, `b0def68`).
          Notes and decisions:
          - Route: one invariant, `ReadsAhead` (a continuation started on
            any first text, fed any non-empty pieces making the characters
            ahead, finishes the same as the expected result);
            `lit_reads`, `scan_reads_delimited`, `scan_reads_to_end`;
            `node_round_trip` by the `node_views` pattern (outer induction
            on the structure, inner on the run).
          - The theorem as approved. Its `Let`s now name top-level
            definitions (`firstDelimiterCharacters`,
            `firstDelimitedFolds`, `IsEmptyOccurrence`, `expFilledWith`),
            which the corollary shares.
          - Helpers beyond the plan: `sameResult_finish`
            (`MatcherFunction.v`), `fillEmptyHoles_app`;
            `delimiterSplit_self` in `Folds.v` after `isPrefixOf_spec`.
            `Matcher` imported, for `filledWith`.
          - Size: +680 lines in `MatcherRoundTrip.v`, past the ~450–600
            estimate (the empty-hole proofs and the four hole cases); not
            flagged part-way, as the plan said it would be.
          - Metatheory: `conj:round-trip` became `thm:round-trip` and
            `conj:delimited-matches` became `cor:delimited-matches`, proved
            in Rocq, with a proof on paper; "rests on" drops
            `lem:delimited-fold-lawful` (unused by the Rocq route) for the
            matcher and fold translations and `ax:text-sequences`.
          - Worked example `round_trip_in_pieces` (`x-`, `y,`, `x` on
            `repeatedSchema`), replayed in ghci: same props, nothing left
            over.
          - Decision (you, 2026-12-22): a suite runs only when the change
            touches a file it builds or checks; `/verify` and `CLAUDE.md`
            updated (`3700258`), and the global engineering rule.
          - `/verify`: stack 258/0 (55.0 s), cabal 258/0 (48.8 s, no
            warnings), wasm 258/0 PASS (123.1 s), metatheory exit 0,
            rocq 159 closed, plan references clean.
    - [x] **P1.10e3 Every proper prefix is partial** (~300, worked out
      ~450–550, so split): `conj:prefix-partial`, now
      `thm:prefix-partial`. Needs e2. Done 2026-12-22. Choices
      (you, 2026-12-22): 1 B, widen the claim and the property to the
      delimited setting with repeats, any non-empty split and any
      rejection accepting the filling's prefixes; 2 B, one generic
      induction `node_reads` over an `AheadClaim`, of which the round
      trip and the prefix claim are instances.
        - [x] **P1.10e3a The claim and its test** (~70 Haskell, ~20 TeX):
          the claim restated with a counterexample per hypothesis;
          `prop_prefixPartial` widened; `unequalPieces` and
          `forbidsDelimiter` moved to the top level; `outcome`
          generalized, replacing the local `partial` and `isPartial`.
          Approved plan `~/.claude/plans/humming-snuggling-locket.md`
          (rewritten for e3). Done 2026-12-22 (reviewed, `9699162`).
          Notes and decisions:
          - Size: ~85 Haskell, ~70 TeX, past the ~70 / ~20 guess; the
            counterexample list is most of the TeX.
          - Covers (measured, then minimum): 3+ pieces ~84% / 40,
            unequal pieces ~81% / 40, a delimiter character forbidden
            ~56% / 25, repeated ~37–42% / 20, ends in part of a delimiter
            ~21–27% / 12. The empty rendering (~1–2%) is a `classify`,
            not a `cover`, so `classify` joined the imports.
          - `test_matchRejectsAtOnce`'s locals documented on the way.
          - Mutations, 3 of 3 each: the test fold holding nothing back
            (`Test.Helpers`); the matcher's literal failing on empty
            input instead of waiting (`HExpInternal`).
          - `/verify`: stack 258/0 (29.9 s), cabal 258/0 (43.8 s, no
            warnings), wasm 258/0 PASS (166.9 s), metatheory exit 0;
            rocq skipped (no `rocq/` file changed); plan references
            clean.
        - [x] **P1.10e3b One induction for both claims** (~150, Rocq
          only): `node_reads` replaces `node_round_trip`; `lit_cut`,
          `scan_cut`, `scan_reading`. Done 2026-12-22 (reviewed,
          `5ebfd45`). Notes and decisions:
          - Size: +247/−82 in `MatcherRoundTrip.v`, past the ~150 guess;
            the four hypotheses of the section `NodeReads` spell out each
            step's types (~70 lines).
          - `toEndKeeps` takes `delimiterText = []` as a premise, as
            `scan_reads_to_end` does, so every hypothesis has its step
            lemma's shape; the theorem discharges the four by `unshelve
            epose proof`.
          - The file's header doc describes the generic induction and
            the three new lemmas.
          - Decision (you, 2026-12-22): a predicate that both cuts
            conclude, so that "cut, then the claim after" is proved once
            per claim rather than once per step; it goes into e3c.
          - `make rocq`: exit 0, 159 closed; `About` on the six new or
            changed lemmas. Stack, cabal, wasm and the metatheory build
            skipped (no `.hs` or `.tex` file changed).
        - [x] **P1.10e3c The proof** (~250 Rocq, ~30 TeX):
          `PartialAhead`, its four steps, `feedPieces_lit_nil`,
          `matchIncrementalWith_prefix_partial`, an example,
          `Assumptions.v`, `thm:prefix-partial` with a proof on paper.
          Approved plan `~/.claude/plans/humming-snuggling-locket.md`
          (rewritten for e3c). Done 2026-12-22 (reviewed). Notes and
          decisions:
          - `CutsTo` (your decision on e3b's review): `lit_cut` and
            `scan_cut` conclude it; `readsAhead_cut` and
            `partialAhead_cut` carry each claim across a cut, so
            `lit_reads` and `scan_reads_delimited` are one line each.
          - Helpers beyond e3's first plan: `properPrefix_app`
            (`Folds.v`), `lit_pieces_partial_from`; `feedPieces_lit_nil`
            now serves `lit_pieces_read_from` too.
          - `scan_partial_to_end`'s premise is unused (nothing is a
            proper prefix of `[]`); kept for `toEndKeeps`'s shape.
          - Size: ~+330 Rocq, +61 TeX, past the ~280 / ~40 guess (the
            proof on paper).
          - Metatheory: `conj:prefix-partial` became `thm:prefix-partial`,
            proved in Rocq with a proof on paper; "rests on" as for
            `thm:round-trip` (drops `lem:delimited-fold-lawful`).
          - Example `prefix_partial_in_pieces` (`x-y,` in `x-`, `y,`),
            replayed in ghci: `OPartial`.
          - `make rocq` 160 closed, `make metatheory` exit 0, `About` on
            the 14 new or changed definitions; stack, cabal and wasm
            skipped (no `.hs` file changed).
    - [x] **P1.10e4 `ambiguousHoles` agrees with the matcher** (~400,
      worked out larger, so split): `conj:ambiguous-matcher`, e2's
      induction up to the first ambiguous hole. Needs e2. Approved plan
      `~/.claude/plans/humming-snuggling-locket.md` (rewritten for e4).
      Choices (you, 2026-12-22): 1 B, any input that starts with what the
      schema renders before its first ambiguous hole, any split, fillings
      ending at their delimiters, rejections accepting their prefixes, no
      finish needed; 2 B, "no empty index repeats" (repeated filled and
      plugged indices allowed); 3 B, `node_reads` made general over
      positions, with `SchemaAt` carrying the ambiguous holes ahead.
        - [x] **P1.10e4a The claim and its test** (~90 Haskell, ~50
          TeX): the claim restated with a counterexample per hypothesis;
          `prop_ambiguousMatcher` widened (`genAmbiguousInput`,
          `genRepeatedLiteral`); the `ambiguousHoles` Haddock.
          Done 2026-12-22 (reviewed). Notes and decisions:
          - The plan's examples run in ghci first: every verdict as
            traced; the third Choice 2 example gives `[1]`, not
            `[1', 3]` (my trace), still a disagreement. Finding: P1.19.
          - Moved out, not copied: `schemaPieces` (from `delimiters`),
            `genFillingEndingAt`, `fillingAlphabet`, `genFillings` (from
            `genFilledInput`), `genRenaming` (from `genRepeatedEmpty`);
            one-letter names renamed in the definitions touched. New:
            `genRepeatedLiteral`, `renderedBefore`, `genAmbiguousInput`,
            the type `AmbiguousCase`. `suchThatMap` imported.
          - `+>` keeps the right operand's filling for filled and plugged
            holes (checked in ghci), as `genRepeatedLiteral`'s doc says.
          - Covers (measured / minimum): text after the hole 96–97 / 45,
            3+ pieces 82–93 / 40, unequal pieces 79–91 / 40, forbids a
            delimiter 73–81 / 35, an empty hole before it 72–78 / 35, a
            filling 72–77 / 35, a repeat 40–48 / 20.
          - Mutations, 3 of 3 each: the matcher naming the next hole of
            the run as ambiguous; `ambiguousHoles` counting plugged holes
            as empty.
          - CHANGELOG: one line under "Changed" for the Haddock.
          - Size: +328/−80 in the spec (the moved helpers), +70 TeX, past
            the ~90 / ~50 guess.
          - `/verify`: stack 258/0 (62.0 s), cabal 258/0 (52.8 s, no
            warnings), wasm 258/0 PASS (164.9 s), metatheory exit 0;
            rocq skipped (no `rocq/` file changed); plan references
            clean.
        - [x] **P1.10e4b The walk over ambiguous positions** (~200, Rocq
          only): `SchemaAt` with the ambiguous holes ahead; `node_reads`
          over position-indexed claims, with a fifth hypothesis.
          Approved plan `~/.claude/plans/humming-snuggling-locket.md`
          (rewritten for e4b). Done 2026-12-22 (reviewed). Notes and
          decisions:
          - Choices (you, 2026-12-22): 1 B, `SchemaAt`'s last conjunct
            says the ambiguous holes ahead are all of the schema's (no
            argument; the list never changes before the stop); 2 B, the
            claim stays indexed by characters, and `node_reads` concludes
            it of `charactersBeforeAmbiguous`, the rendering up to the
            first ambiguous hole. This refines the e4 choice 3 B.
          - Moved here from e4c: the stopping rendering (planned as
            `charactersBefore`), `NoRepeatedEmpty`, and
            `delimiter_filled_apart`, an equation that replaces the
            planned `delimiter_filled_none`.
          - New: `isAmbiguousAt` (now also `ambiguousInRun`'s test),
            `charactersBeforeAmbiguous` with `_cons`, `_nil_compose`,
            `_all`; `delimiter_region_kinds`; `schemaAt_ambiguous`,
            `schemaAt_unseen_ahead`; `none_ambiguous_from_start`; the
            example `rendered_before_the_ambiguous_hole` (`ax-`, checked
            against `renderedBefore` in ghci). `delimiter_rest` restated
            in place over the stopping rendering.
          - `node_reads`'s new hypotheses: `ambiguousOnce` (no empty
            index repeats if the schema has an ambiguous hole; the
            header gives both repeat counterexamples) and
            `ambiguousKeeps`. `noAmbiguous` stays in Section `RoundTrip`
            and isn't an argument of `node_reads`, so the round trip's
            argument order (used by `delimited_matches`) is unchanged.
          - Size: +374/−78, past the ~215 guess.
          - `make rocq` exit 0, 160 closed, 7.9 s; `About` on every new
            or changed definition. Stack, cabal, wasm and the metatheory
            build skipped (no `.hs` or `.tex` file changed).
          - Global rule added at your request: "Plain notation" in
            `~/.claude/rules/plans.md` (no raw LaTeX in plans).
        - [x] **P1.10e4c The proof** (worked out larger, so split).
          Approved plan `~/.claude/plans/humming-snuggling-locket.md`
          (rewritten for e4c). Choice (you, 2026-12-22): 1 B, the walk
          asks its facts about holes only of the holes it reaches; the
          theorem asks them of the holes before its first ambiguous
          hole, and the claim widens "every index defined" to those
          holes. Not a library bug: both findings are about the proof's
          shape (your question, answered in the plan).
            - [x] **P1.10e4c1 The walk's premises** (~120, Rocq only).
              Done 2026-12-22 (reviewed). Notes and decisions:
              - Found while checking the walk against the failure
                claim: `doneKeeps` and `toEndKeeps` were false for it.
                Both now take `ambiguousHoles expSchema = []`, proved by
                the walk (at the last chunk from `SchemaAt`; at an empty
                delimiter from `delimiter_rest`'s new third conclusion,
                same induction; it moved below `ambiguousFrom`).
              - `ReachedHole` and `reachedHole_occurs`; the four facts
                in `NodeReads` as `reachedDefined`, `reachedFillingsEnd`,
                `reachedFillingsAccepted`, `reachedReadBack`.
                `schemaAt_literal` takes the read-back law of its hole;
                `schemaAt_defined` needed no `SchemaAt` and became
                `fillEmptyHoles_defined`.
              - Sections: outer `MatchingRenderings` (context, `Let`s),
                nested `RoundTrip` with its five hypotheses in the old
                order, and `walkEveryHole` giving them to the walk once.
                The three theorems' `About` output matches `HEAD` but
                for line numbers.
              - Size: +228/−146, past the ~120 guess.
              - `make rocq` exit 0, 160 closed, 7.7 s. Stack, cabal,
                wasm and the metatheory build skipped (no `.hs` or
                `.tex` file changed).
            - [x] **P1.10e4c2 The proof** (split, 2026-12-22). Approved
              plan `~/.claude/plans/shiny-wiggling-shamir.md`, with the
              types of both parts. Choice (you, 2026-12-22): 1 B, any
              fold from the first ambiguous hole on, in the theorem and
              the property: the match never calls those folds.
                - [x] **P1.10e4c2a Any fold where the match doesn't
                  reach** (~20 Rocq, ~30 Haskell, ~15 TeX). Done
                  2026-12-22 (reviewed). Notes and decisions:
                  - `node_reads` takes `givenFold` and `reachedFold`
                    (each reached empty hole read by `holeFold`);
                    `walkEveryHole` passes `holeFold` and `eq_refl`.
                    The round trip, the prefix claim and
                    `delimited_matches` print as at `HEAD` (diffed
                    against a `HEAD` build).
                  - `prop_ambiguousMatcher`: every hole but the empty
                    holes before the ambiguous one takes a random fold,
                    `Fun HoleIndex (Maybe FoldChoice)` (`Nothing` the
                    delimited one); `instance Arbitrary FoldChoice` in
                    `Test.Helpers`. Filled and plugged holes before it
                    take a random fold too: theirs is never called.
                  - Cover "the ambiguous hole's fold isn't delimited":
                    measured 77–79% (4 runs), minimum 35.
                  - Mutation, the matcher failing with an ambiguous
                    hole's fold's rejection first (`HExpInternal`):
                    caught 3 of 3 by the widened property, missed 3 of
                    3 by `HEAD`'s.
                  - Metatheory: `conj:ambiguous-matcher` states any fold
                    from the ambiguous hole on; the record names the
                    random folds and the cover.
                  - Size: +42/−22 Rocq (the header doc too), ~+45
                    Haskell, +18 TeX.
                  - `/verify`: stack 258/0 (30.0 s), cabal 258/0
                    (41.8 s, no warnings), wasm 258/0 PASS (233.8 s),
                    rocq 160 closed, metatheory exit 0, fourmolu,
                    columns, names and plan references clean.
                  - Decisions (you, 2026-12-22): `make wasm` always runs
                    in the background (project rule, in `/verify`); no
                    time limit on tests, builds or mutation runs (the
                    watchdog removed from `CLAUDE.md`, `/verify`,
                    `/mutation-check`, the global rules and the
                    contract template).
                - [x] **P1.10e4c2b The proof** (~300 Rocq, ~80 TeX):
                  `FailsWith`, `FailsAhead` and their steps,
                  `ambiguous_ahead` with `isAmbiguousAt_empty`, Section
                  `AmbiguousMatch` (the first ambiguous hole, the split
                  of the indices, no repeated empty index, the facts and
                  folds for the holes before it; `reached_before`),
                  `matchIncrementalWith_ambiguous`, the example
                  `ambiguous_in_pieces`, `Assumptions.v` (161),
                  `thm:ambiguous-matcher` with a proof on paper and
                  "defined" narrowed to the holes before it; the model's
                  `ambiguousHoles` comment brought in line with the
                  Haddock. Done 2026-12-22 (reviewed). Notes and
                  decisions:
                  - The theorem takes only the third text law
                    (`unitExactlyEmpty`): its input is stated as
                    characters. The metatheory says so, and that with
                    the first two laws the input is the rendered text.
                  - No read-back fact asked: under "no empty index
                    repeats" its premise is false. `node_reads`'s
                    inline "ambiguous means empty" proof became
                    `isAmbiguousAt_empty`.
                  - `reached_before`: the count lemmas stated at
                    `HoleIndex` for `lia`, as in
                    `schemaAt_unseen_ahead`.
                  - Example `ambiguous_in_pieces` (`ax-zz` in `a`,
                    `x-z`, `z` on `expAmbiguousRun`): fails at hole 2
                    with `z` unread, before and after the finish;
                    replayed in ghci, same message and unread text.
                  - Size: +377/−34 Rocq (the header doc too), +118 TeX,
                    past the ~300 / ~80 guess, under the 450 stop line.
                  - `make rocq` exit 0, 161 closed; `make metatheory`
                    exit 0; stack, cabal and wasm skipped (no `.hs`
                    file changed).
                  - Review question (you, 2026-12-22): the schema `"a" +>
                    empty 1 +> "-" +> empty 2 +> empty 3` is `==` to its
                    merged form, which matches `ax-zz`, while it fails
                    as ambiguous. Documented behaviour ("Matching is
                    structural"), and no filled result can be `==` to
                    the merged one, since filling breaks the merge.
                    Decision: keep the matcher, and add a public
                    `normalize` (P1.20).
    - [x] **P1.10e5 Own fold and new input** (~300): `conj:own-fold` and
      `conj:fed-suffixes` as corollaries. Needs e1, e2. Split 2026-12-22
      (approved plan `~/.claude/plans/functional-percolating-hanrahan.md`,
      with the claim and the types of e5a2 and e5a3): neither is a
      corollary, since the walk assumes every reached empty hole is read
      by the delimited fold.
      - [x] **P1.10e5a A rejecting fold fails the match at its hole.**
        `conj:own-fold` widened: any input starting with what the schema
        renders before the hole, any split, ambiguous holes after it,
        any fold after it, any fold that rejects with its reason
        whatever it reads.
        - [x] **P1.10e5a1 The claim and its test** (~140 Haskell, ~70
          TeX): `RandomFold`, `randomFoldOf`, `rejectingFoldOf` in
          `Test.Helpers`; `prop_rejectingFold` replaces
          `prop_foldPerHole`; the metatheory restated, with replayed
          counterexamples. Done 2026-12-22 (reviewed). Notes and
          decisions:
          - `conj:own-fold` retitled "A rejecting fold fails the match
            at its hole"; the Q form and `thm:round-trip` follow as
            remarks. Only gap: the text type.
          - `prop_rejectingFold`: half `genDelimitedInput` (repeats),
            half `genAmbiguousInput` (ambiguous holes after the
            rejected one); random split, text after, reason, forbidden
            characters held by no filling before the hole; the
            rejected hole takes `rejectedFold` or `rejectingFoldOf`,
            every other hole its delimited fold or a `randomFoldOf`.
            Covers measured over 3 runs, minimums about half (10 to 45;
            2 for an empty reason, measured ~5%).
          - Counterexamples replayed in ghci on `"a" +> empty 1 +> "-"
            +> filled 4 "q" +> "," +> empty 2 +> "." +> empty 3`;
            undefined index and read-back law argued from the code and
            the model (not buildable with the public API or
            `Data.Text`). No counterexample for "first occurrence":
            noted under e5a3.
          - Mutations (`HExpInternal` scan): rejection checked only at
            the end, end checked before rejection, a filled hole's fold
            called: each caught 3 of 3.
          - `/verify`: stack 265/0 (102.1 s), cabal 265/0 (42.7 s, no
            warnings), wasm 265/0 PASS (196.8 s), metatheory exit 0,
            rocq skipped (no `.v` changed), fourmolu, columns, names
            and plan references clean.
        - [x] **P1.10e5a2 Stops in the walk** (~200–250 Rocq):
          `charactersBeforeStop`, `ReachedHole stopHoles`, `node_reads`
          with `stopHoles`, `stopsEmpty`, `stopKeeps`; the list part of
          `reached_before` shared. Done 2026-12-22 (reviewed). Notes and
          decisions:
          - Beyond the approved types, needed by the proof: `isStopAt`
            (a stop is in the list and empty, so `delimiter_rest` needs
            no new premise); `delimiter_rest` also gives "no empty hole
            ahead" for an empty delimiter; `StopsAbsent`, a premise of
            `toEndKeeps` and `doneKeeps`; `ambiguousOnce` and
            `ambiguousKeeps` take the position and "no stop hole
            behind"; `charactersBeforeStop_all` only for no stops (its
            only use); `fillEmptyHoles_unseen_empty`, `isStopAt_member`,
            `isStopAt_true` factored out.
          - `before_first_occurrence`: the list part of
            `reached_before`, shared with e5a3.
          - The round trip, the prefix claim, the ambiguity theorem and
            `delimited_matches` print as at `HEAD` but for the rename
            (diffed against a `HEAD` build).
          - Size: +407/−165 Rocq (header doc included).
          - `make rocq` exit 0, 170 closed; stack, cabal, wasm and
            `make metatheory` skipped (no `.hs` or `.tex` changed; the
            metatheory names none of the walk's lemmas).
        - [x] **P1.10e5a3 The proof** (~200–250 Rocq, ~80 TeX):
          `matchIncrementalWith_rejected`, an example, `Assumptions.v`,
          `thm:own-fold` with a proof on paper. Split again past ~450.
          Try the proof without `firstOccurrence`: e5a1 found no
          counterexample (a fold belongs to an index, so at a later
          occurrence `foldsBefore` and `rejectsAlways` already clash).
          Re-proposed 2026-12-22, after e5a2 (approved): the position
          premises e5a2 gave `ambiguousOnce` and `ambiguousKeeps` are
          replaced by a test that reads the schema in order,
          `stopBeforeAmbiguous` (an empty stop comes before any
          ambiguous hole); the walk carries "its value here equals its
          value at the start". `firstOccurrence` is dropped: the split
          may be at any occurrence (settled). Done 2026-12-22
          (reviewed). Notes and decisions:
          - `matchIncrementalWith_rejected`, with `scan_fails_rejecting`,
            `reached_before_rejected` and `stopBeforeAmbiguous` (with
            `_cons`, `_nil_compose`, `_true`); `toEndKeeps` and
            `doneKeeps` are refuted directly by the split, since the
            rejected index occurs.
          - Example `rejected_in_pieces` (ax-q,zz in a / x-q / ,zz):
            fails with hole 2's rejection, zz unread, before and after
            the finish; replayed in ghci, the library agrees. A first
            draft wrongly called hole 3 ambiguous (a last hole is
            delimited by the end); dropped.
          - The round trip, the prefix claim, the ambiguity theorem and
            `delimited_matches` print as at `HEAD` (diffed against a
            `HEAD` build).
          - `conj:own-fold` → `thm:own-fold`, proved in Rocq, with a
            proof on paper; rests on nothing in the model.
          - Size: +374/−70 Rocq, +61/−7 TeX.
          - `make rocq` exit 0, 171 closed; `make metatheory` exit 0;
            stack, cabal and wasm skipped (no `.hs` changed); plan
            references clean.
      - [x] **P1.10e5b Fed suffixes** (named "new input" until e5b2a):
        `conj:fed-suffixes`; its own plan, which
        decides how to state it (the chunks a fold is fed show in no
        result). Split 2026-12-22 (approved plan
        `~/.claude/plans/functional-percolating-hanrahan.md`, choice
        "a guard fold"):
        - [x] **P1.10e5b1 The claim and its test** (~130 Haskell, ~50
          TeX): `guardedFold` in `Test.Helpers` replaces the spec's
          `chunkBounded`; `conj:fed-suffixes` restated with the guarded
          fold: every fed text is empty or a suffix of one piece, on
          any schema and input, with each empty index read by the
          delimited fold of its first delimiter and any rejection.
          Done 2026-12-22 (reviewed). Notes and decisions:
          - The stronger form (no "or a suffix of what was handed back")
            held from the first run: the literal after a hole eats the
            delimiter, which starts the handed-back text.
          - `prop_fedTextsArePieceSuffixes`: guarded vs unguarded `alike`
            with the same message, after each piece and the finish
            (`stepResults`); a third each of `genDelimitedInput`,
            `genAmbiguousInput` and `genReachable` renderings, then any
            text; `genSplits` (empty pieces) or short pieces; random
            forbidden characters. Covers measured over 3 runs, minimums
            about half; "the match is done" (~17%) added beyond the plan.
          - Empty pieces need no hypothesis; the remaining two (delimited
            folds, first delimiter) have counterexamples, replayed in
            ghci with the predicted results.
          - Mutations (`scan`, `lit`): a one-character piece joined to
            the next (only the guard sees it), refeeding all text read,
            the literal handing on what it read from earlier pieces:
            each caught 3 of 3 by the guard's message.
          - A first draft generalized `feedPieces`; `stepResults` already
            did the job, so it was reverted and reused.
          - Size: ~+260 spec (the covers' position code), +19 helpers,
            ~+80 TeX.
          - `/verify`: stack 265/0 (62.5 s), cabal 265/0 (32.2 s, no
            warnings), wasm 265/0 PASS (206.5 s), metatheory exit 0,
            rocq skipped (no `rocq/` change), fourmolu, columns, names,
            plan references clean. A local renamed (`fillingPositions`)
            after the full runs; rebuilt with both and the property
            rerun.
        - [x] **P1.10e5b2 The proof**. Split 2026-12-22 (approved plan
          `~/.claude/plans/functional-percolating-hanrahan.md`): the proof
          needs a walk of its own (any input, props filled by what the
          folds read, schema-ambiguous holes passed when a repeated
          filled index delimits them), ~750–850 Rocq in all.
          - [x] **P1.10e5b2a The rename, the statement, the lemmas**
            (~350 Rocq, ~25 TeX): `conj:new-input` renamed
            `conj:fed-suffixes` everywhere (TeX, the property and its
            case types, this file); its conclusion moved from `≈` to
            agreement (same views and outcome), since `≈` is false;
            `guardedFold` in `Folds.v`; a new `MatcherFedSuffixes.v`
            (one line in `_RocqProject`) with `IsPieceSuffix`,
            `AgreeOnPieces`, `PendingInput`, `HandsBackAfter`, and the
            lemmas `delimitedFold_hands_back`, `lit_agrees`,
            `scan_agrees`. Done 2026-12-22 (reviewed). Notes and decisions:
            - Renamed after what the claim says; "the new input" in
              `README.md` and `HExp.hs` is prose about a step's cost
              and stays.
            - The metatheory defines "agree" (≃) beside `≈`, restates
              the conclusion with it, and gives the counterexample to
              `≈` (`empty 1 +> "a" +> empty 2`, piece x, then yy),
              replayed in ghci: plain partial, guarded "hole 1: guard".
              Record: Rocq "in part", naming the three lemmas.
            - Beyond the plan: `IsSuffix` (didn't exist) in `Folds.v`
              beside `IsPrefix`; `feedPieces_cons` in
              `MatcherFunction.v`; the hand-back lemmas live in the new
              file (section `HandBack`), not in `Folds.v`; no import of
              `MatcherRoundTrip` was needed. `guardedFold_outputs` was
              dropped: unused, since the outputs come by computation.
            - Wider than planned: `lit_agrees` takes any literal that
              is comparable with the pending delimiter (one starts the
              other), leaving `skipn (length literal)` of it pending, so
              unit literals pass the delimiter through; its core,
              `literalFrom_agrees`, takes any predicate on the input
              after the literal. The scan lemma is `scanFrom_agrees`,
              with "not ended" as its own hypothesis.
            - Size: +523 new file, +37 `Folds.v`, +7
              `MatcherFunction.v` (~570, past the 450 split mark; it
              compiled whole before the size was seen), +45 TeX, the
              spec rename.
            - Checks: `make rocq` exit 0, 171 closed; the four new
              lemmas closed (scratch `Print Assumptions`); the Rocq
              diff removes no line but a rewrapped header, so no
              existing statement changed; `make metatheory` exit 0, no
              undefined references; stack 265/0 (38.8 s), cabal 265/0
              (25.1 s, no warnings), wasm 265/0 PASS (218.4 s);
              fourmolu, columns, names, plan references clean.
          - [x] **P1.10e5b2b The walk and the theorem**. Split
            2026-12-22 (approved plan
            `~/.claude/plans/functional-percolating-hanrahan.md`), ~450
            Rocq in all. Findings: `SchemaAt`'s "no ambiguous hole
            behind" is false on this walk (a filled repeated index
            delimits a schema-ambiguous hole, as on `empty 1 +> "a" +>
            empty 2 +> empty 1`); and with the pending input stated as
            "a piece suffix, or the delimiter followed by one" the walk
            needs no text law and `lit_agrees` no comparability.
            - [x] **P1.10e5b2b1 The two refactors** (~120): done (reviewed)
              2026-12-22. Notes and decisions:
              - `MatcherRoundTrip.v`: `OccurrencesBehind` (the
                occurrences behind and their holes) out of `SchemaAt`,
                which is restated with it; `occurrencesBehind_start`,
                `_enter_run`, `_hole`, `fillEmptyHoles_empty_unseen`
                (over any props) and `occurrencesBehind_first_delimiter`
                (with or without a delimiter), each used at once by the
                `schemaAt_*` lemma it came from. Four destructuring
                patterns changed, not the 15 the plan counted: the rest
                take only the first part.
              - `MatcherFedSuffixes.v`: `PendingInput` restated as a
                disjunction; its three lemmas keep their statements;
                `lit_agrees` loses its comparability hypothesis;
                `scanFrom_agrees` hands on the delimiter disjunct.
              - Metatheory: the record's wording for `lit_agrees`.
              - Size: +180/−98 lines of diff.
              - Checks: `make rocq` exit 0, 171 closed; the `Check` of
                every theorem in `Assumptions.v` identical to a `HEAD`
                build (1750 lines); the four `MatcherFedSuffixes`
                lemmas closed; `make metatheory` exit 0; plan
                references clean; stack, cabal and wasm skipped (no
                `.hs` changed). Finding: line 27 of
                `MatcherRoundTrip.v` is 81 columns, from before.
            - [x] **P1.10e5b2b2 The walk and the theorem**:
              `PendingAhead`, `fillEmptyHoles_update`, the walk
              `node_agrees`, `Agree`, the theorem
              `matchIncrementalWith_fed_suffixes` (any text type, no
              text law), an example, `Assumptions.v`, the metatheory
              moved to proved with a proof on paper. Its own plan.
              Done 2026-12-22 (reviewed). Notes and decisions:
              - `MatcherRoundTrip.v`: `fillEmptyHoles_agree` and
                `fillEmptyHoles_update`, as planned.
              - `MatcherFedSuffixes.v`: `delimitedFold_not_ended`;
                `Agree`, with `AgreeOnPieces` restated through it;
                section `FedSuffixWalk` with `PendingAhead`,
                `pendingAhead_literal` (one lemma for a node prefix and a
                filled or plugged hole), `pendingAhead_empty` (stated
                over membership, as the walk destructs it), `node_agrees`,
                `start_agrees`, `pieces_agree` and the theorem. The
                theorem's one hypothesis is the guard allowing every piece
                suffix; it prints closed under the global context, with
                the section's `Let`s inlined. `NArith` added to the
                file's imports, for the examples' indices.
              - Examples: `fed_suffixes_in_pieces` (`empty 1 +> "a" +>
                empty 2 +> empty 1`, pieces xa / y / x: partial on both
                sides after each prefix; the finish fails alike, wanting
                hole 1's x after hole 2 read yx), and, beyond the plan,
                `guard_allowing_nothing`, the hypothesis's counterexample.
                Both replayed in ghci: the library gives the same.
              - Metatheory: `conj:fed-suffixes` → `thm:fed-suffixes`,
                widened to any schema and any guard set containing the
                piece suffixes, with the new hypothesis's counterexample;
                record proved in Rocq, rests on nothing in the model; the
                coverage text says why the property's guard is the piece
                suffixes alone (the narrowest guard); proof on paper;
                `guardedFold` in `fact:fold-translation`'s table and
                intro.
              - Size: +468/−10 `MatcherFedSuffixes.v` (~110 of it the
                examples), +43 `MatcherRoundTrip.v`, +2/−1
                `Assumptions.v`, +96/−28 TeX. Past the ~450 Rocq stop
                mark: it compiled whole before the size was seen.
              - Checks: `make rocq` exit 0, 172 closed; the `Check` of
                the 171 earlier theorems identical to a `b3843b5` build
                (1750 lines); `make metatheory` exit 0, no warnings or
                undefined references; plan references clean; stack,
                cabal and wasm skipped (no `.hs` changed).
  - [x] **P1.10f Matching, renaming and `==`** (~300 at first; split
    into f1–f3): matching a renamed schema gives the renamed results,
    and matching respects `==` on schemas with no ambiguous hole (first
    stated "on linear, delimited schemas"). Needs d, e.
    Split 2026-12-22, before it started (approved plan
    `~/.claude/plans/functional-percolating-hanrahan.md`, choice "wide").
    Findings: renaming commutes with matching on every schema, with any
    folds that correspond, one-to-one on the schema's indices; and without
    ambiguous holes `==` is exactly a renaming (`normalForm` merges only a
    pair of consecutive empty holes, whose first is ambiguous), so matching
    respects `==` on every schema with no ambiguous hole, repeats
    included: wider than CLAUDE.md's "exactly on `isLinearDelimited`".
    `prop_matchRespectsEq` cut at one point, permuted only the schema's
    own indices, drew only linear delimited schemas and ignored messages.
    The Rocq model has no renaming.
    - [x] **P1.10f1 The claims and their tests** (~200 Haskell, ~100 TeX):
      `def:renaming`, `conj:match-renamed`, `conj:renaming-equal`,
      `conj:respects-eq` restated over schemas with no ambiguous hole;
      `prop_matchRenamed` and `prop_equalIsRenaming` replace
      `prop_matchRespectsEq`.
      Done 2026-12-22. Decisions:
      - `FedSuffixSource` renamed `RenderingSource`; its two local
        generators hoisted to the top level behind `genSchemaRendering`,
        shared by the fed-suffix property and `prop_matchRenamed`.
      - `delimitedOrRandom` is `prop_rejectingFold`'s otherwise-branch,
        now shared.
      - Views are compared by `showAST`, not `shapeOf`: `shapeOf` loses
        run boundaries (finding, not fixed; its other users take its parts
        apart).
      - `renameMessage` renames the ambiguous and the `hole i: ` forms
        only; the public API builds no undefined-index message.
      - `prop_equalIsRenaming` has five pair sources. `PairNormalized`
        (a schema and its `normalize`) was added because the ambiguous,
        `==`, not-a-renaming region measured 0.78%; `PairCommitted` (one
        filled hole plugged by `commit`) because the mutation "normalForm
        reads filled as plugged" was missed 0/3 without it.
      - The planned mutation "normalForm merges two empty holes across a
        literal" needed `mergeFrom` restructured; replaced by "normalize
        merges an empty hole after any hole".
      Coverage measured (`prop_matchRenamed`): 3+ pieces 90%, random fold
      80%, fresh 80%, names a hole 58%, ambiguous 36%, reachable 34%,
      delimited 30%, done 11%. (`prop_equalIsRenaming`): unambiguous and
      `==` 35%, unambiguous not `==` 28%, sources 18–23%, repeated 9%,
      filled against plugged 7.9%, ambiguous `==` not a renaming 6.2%.
      Minimums at about half. Mutations (3 runs each): ambiguity by index
      order 3/3, message index plus one 3/3, filling recorded only at even
      indices 3/3, normalForm skips relabelling 3/3, filled read as plugged
      3/3 (after `PairCommitted`), normalize merges after any hole 3/3.
      Checks: stack 266/0 (40.3 s), cabal 266/0 (34.8 s, no warnings),
      wasm 266/0 PASS (153.2 s); fourmolu, 80 columns, names, plan
      references clean; `make metatheory` exit 0; `make rocq` skipped
      (no `.v` changed).
      Size: Haskell +454/−63, TeX +132/−15, over the ~200/~100 estimate
      (hoisting, the `RenamedCase` record, five pair sources).
    - [x] **P1.10f2 Matching commutes with renaming, in Rocq** (~500 at
      first; split into f2a and f2b): a renaming relation on structures,
      props, views and outcomes; `lit`, `scanFrom`, the walk; the
      theorem; an example.
      Split 2026-12-22, before it started (approved plan
      `~/.claude/plans/functional-percolating-hanrahan.md`): the model had
      no renaming, the matcher reads an index in five places (`caseHole`,
      `delimiter`, the props updates, the views, the messages), and the
      whole came to ~750. Decision: props are related by kind
      (`holeKind`), as `def:renaming` says; on props with `HPropsOk` that
      is the same as field by field, and no proof needs `HPropsOk`, so no
      lemma assumes it.
      - [x] **P1.10f2a Renaming in the model** (~350): `Renaming.v`.
        Done 2026-12-22. Decisions:
        - `renameHole` is in `HExp.v`; `normalForm` and `normalFormInline`
          use it in place of their two local `relabel`s.
        - `caseHole_kind`, `delimiter_cons` and `delimiter_nil_compose`
          moved from `MatcherRoundTrip.v` to `HExp.v`, so that
          `Renaming.v` can come before `MatcherRoundTrip.v`.
        - `delimiter_region_kinds` is now the identity case of
          `delimiter_renamed` (statement unchanged).
        - `Renaming.v` sits after `MatcherInvariants.v`, not `HExp.v`: it
          reuses `matchedIndices` and `holeIndices_inContext`, and the
          views come from `Matcher.v`.
        - One lemma, `renamedProps_changedAt`, carries the injectivity
          argument; each update lemma is its instance. No `filledWith`
          wrapper: its two components have their own lemmas.
        - `RenamedViews` and `IsRenaming` are in f2a; `renameMessage` and
          `renameOutcome` wait for f2b, which imports the matcher.
        Checks: `make rocq` exit 0, 184 closed (172 + 12); the 172 earlier
        statements are identical to a build before the change (`Check` of
        each); no proof outside the moved lemma needed a change;
        plan-reference hook and grep clean; no `.hs` or `.tex` change, so
        no Haskell suite and no `make metatheory`.
        Size: `Renaming.v` 628 lines (docs and three worked examples
        included), `HExp.v` +57/−18, `MatcherRoundTrip.v` +8/−72; over
        the ~350 estimate.
        Finding: `MatcherRoundTrip.v` line 27 is 81 columns, from before.
      - [x] **P1.10f2b The result builders, the walk and the theorem**
        (~400 Rocq and ~30 TeX at first; split into f2b1 and f2b2):
        `renameMessage`, `renameOutcome`, the result relation; failed,
        done, `literalFrom` and `scanFrom` keep it; the walk `node`;
        `matchIncrementalWith_renamed`; an example; `conj:match-renamed`
        moved to proved.
        Split 2026-12-22, before it started: counted again it came to
        ~550–650, and its builders would have copied `EveryView`'s.
        Choice (your call, B): the four builder lemmas are proved once,
        for a general relation between two results, and `EveryView` and
        renaming are instances. Findings: `everyView_intro` was dead code
        (deleted in f2b1); `prop_matchRenamed` never draws an undefined
        index, though the tests could build one (follow-up: P1.21).
        - [x] **P1.10f2b1 Related results** (~200): `ResultsRelate` in
          `MatcherFunctionViews.v`. Done 2026-12-22. Decisions:
          - `ResultsRelate viewsRelate outcomesRelate` with
            `resultsRelate_failed`, `_done`, `_literalFrom`, `_scanFrom`;
            the last takes two hole indices, since only the messages name
            the hole.
          - `resultsRelate_failed` allows different unread inputs on the
            two sides (the outcome relation decides); `_done` keeps one
            leftover, since more input adds the same to both.
          - `everyView_resultsRelate` turns `EveryView` into the instance
            (a result with itself, `holds` on the first views, no outcome
            check); the four `everyView_` lemmas keep their statements and
            sections, reproved in a few lines each. `everyView_intro`
            deleted.
          - `AgreeOnPieces` is not an instance (it restricts the further
            pieces and threads allowed inputs) and stays.
          Checks: `make rocq` exit 0, 188 closed (184 + 4); the 184 listed
          statements and the `everyView_` lemmas and `node_views` are
          identical before and after (`Check`; only `About`'s line numbers
          moved); rebuild of the file 9.1 s; 80 columns, plan-reference
          hook and grep clean. `/verify`: steps 1–4, 6, 7 skipped (no
          `src/`, `quickcheck/`, `test/`, build or `docs/metatheory/`
          file changed); 5 and 8 pass.
          Size: `MatcherFunctionViews.v` +180/−49.
        - [x] **P1.10f2b2 The walk and the theorem** (~400 Rocq, ~40 TeX):
          `renameMessage`, `renameOutcome`, `RenamedResult` as an
          instance of `ResultsRelate`; `node_renamed`;
          `matchIncrementalWith_renamed`; worked examples;
          `conj:match-renamed` moved to proved with a proof on paper; a
          line in `_RocqProject`, asked for in its plan. Its own plan.
          Done 2026-12-23. Decisions:
          - New `rocq/theories/MatcherRenaming.v`: `renameMessage`,
            `renameOutcome`, `IsRenamedOutcome`, `RenamedResult` (an
            instance of `ResultsRelate`); section `RenamedWalk` over the
            schema, the map, injectivity, both folds and the fold
            correspondence; `node_renamed`; `matchIncrementalWith_renamed`
            outside it, from `IsRenaming`. Width: any text, filling and
            character types with the four instances and no law, any
            props (no `HPropsOk`), any first input and further pieces.
          - The walk's invariant: the matched nodes' and the rest's
            indices are the schema's; inside a run, the done holes and
            those ahead are the run's; props reached and schema props are
            `RenamedProps` on the schema's indices.
          - Examples (changed from the plan, for a reason): every hole is
            read by one `-`-delimited fold (`dashFold`), not
            `firstDelimitedFolds`. With per-schema folds, collapsing both
            indices to 1 also breaks the fold correspondence (hole 2 has
            no delimiter in `expDashed`), so the example would not isolate
            injectivity. Three: done renamed, rejected renamed (with the
            direction of `renameOutcome`), and the collapsed map, with
            its structure and kinds renamed (`collapsed_renamed_but_not_
            injective`) and its outcome not renamed
            (`collapsed_not_renamed`).
          - The metatheory's counterexamples had the same flaw (holes 1
            and 2 read by different folds); rewritten with δ₋ for every
            hole, and the folds counterexample with θ the identity. They
            now say the model gives the results (the Rocq examples); the
            library was not run on the new folds.
          - No `MatcherRoundTrip` import in the end, so the
            `_RocqProject` line sits after `MatcherRoundTrip.v` as
            approved, though nothing there requires the order.
          - The test record names two gaps: no undefined index, and no
            props giving an index two kinds (the generators merge indices
            within one kind only).
          Checks: `make rocq` exit 0, 190 closed (188 + 2); the 188
          listed statements identical before and after (`Check` of
          each); `MatcherRenaming.v` compiles in about 0.2 s;
          `make metatheory` exit 0, final pass with no warning or
          undefined reference, and the same 8 overfull boxes as HEAD;
          80 columns on every added line; plan-reference hook and grep
          clean. No `.hs` file changed, so no Haskell suite ran.
          Size: `MatcherRenaming.v` 389 lines; `metatheory.tex`
          +124/−21.
    - [x] **P1.10f3 Renaming and `==`, in Rocq** (~400 at first; split
      into f3a and f3b): a renaming keeps `normalForm`; without ambiguous
      holes equal normal forms give a renaming; matching respects `==`;
      CLAUDE.md corrected.
      Split 2026-12-23, before it started (approved plan
      `~/.claude/plans/fancy-juggling-neumann.md`): counted again it came
      to ~650–750 Rocq and ~100 TeX. The model had no lemma on the
      first-occurrence labels; the converse must build the renaming from
      two label tables; and `firstDelimiter` must commute with renaming
      before the first-delimiter folds correspond.
      - [x] **P1.10f3a A renaming is equal** (~300 Rocq, ~50 TeX):
        `normalForm_renamed`; `conj:renaming-equal` becomes
        `thm:renaming-equal`. Done 2026-12-23. Decisions:
        - `addLabel` and `labelTable` hoisted to `HExp.v`;
          `normalForm` and `normalFormInline` use them in place of their
          two local copies. `normalForm_inline` and `normalForm_ext`
          match `labelTable ?indices` instead of the `fold_left` term.
        - `NatMap.size_insert_new` (through `rawInsert_length_new`).
        - New `rocq/theories/NormalFormRenaming.v`: `RenamedLabels`
          (the fold invariant), `renamedLabels_addLabel`,
          `renamedLabels_fold`, `labelTable_renamed`,
          `addLabel_fold_member`, `labelTable_defined`,
          `holeIndexOf_renameHole`, `mergeAfter_renamed`,
          `merge_renamed`, `holeRuns_renameStructure`,
          `mergedRun_renamed`, `normalForm_renamed`. Width: any text and
          filling types, any props (no `HPropsOk`), any schema.
        - Changed from the plan, for a reason: the `_RocqProject` line
          sits after `NormalizeLaws.v`, not `Normalize.v`, since the
          proof reuses `mergeFrom_incl`; and `labelTable_defined` came
          forward from f3b, since the relabel falls back to the index
          itself on a missing label, so the proof needs every merged
          index labelled.
        - Choice (a): the labels are stated by a fold invariant, not by
          positions in a deduplicated list.
        - Examples (`NormalFormRenamingExamples`): `dashed_isRenaming`
          and `dashed_equal` (an instance of the theorem),
          `merged_run_equal`, `collapsed_not_equal`.
        - Metatheory: theorem, record (Rocq status, rests on
          `lem:merge` and `lem:normalize-inline`), a proof on paper in
          five steps, the summary row; the references renamed. The test
          record and its gap are unchanged.
        - Rolled in after review, at your request: `MatcherRoundTrip.v`
          line 27 (a comment, 81 columns, from before) rewrapped; every
          `.v` file under `rocq/` is now within 80 columns.
        Checks: `make rocq` exit 0, 195 closed (190 + 5: `size_insert_new`,
        `labelTable_renamed`, `labelTable_defined`, `merge_renamed`,
        `normalForm_renamed`); the 190 earlier statements identical
        before and after (`Check` of each); `NormalFormRenaming.v`
        compiles in about 0.2 s; `make metatheory` exit 0, no warning or
        undefined reference, the same 8 overfull boxes as HEAD (built in
        the scratchpad, same widths); 80 columns on every added line;
        plan-reference hook and grep clean. `/verify`: steps 1–3, 6, 7
        skipped (no `src/`, `quickcheck/`, `test/` or build file
        changed); 4, 5 and 8 pass.
        Size: `NormalFormRenaming.v` 454 lines (docs and examples
        included), `HExp.v` +16/−14, `NatMap.v` +28, TeX +67/−11.
      - [x] **P1.10f3b Equal is a renaming; matching respects `==`**
        (~400 Rocq, ~50 TeX): no ambiguous hole means `normalize` keeps
        the structure; the renaming built from two equal normal forms
        (`labelTable_injective` beside `labelTable_defined`);
        `firstDelimiter` renamed; matching respects `==`, views equal
        under `==` by `normalForm_renamed`; the counterexample
        `empty 1 +> empty 2 +> "a"`; `conj:respects-eq` becomes a
        theorem; CLAUDE.md's "Matching is structural" corrected. Its own
        plan.
        Done 2026-12-23. Approved plan
        `~/.claude/plans/recursive-snacking-pinwheel.md`. Decisions:
        - `labelTable_injective` (fold invariant `DistinctLabels`,
          `distinctLabels_addLabel`, `distinctLabels_fold`) beside
          `labelTable_defined` in `NormalFormRenaming.v`.
        - New `rocq/theories/MatcherRespectsEquality.v`, last in
          `_RocqProject` (it reuses `delimiter_at_empty`):
          `noAmbiguousInRun_noAdjacentEmpty`, `noAmbiguous_noAdjacentEmpty`,
          `normalize_unambiguous`; `labelOf`, `partnerIndex`,
          `partnerIndex_label`; `renameHole_sameKind`; section
          `EqualViews` (the pattern of `normalized_sound`: the normal
          form's local view function as a variable with its two
          equations, taken from the goal; `normalForm` not refactored)
          with `runs_equal_renamed` and `views_equal_renamed`;
          `equal_isRenaming`; `renameOccurrence`, `isEmptyHole_renamed`,
          `delimitersFrom_renamed`, `delimitersFrom_indices`,
          `firstDelimiter_renamed`; `EqualViews`, `RenamedEqualViews`,
          `matchIncrementalWith_respectsEq` (any folds that correspond),
          `matchIncrementalWith_respectsEq_firstDelimited`.
        - Choice (a): the partner is found by label, not by position.
        - Changed from the plan, for a reason: `RenamedEqualViews` names
          the views relation, which both theorems use, instead of one
          lambda written twice.
        - Examples (`MatcherRespectsEqualityExamples`): `dashed_partners`,
          `dashed_renamed_by_partners` (an instance), `repeated_matches_alike`
          (`isLinearDelimited` false, same outcome), `ambiguous_equal` and
          `ambiguous_matches_differently` (the counterexample).
        - Metatheory: `conj:respects-eq` is now `thm:respects-eq`, in three
          parts (renaming; any corresponding folds; the first-delimiter
          folds), with its hypotheses' counterexamples, the Rocq record, a
          proof on paper in five steps and the summary row. The test record
          and its gap are unchanged.
        - Docs, at your request in this task: the claim "respects `==`
          exactly when `isLinearDelimited` holds" corrected in README.md,
          the module header of `HExp.hs`, the Haddock of
          `matchIncrementalWith` and CLAUDE.md; a CHANGELOG "Fixed" entry.
          Also, at your request, the pre-existing Haddock warning
          `'normalize'' is out of scope` (the `normalForm` Haddock in
          `HExpInternal.hs`) fixed by rewording.
        Checks: `make rocq` exit 0, 200 closed (195 + 5:
        `labelTable_injective`, `equal_isRenaming`, `firstDelimiter_renamed`,
        `matchIncrementalWith_respectsEq`, the corollary); the 195 earlier
        statements identical (`Check` of each); `make metatheory` exit 0,
        no warning or undefined reference, the same 8 overfull boxes as
        HEAD; the `.hs` changes are comments only (comments stripped,
        diffed against HEAD, blank lines ignored); fourmolu, 80 columns,
        `make d` exit 0 with no Haddock warning; plan-reference hook and
        grep clean. Stack, cabal and wasm runs skipped, by your decision
        for this task only.
        Size: `MatcherRespectsEquality.v` 805 lines (docs and examples
        included), against ~500 planned; `NormalFormRenaming.v` +66/−1;
        TeX +100/−18.
  - Done 2026-12-23: every sub-task closed (a, b, c and f ticked; d and
    e have no box of their own, and all their parts are ticked). Ticked
    at your request.
- [x] **P1.11 (future) The library's folds are lawful.** `foldFilling` and
  the ready-made folds of `FillingFolds` meet the fold laws, on which the
  matcher claims rest. Not in this milestone. Needs P1.10c (done).
  - Also (added 2026-12-24, an open question from P1.17a4h–a4k): does
    `pairFold` hold its fillings (`def:holds-fillings`)?
    `lem:library-folds-hold` lists `listFold`, which need not hold, but
    says nothing of `pairFold`. My guess: it holds them when its second
    fold does, like the proved "pairFold keeps its fillings when its
    second fold does". Settle it with a proof or a counterexample, add
    it to `lem:library-folds-hold` with its property, and record any
    counterexample.
  - Started 2026-12-27, as one task with D1.1 (your call). Approved plan
    `~/.claude/plans/dreamy-meandering-robin.md`. Your call: the Rocq
    lemma on `foldChunks` gets a new QuickCheck property over chunk
    machines (built in `Test.Helpers`, so the spec stays on the public
    API). Each part ends at your review; parts 3–7 come back to plan
    mode for their types first.
    - [x] 1. D1.1: the paper section. Done 2026-12-27 (reviewed).
    - [x] 2a. `foldChunks` in Rocq (`MachineFolds.v`): lawful when its
      step reads in turn and a rejected state stays, each hypothesis
      shown needed; `lawful_byOutputs` generalizes
      `foldByTextRead_lawful`; the property "foldChunks over any machine
      that reads in turn"; `def:folds` generalized to chunk machines;
      `lem:chunk-machine-folds`; experiment `machine-fold-examples`.
      Done 2026-12-27 (reviewed, with the Haddock fix); nightly
      green: `logs/nightly/2026-12-27-2045`.
      - Rocq: `foldChunks_reached`, `foldChunks_lawful`,
        `machineExpected_lawfulByTextRead`, `readsInTurn_needed`,
        `rejectionStays_needed`, all closed in `Assumptions.v`
        (`make rocq` 12.3 s).
      - Off-plan, for review: the state relation `ObservedAs` came back
        (the proof needs "a state stands for a text"); new helpers
        `stateShown`, `completeShown`, `pickedShown`, `latestWithin_step`
        and three `pickedFilling` lemmas (`_longest_iff`, `_none_iff`,
        `_snoc`); `machinePrefixStates` returns `NonEmpty` (`DT.initsNE`)
        so the oracle reads the text and final state off its last entry;
        `machineReadUnlessRejected` is no longer exported (its only
        outside use was the old oracle); `ChunkMachineState` holds the
        text read as one `Text`, not chunks.
      - Coverage measured over 1000 cases, minimums at about half.
      - `/mutation-check`: caught 3/3 — `latestWithin` walking past a
        rejection, `sinceComplete` dropping `lastComplete`, an end showing
        `result endState`, an empty chunk stepped. The last was missed at
        first (the test step on an empty chunk was the identity); fixed by
        making that step reject. Missed, equivalent: `latestWithin` also
        taking the whole chunk (under the hypotheses `completeAt next`
        covers it, and a rejected end state stops the walk).
      - Experiment: all five examples agree with the library.
      - `make t` green (368 examples, 593.6 s), and again after the
        empty-chunk fix (368, 517.2 s). My 1–1½ min estimate misread the
        handoff: the full stack suite takes 520–600 s.
      - Your call 2026-12-27: `foldChunks`' Haddock said "lawful only
        when"; reworded to "lawful when", with the conditions as Rocq
        states them, that neither can be dropped, and that the step never
        sees an empty chunk. The metatheory's paragraph before
        `conj:text-folds-read` made the same claim and now cites
        `lem:chunk-machine-folds`. Comment only: `make b` and `make d`
        clean, `make t` not rerun. No CHANGELOG entry: `foldChunks` isn't
        public.
    - Parts 2b to 7 (2026-12-27, your call: one plan for all of them):
      approved plan `~/.claude/plans/serialized-juggling-sedgewick.md`,
      rechecked for duplication once. Your calls: Rocq also proves
      orFold keeps (part 2 of `lem:or-fold-lawful`) and
      `lem:list-fold-keeps`; lemmas with no paper proof get "proved in
      Rocq" and an outline. Each part still ends at your review.
    - [x] 2b. `foldFilling` lawful for every machine, showing
      `def:folds`; part 3 of the keeping and holding lemmas;
      `wholeFold`, `textFold`; `conj:fold-filling-lawful` becomes
      `lem:fold-filling-lawful`.
      Done 2026-12-27 (reviewed, with the off-plan helpers below).
      - Rocq (`MachineFolds.v`): `readUnlessRejected`,
        `readByCharacters`, `foldFilling`, `foldFilling_lawful`,
        `foldFilling_showsMachineFold`, `foldFilling_keepsFillings`,
        `foldFilling_holdsFillings`, `wholeFold`, `wholeFold_lawful`,
        `wholeFold_shows`, `textFold`, `textFold_lawful`, all closed in
        `Assumptions.v`. Helpers: `readUnlessRejected_rejected`,
        `readByCharacters_rejected`, `stateAfter_machine`,
        `foldFilling_after`, `machineFilling_unrejected`,
        `machineState_holds`, `wholeFold_readsInTurn`,
        `wholeFold_rejectionStays`.
      - Off-plan, for review: `readByCharacters` names the chunk step,
        which the plan's sketch wrote inline (the library's
        `DT.foldl' readUnlessRejected`); proofs state hypotheses over it.
        `keepChunk_joined` takes the "two kept chunks join as one" step
        out of `changingRejected_readsInTurn`, which now uses it, as
        `wholeFold` does (and part 3's `keptTextStep` will).
        `shortestAccepted_none` (`Folds.v`): with no accepted prefix,
        every prefix is refused. Keeping and holding take their
        conditions as `isFilling … = false/true`.
      - Metatheory: `lem:fold-filling-lawful` (proved in Rocq, short
        paper proof from `lem:chunk-machine-folds`; the Haskell
        convergence half rests on `lem:fold-filling-visited` and
        `ax:haskell-seq`); part 3 of keeping and holding and
        `lem:whole-fold-shows-parser`: Rocq proved; `conj:folds-lawful`'s
        Rocq record names the eight `foldFilling` folds, `wholeFold`,
        `textFold`; `sec:fold-filling-one-state-type` and
        `cor:fold-filling-one-state-type` no longer say machine folds
        aren't modelled; `fact:fold-translation` rows and shape note;
        summary table.
      - Checks: `make rocq` 13.1 s, closed; `make metatheory` clean (no
        undefined references, the same 16 overfull boxes as `HEAD`);
        plan-reference check clean. No Haskell suite: no `.hs` change.
    - [x] 3. `spanFold`/`nonEmptyFold`, `realFloatFold`.
      Done 2026-12-27 (reviewed). Approved plan (part 3 rechecked
      against the code, `/recheckplan` once):
      `~/.claude/plans/atomic-swimming-moonbeam-of-5849a330-7994-4fe5-9fbd-78196364f2e7.md`.
      - Rocq (`MachineFolds.v`): `SpanReading`, `spanStep`, `spanResult`,
        `spanRejection`, `spanFold`, `nonEmptyFold`; `keptTextStep`,
        `keptTextResult`, `keptTextRejection`, `realFloatFold`, over any
        automaton and conversion; `spanFold_lawful`,
        `nonEmptyFold_lawful`, `realFloatFold_lawful`, with no
        hypotheses, and the example `span_cut`, all closed in
        `Assumptions.v`.
      - Changed from the parts 2b-7 sketch: the step reuses
        `readByCharacters` and `keepChunk`; `advance` is
        `readCharacter`, since the model's argument is total.
      - No new experiment: `span_cut` replays the `lettersAB` traces of
        `experiments/validatefold-rejection`. That script no longer
        loads (its README said so; the plan missed it), so the three
        traces were evaluated on their own in ghci: they match the old
        log. `experiments/combinator-fold-examples/` starts in part 4.
      - `realFloatFold` has no worked example: its automaton is an
        argument, so an example would mostly test a toy automaton. Its
        model is checked by reading only; the metatheory says so.
      - Metatheory: the record of `conj:folds-lawful` (only the five
        combinators are left), the `foldChunks` paragraph,
        `fact:fold-translation` (rows, two shape differences, example).
      - Checks: `make rocq` 13.6 s, 269 closed; `make metatheory` clean
        (the same 16 overfull boxes); plan-reference check clean. No
        Haskell suite: no `.hs` change.
      - Finding, fixed 2026-12-28 (your request): `spanFold`'s Haddock
        example had its output on the `>>>` line. The example, run in
        ghci, prints what the documentation now shows.
      - [x] Finding: `conj:text-folds-read` could be proved for
        `spanFold` and `nonEmptyFold`. Done 2026-12-28 (your request;
        reviewed). Approved plan:
        `~/.claude/plans/zippy-tumbling-whisper-of-80313468-6863-45b5-adf7-550aa12899f6.md`.
        - Rocq: `ReadsBy` (`Folds.v`), for any fold; `foldChunks_after`,
          `foldChunks_readsBy`, `expectedSpan`, `expectedNonEmpty`,
          `spanState_after`, `spanFold_readsBy`, `nonEmptyFold_readsBy`
          (`MachineFolds.v`). The three theorems are in `Assumptions.v`.
          `foldFilling_after` is now an instance of `foldChunks_after`.
        - Metatheory: `def:reads-by` and `lem:span-folds-read` split off
          `conj:text-folds-read`, which keeps `charFold` and
          `keywordFold`; records, translation and status rows to match.
        - Off-plan: the plan's counterexample for `onlyCompletable` also
          broke `rejectionStays`, so it was replaced. A scratch script
          proved that each of the three keeps the other hypotheses; it is
          not in the repo. Two metatheory tables that had outgrown their
          page were split.
        - Checks: `make rocq` 37 s, 325 closed, no axioms;
          `make metatheory`, no undefined reference (the same 16 overfull
          boxes); 80 columns and plan references clean. No Haskell suite:
          no `.hs` change.
        - Offered next: `charFold` and `keywordFold`, through
          `foldChunks_readsBy`. Taken, the next item.
      - [x] The rest of `conj:text-folds-read`: `charFold` and
        `keywordFold`. Done 2026-12-28 (your request; reviewed). Approved
        plan:
        `~/.claude/plans/lively-crunching-flurry-of-68bc4cd9-a55c-44b9-822b-c9bccd6d3da5.md`
        (since overwritten by the next item's plan).
        - Rocq: `charFold`'s machine, `expectedChar` and
          `charFold_readsBy` (`MachineFolds.v`); `KeywordFold.v`, new:
          `lookupKey`, the trie, `keywordFold`'s machine and
          `keywordFold_readsBy`, for every list of words and any
          messages. Neither theorem has a hypothesis.
        - Decided: a trie's children are a list of pairs, not a map, and
          the messages are arguments; both are recorded as shape
          differences. `KeywordTrie` turns off Rocq's automatic induction
          schemes, which warn for a type nested in pairs.
        - Metatheory: the conjecture is now `lem:text-folds-read`, with a
          proof on paper, and covers `enumFold` as an instance.
        - Experiment `machine-fold-examples`: five more examples, all
          agree with the library.
        - Off-plan: one more lemma, `keywordFold_state`; the example with
          no words reads nothing, not the empty text.
        - Checks: `make rocq` 17 s, 329 closed; `make metatheory` clean
          (the same 16 overfull boxes). No Haskell suite: no `.hs` change.
      - [x] Which text folds keep and hold their fillings, in Rocq. Done
        2026-12-28 (your request; reviewed). Approved plan: the same file.
        - Rocq: `readsBy_keepsFillings` and `readsBy_holdsFillings`
          (`Folds.v`), for any fold that reads by an oracle;
          `charFold_holdsFillings`, `spanFold_holdsFillings`,
          `nonEmptyFold_holdsFillings` (`MachineFolds.v`);
          `keywordFold_keepsFillings` and `keywordFold_holdsFillings`,
          the latter both ways (`KeywordFold.v`).
        - Decided: through the oracle, not `foldFilling_keepsFillings` and
          `foldFilling_holdsFillings`, which look at states and give one
          direction only.
        - Metatheory: `lem:reads-by-keeps-holds`, new; the records of
          `lem:library-folds-keep` and `lem:library-folds-hold`, still in
          part. Gap recorded: no property over a fold with an arbitrary
          oracle.
        - Off-plan: the plan said `validateFold atMost100 naturalFold`
          rejects at `1000`; it shows a reason there and rejects at
          `1000,`, as the unit test checks. The new lemma stands after
          `def:holds-fillings`, not after `lem:text-folds-read`.
        - Checks: `make rocq` 23 s, 336 closed, no axioms;
          `make metatheory` clean (16 overfull boxes); 80 columns and plan
          references clean. No Haskell suite: no `.hs` change.
        - Left in Rocq: keeping for `textFold`, `wholeFold` and
          `realFloatFold`, holding for the first two; the machines of the
          digit folds, `decimalFold` and `clockFold` aren't modelled. Done
          in the next item.
      - [x] The rest of keeping and holding, in Rocq. Done 2026-12-28 (your
        request; reviewed). Approved plan:
        `~/.claude/plans/dynamic-soaring-fiddle-of-8d5a9f77-b675-4fc2-bea8-8a1e9d42950f.md`
        (since overwritten by the next item's plan).
        - Rocq, `MachineFolds.v`: `foldChunks_keepsFillings` and
          `foldChunks_holdsFillings`, for any chunk machine, of which the
          two `foldFilling` theorems are now corollaries; keeping for
          `wholeFold` and `realFloatFold`, holding for `textFold`, and
          when `wholeFold` holds, both ways.
        - Rocq, `NumberFolds.v`, new: the machines of `digitsFold`,
          `decimalFold` and `clockFold`, and `realFloatFold`'s automaton.
          `digitsFold` holds its fillings; `decimalFold` and `clockFold`
          keep them; those two and `realFloatFold` don't hold them.
        - Metatheory: `lem:library-folds-keep` is proved in Rocq.
        - Experiment `machine-fold-examples`: twelve more examples, all
          agree with the library.
        - Left: keeping and holding for a chunk machine in general have no
          property of their own.
      - [x] `enumFold` holds its fillings at `Ordering` and `Bool`, and one
        step shared by three folds. Done 2026-12-28 (your request;
        reviewed; nightly pending). Approved plan: the same file.
        - Rocq (`KeywordFold.v`): `keywordFold_holdsFillings_wordsApart`
          (no word starts another one: enough, not needed), `enumFold`,
          `orderingFold_holdsFillings`, `boolFold_holdsFillings`.
          `lem:library-folds-hold` is now proved in Rocq. That `show`
          prints those names is checked by `machine-fold-examples`.
        - Haskell: `advanceOrReject`, not exported, replaces the step that
          `decimalFold`, `clockFold` and `realFloatFold` each wrote out.
          No change for users, so no CHANGELOG entry.
        - Decided: it takes `rejection`, so that a rejected state stays as
          it is. `realFloatFold` steps its state outside `foldFilling`, and
          without the check it would give a later character's reason.
        - Decided: no `INLINE` pragma. Allocation is the same to the byte,
          and the medians differ by at most 1.9%, within the spread
          (`experiments/advance-or-reject-cost`; stack's GHC only).
        - Mutants, 3 runs each: staying put instead of rejecting is caught
          for all three folds. Dropping the check is caught for
          `realFloatFold`; for the other two it changes nothing, since
          `foldFilling` never steps a rejected state.
        - Checks: stack 378/0 (807 s), before one comment line was added,
          which was then built; `make rocq` 19 s, 356 closed, no axioms;
          `make metatheory` clean (16 overfull boxes); haddock, fourmolu,
          80 columns and plan references clean. Skipped: cabal and wasm,
          for the nightly.
    - [x] 4. `orFold`, `eitherFold`, `withEndValue`.
      Done 2026-12-27 (reviewed). Approved plan (`/recheckplan` once):
      `~/.claude/plans/zippy-chasing-tulip-of-8f82c375-2df3-4690-9aff-e19a6a760b12.md`.
      - Rocq (`OrFold.v`, new): `LeftPast`, `withEndValue`,
        `settledRightValue`, `settledSides`, `pastAfter`,
        `eitherOutputs`, `alternativesWith`, `orFold`, `eitherFold`, for
        any join of two reasons; `orFold_reached`,
        `orOutputsAt_lawfulByTextRead`, `orFold_lawful`,
        `orFold_keepsFillings`, `eitherFold_lawful`,
        `eitherFold_keepsFillings`; three examples; and
        `orFold_keeping_needsLawful`, all closed in `Assumptions.v`.
      - Changed from the parts 2b-7 plan: `lawful_byInvariant` became
        `outputs_byInvariant` (the keeping proof needs the outputs, not
        only lawfulness), with its invariant over the pieces read, not
        their text. Parts 5 to 7 use it with `lawful_byOutputsAt` (an
        "if and only if"), as `foldChunks_lawful` now does.
      - Shared: `isSuffix_by_length` and `dropEnd_app` in `Folds.v`;
        `ReadsPiecesAtOnce` and `lawful_pieces` moved there from
        `MatcherFunction.v`; `lettersAB` is a definition of
        `SpanFoldExamples`.
      - Off-plan, for review: `longerEnd`, `settledEnd`,
        `unexpectedCharacter`.
      - Decided: keeping is stated for lawful sides. "Each side hands
        back only text it has read" would be enough, but needs a new
        predicate and a wider property.
      - Metatheory: `lem:or-fold-lawful` proved in Rocq, with why lawful
        sides are needed; a second translation table, for the
        combinators; the records of `conj:folds-lawful` (three
        combinators left), `conj:fold-map-commutes`,
        `lem:library-folds-keep` and `lem:library-folds-hold`.
      - Experiment `combinator-fold-examples`, started: all three
        examples agree with the library.
      - Checks: `make rocq` 14.0 s, 283 closed; `make metatheory` clean
        (the same 16 overfull boxes); plan-reference check clean. No
        Haskell suite: no `.hs` change.
      - Offered: parts 1 and 2 of `conj:fold-map-commutes` in Rocq, from
        `orOutputsAt`. Done with part 5, by another route.
    - [x] 5. `validateFold`.
      Done 2026-12-27 (reviewed). Three approved plans (`/recheckplan`
      once), each written over the one before; the last, for `orFold` and
      `eitherFold`, is
      `~/.claude/plans/wise-dancing-kernighan-of-45efc44a-ca20-4f5b-a53c-421401b80ff9.md`.
      - Rocq (`ValidateFold.v`, new): `checkReading`, `checkedEnd`,
        `validatedEnd`, `validateFold`, `checkedOutputs`,
        `validateOutputsAt`; `validateFold_reached`,
        `validateOutputsAt_lawfulByTextRead`, `validateFold_lawful`, for
        every check; three examples; and `validateFold_needsLawful`.
      - Changed from the parts 2b-7 plan: the proof goes through
        `outputs_byInvariant` and `lawful_byOutputsAt`; no `bangFold`,
        as the examples use `lawfulFoldOf`; the counterexample reuses the
        unlawful delimited fold of `Folds.v`.
      - Added at your request: parts 1, 2 and 5 of
        `conj:fold-map-commutes`, for every fold, lawful or not (the
        paper proof of parts 1 and 2 had lawful folds only).
        `ShowsMapped` and its lemmas (`Folds.v`); `orFold_mapped`,
        `mapSides`, `eitherFold_mapped` (`OrFold.v`);
        `validateFold_mapped`, and `validateFold_mapped_onlyIf`, which
        shows that the checks have to agree (`ValidateFold.v`). Parts 3
        and 4 can use `ShowsMapped` once `pairFold` and `listFold` are
        modelled.
      - Metatheory: `lem:validate-fold-lawful` (new, proved in Rocq),
        split off `conj:folds-lawful`; `conj:fold-map-commutes` in part
        proved in Rocq, with a paper proof for every fold;
        `fact:fold-translation` (rows, shape differences, examples).
      - Experiment `combinator-fold-examples`: three examples of
        `validateFold` added; all six agree with the library.
      - Checks: `make rocq` 20.3 s (rebuilt from `Folds.v`), 294 closed;
        `make metatheory` clean (the same 16 overfull boxes);
        plan-reference check clean. No Haskell suite: no `.hs` change.
    - [x] 6. `pairFold`, and whether it holds its fillings.
      Ticked 2026-12-27, at your word; nightly green:
      `logs/nightly/2026-12-27-2045`. Approved plan (`/recheckplan` once):
      `~/.claude/plans/snug-shimmying-puppy-of-d28c4078-426b-4945-8f7f-332d1a991d2d.md`.
      - Answer: `pairFold` holds its fillings when its second fold does,
        whatever its first fold, lawful or not. With `decimalFold`
        second it doesn't: `(1,5)` at `1;5`, a reason at `1;5.`.
      - Rocq (`PairFold.v`, new): `readingAt`, `endsEarly`,
        `missingReason`, `endedEarly`, `pairFold`; `pairFold_reached`,
        `pairFold_lawfulByTextRead`, `pairFold_lawful`;
        `pairFold_readsSecond`, from which `pairFold_keepsFillings` and
        `pairFold_holdsFillings`, each with its converse (`_onlyIf`, for
        a first fold that makes a value before some separator);
        `mapParts` and `pairFold_mapped`, part 3 of
        `conj:fold-map-commutes`; three examples; and
        `pairFold_needsLawfulFirst` and `_needsLawfulSecond`.
      - Shared, in `Folds.v`: `breakOn_character_app`, `lawful_outputs`
        and `rejectsTrailingA`; `ValidateFold.v` uses the last two
        instead of its own copies. Part 7 can use `readingAt`,
        `endsEarly` and `breakOn_character_app`.
      - Off-plan: the example planned as `second_holds_separator` is
        `second_reads_separator`, since "holds" has a meaning here.
      - Tests: `prop_pairHoldsFillings` and `test_pairNeedNotHold`;
        `holdingRandomFoldOf`, which shares `promisingRandomFoldOf` with
        `keepingRandomFoldOf`; the pair-keeping code generalized
        (`genPairCaseWith`, `pairFillingsProperty`, `pairCaseTablesWith`,
        `genLawfulOrRandom`), and the type `AnyKeepingSource` removed.
      - `/mutation-check`: four mutants, each caught 3/3 (a late reason
        in the second part; the split at the last separator;
        `holdingRandomFoldOf` made only to keep; every drawn end
        counts, against keeping).
      - Metatheory: `lem:pair-fold-lawful` (new, proved in Rocq), split
        off `conj:folds-lawful`, where only `listFold` is left; `pairFold`
        added to `lem:library-folds-hold`; the converse in
        `lem:library-folds-keep`; part 3 of `conj:fold-map-commutes`;
        `fact:fold-translation`.
      - Experiment `combinator-fold-examples`: three examples of
        `pairFold` added; all nine agree with the library.
      - Checks: `make rocq`, 308 closed; `make metatheory`, no undefined
        reference (the same 16 overfull boxes); plan-reference check clean;
        `make t` 495.7 s, 370 examples, 0 failures (a comment was
        reflowed after it, and `make bt` rebuilt).
      - Finding: the experiment's `logs/run.txt` is gitignored, so it
        needs `git add -f`.
      - [x] Finding, done 2026-12-28 (your request; reviewed; nightly
        pending): `prop_fmapKeepsHolding` and `prop_fmapKeepsKeeping` drew
        lawful folds only, though the claim holds for every fold. Approved
        plan (`/recheckplan` once).
        - Both draw `Either KeepingSource RandomFold` (or `HoldingSource`)
          through `genLawfulOrRandom`, as the `pairFold` properties do, and
          share `fmapFillingsProperty`.
        - The fold laws are checked on the lawful half, about 500 cases a
          run instead of 1000. The first law holds for the random half too,
          so it is checked on every case; it is now
          `prop_splitsShowAlike`, split out of `prop_foldLaws`. Without it,
          the laws' own covers (45% and 40%) sat at about 47%.
        - Merged: eight generators into `genSourceCase` and
          `genMappedCase`; four table functions into
          `mappedCaseTablesWith`.
        - Covers, measured and minimum: lawful and random about 50/25 each;
          ended 35-43/17 (was 30 for keeping, 36 for holding); the map
          joining two fillings 26-29/13; a filling at the text 35-37/17
          (keeping, new) and 51-53/25 (holding, was 6); reading on after
          it 45-47/23 (holding, was 2). The covers of each lawful family
          were dropped here; the four properties of the keeping and
          holding folds keep them.
        - Mutations of `fmap`, 3 runs each. Rejecting when ended at the
          text with a reason, and staying ended once ended: missed by both
          properties before, caught 3/3 after. Rejecting whenever ended,
          and a reason for a filling after 2+ characters: caught 3/3 after
          (not run before). The plan's own mutant, rejecting when ended
          before its text's end with a filling, survives: no fold that
          keeps its fillings reaches that state.
        - The first mutant took 50 to 703 tests to catch, so one run of
          1000 could miss it; fixed in the next item.
        - Checks: stack 377/0 (829 s); metatheory (the same 16 overfull
          boxes); fourmolu, 80 columns and plan references clean. Skipped:
          wasm (nothing depends on the word width), rocq (no proof
          changed), haddock (no library module changed).
      - [x] Random folds that end where a fold can end. Done 2026-12-28
        (your request, from the item above; reviewed; nightly pending).
        Approved plan (`/recheckplan` once, which replaced a new generator
        with a change to one local definition).
        - Cause: a `RandomFold`'s end hands back any text, hardly ever a
          suffix of what was read, and `promisingRandomFoldOf` dropped such
          an end once a filling was shown. Of 10,000 draws, a keeping fold
          had ended after a filling in 2.1%, and before its text's end in
          0.0%.
        - Fix: the end is trimmed instead, to as many of the last characters
          as the drawn text has, modulo the number of lengths allowed: 37.2%
          and 10.3%. A fold that keeps its fillings is still left as it is.
        - Covers of the two `fmap` properties, measured and minimum: ended
          66-75/33 (was 17); a random fold that shows a filling, then has
          ended with more text to spare, 4.5-6.1/2.4 (new); reading on after
          a filling (holding) 10-11/5 (was 23, since folds now end more).
          The `pairFold` properties' minimums are unchanged; their "then
          stopped" rose from about 26 to 37.
        - Mutations, 3 runs each: a random fold that hands back a character
          of its own filling, missed before, caught 3/3 after; `fmap`
          rejecting when ended at its text with a reason, caught within 10
          to 70 tests (was 50 to 703).
        - Not changed: a plain `RandomFold` or `RandomChunksFold` hands back
          any text, hardly ever a suffix of what was read. As "any fold"
          that is what they are for.
        - Checks: stack 377/0 (716 s); metatheory (the same 16 overfull
          boxes); fourmolu, 80 columns and plan references clean. Skipped:
          wasm, rocq and haddock, as above.
    - [x] 7. `listFold`, and when it keeps its fillings.
      Ticked 2026-12-27, at your word; nightly green:
      `logs/nightly/2026-12-27-2045`. Approved plan:
      `~/.claude/plans/federated-pondering-garden-of-069b9649-894e-4a08-b124-11c99da86425.md`.
      - Rocq (`ListFold.v`, new): `readItems`, the walk through a chunk,
        with the library's equation for a chunk as `afterItems_more`,
        since the library's recursion under `foldMore` isn't guarded;
        `listFold_reached`, `listFold_lawfulByTextRead`,
        `listFold_lawful`; `listFold_mapped`, part 4 of
        `lem:fold-map-commutes`; three examples; and
        `listFold_needsLawful`. In `Folds.v`: `concatReversed_cons`.
      - Keeping: over a lawful item fold that keeps its fillings, the
        list keeps its own exactly when the item fold, on texts without
        the separator, shows a filling until it ends (`HoldsBefore`):
        `listFold_keepsFillings` and `_onlyIf`. So `listFold '.'
        decimalFold` keeps them, and `listFold ',' decimalFold` doesn't.
        Needed hypotheses: `listFold_keeping_needsLawful` and
        `_needsKeeping`, and the unit test `test_listDropsFilling`.
      - Metatheory: `lem:list-fold-lawful` (new, proved in Rocq);
        `lem:list-fold-keeps` sharper, with its converse;
        `conj:folds-lawful` and `conj:fold-map-commutes` are lemmas now,
        `lem:folds-lawful` and `lem:fold-map-commutes`;
        `fact:fold-translation`. Eight folds rest on a design fact: the
        library builds them with `foldFilling` from total functions.
      - Tests: `test_listKeepsDecimals`; labels in comments. No new
        property, so no `/mutation-check`.
      - Experiment `combinator-fold-examples`: three examples of
        `listFold` added; all twelve agree with the library.
      - Off-plan: the example planned as `later_item_ends_at_once` is
        `later_item_rejected`, since the item is rejected.
      - Checks: `make rocq`, 322 closed; `make metatheory`, no undefined
        reference (the same 16 overfull boxes); plan-reference check clean;
        `make t` 566.8 s beside the other builds, 371 examples, 0
        failures (two comments were reworded during it, and `make bt`
        rebuilt after).
      - [x] Gap: the converse of keeping had a unit test and no property.
        Done 2026-12-28 (your pick from the handoff's offers; reviewed;
        nightly pending). Approved plan (`/recheckplan` once, which cut a
        shrinker, its check and a separate claim function).
        - `prop_listNeedsHolding` checks the contrapositive of part 2 of
          `lem:list-fold-keeps`: where the item fold drops a filling
          before the separator, the list shows a filling, then rejects.
          The item fold is any fold that has not stopped before any text
          (`startingFoldOf`); "no separator in the text" is a hypothesis
          of the claim, so shrinking can't leave its domain.
        - Merged: `dropsFilling`, shared with `prop_holdsFillings`, over
          `fillingThenReason`; `listCaseTablesWith` for the three list
          tables.
        - Off-plan: `genDroppingListCase` searches in 3 cases of 4, not 2,
          and at half the text size, since the planned one gave a lawful
          fold that drops a filling while reading on in only 1.8%. Two
          covers added: long inputs, and separators outside a, b and z.
        - Covers, measured and minimum: dropped by rejecting 16.8/8; by a
          reason at the separator 18.6/9; that with a lawful fold 6.1/3;
          in more than 9 characters 29.6/14; separator outside abz 17.0/8;
          item fold ended before any text 39.0/19.
        - Mutations of `listFold`, each caught 3/3 within 41 tests: an
          unfit first item doesn't reject the list; that only over 9
          characters; that only for separators outside abz; a rejected
          first item ends the list at no items.
        - Checks: stack 378/0 (778 s); metatheory (the same 16 overfull
          boxes); fourmolu, 80 columns and plan references clean. Skipped: wasm
          (nothing depends on the word width), rocq (no proof changed),
          haddock (no library module changed).
    - All parts are done. Ticked 2026-12-28, after the green nightly run
      `logs/nightly/2026-12-27-2045`, whose tree holds part 7.
- [x] **P1.12 Does `validateFold` keep "a rejection is final"?** Added
  2026-12-18, from P1.10c's findings. When the inner fold has ended and
  the check rejects its value, `validateFold` becomes
  `rejectedWith checkedSoFar reason`, with
  `checkedSoFar = fillingSoFar holeFold >>= check`. If the inner fold's
  whole reading is a `Right` that passes the check while its ended value
  fails it, the fold is rejected with a `Right` reading, against the law
  (a rejected fold's reading is a `Left`). Unconfirmed: no such inner fold
  is known yet. Approach: search for a counterexample with a property over
  `validateFold` applied to several inner folds (ended ones whose whole
  reading differs from their value: `delimitedFold`, `listFold`, a
  `foldFilling` fold) and checks that reject only some values; then
  `/mutation-check` it. Outcome: either a property that covers the case
  (recorded under `conj:folds-lawful`), or a counterexample. A fix
  changes the library's behaviour (CHANGELOG, PVP), so it becomes a task
  of its own, proposed with the counterexample.
  Done 2026-12-18 (reviewed). Approved plan (rewritten once, with ghci
  traces, after the first was rejected for too little explanation):
  `~/.claude/plans/robust-zooming-sunset.md`, choice "record and cover".
  Library unchanged.
  - Answer: not always. Over the library's folds the law holds (bounded
    search: no library fold ends with a `Right` whole reading on any
    text of up to 4 characters). It breaks for a lawful user fold:
    `bangFold` (public `foldFilling`; ends at the first x with the text
    before it, whole reading that text with `!`) passes the laws over
    3000 tests, but `validateFold needsBang bangFold` reading `axba` is
    rejected with whole reading `Right "a!"`. Fix: P1.14.
  - Second finding, separate: not every `foldFilling` fold is lawful.
    `atMostThree` (rejects a state past 3 characters, every result a
    `Right`) reads `abcde` whole as `Right "abcde"` but `abcd`, `e` as
    `Right "abcd"`: an ended `foldFilling` fold fixes its whole reading
    at the state the rejecting chunk reached. Fix: P1.15.
  - Condition found: *clean at its end* (once ended with `v`, the whole
    reading is a `Left` or exactly `Right v`). Conjecture: `validateFold`
    of a lawful fold clean at its end is lawful.
  - Haskell (`FillingFoldsSpec`): property "validateFold over folds clean
    at their end" under "the fold laws": `EndingFold` (six inner folds:
    `spanFold`, `keywordFold`, two `delimitedFold`s, `listFold`,
    `orFold`) × `FillingCheck` (`EvenLength`, `WithoutB`, `AcceptsAll`),
    texts of up to 9 characters over `abxz,`; checks `prop_foldLaws` of
    the `validateFold` and `endsCleanly` of the inner fold. Measured over
    3 runs: ended 22–31% (minimum 11), the check rejects an ended filling
    11–13% (minimum 5), rejected by its fold 47–55% (minimum 24).
  - Experiment: `experiments/validatefold-rejection/` (README,
    `counterexamples.ghci`, `logs/run.txt`, results only, no local paths).
  - Metatheory: *clean at its end* in `def:folds`; `conj:folds-lawful`
    restated (`validateFold` needs an inner fold also clean at its end;
    the general `foldFilling` clause dropped, the named folds kept and
    claimed clean at their end; the number folds, `clockFold` and
    `charFold` have only the bounded search: gap); both counterexamples
    written out; the record names the property and the experiment. Rocq
    unchanged.
  - Mutations (3 runs each): `validateFold`'s ended branch drops the
    handed-back text, 3/3; `foldMore` drops the first character of each
    chunk, 3/3; the approved test mutation (a `bangFold`-like inner fold,
    the `endsCleanly` conjunct removed), 3/3 on "a rejection is final".
    Missed: `foldMore` ignores the chunk (0/3), since a fold that reads
    nothing meets every law; the `validateFold` oracle properties catch
    it 3/3.
  - Checks: stack 254/0 ×3 (about 1.1 s), cabal 254/0 (no warnings), wasm
    254/0 (4.9 s), rocq (147 closed), metatheory clean (only the two
    older overfull boxes), fourmolu, 80 columns, names, plan references
    clean.
- [x] **P1.13 `delimitedFold` takes only rejections that keep their
  reason.** Added 2026-12-18, from P1.10c's findings. The test helper
  takes any `Text -> Maybe Text`, but it is lawful only when a rejected
  text's extensions are rejected with the same reason
  (`lem:delimited-fold-lawful`). A rejection that echoes its text
  compiles and gives a fold that breaks the laws, so matcher tests built
  on it could pass or fail for the wrong reason. Fix the trap in the
  types: the helper takes a value that can only express rejections that
  keep their reason (for example, a set of forbidden characters with a
  fixed reason; the tests use none, and z), and its callers in
  `FillingFoldsSpec` and `HExpInternalSpec` move to it. Rocq: a lemma
  that such a rejection meets `KeepsReason`, so
  `delimitedFold_lawful` applies with no condition left to check; the
  metatheory's `def:folds` and `lem:delimited-fold-lawful` updated. The
  type and its options are proposed at the task gate.
  Done 2026-12-18 (reviewed). Approved plan:
  `~/.claude/plans/robust-zooming-sunset.md`.
  - Decisions (approved): `newtype ForbiddenCharacters = ForbiddenCharacters
    Text` in `Test.Helpers`, rejecting at the first forbidden character
    with that character as the reason (kept its reason by construction;
    one argument, nothing to swap; extensible to any set), over a closed
    sum (not extensible) or a newtype checked by a property (no
    compile-time guarantee). `forbidNothing` and `forbidZ` replace
    `const Nothing` and `zRejection`, which is removed.
  - Deviations: `deriving (Show)`, not `deriving stock`, as the project
    never uses deriving strategies; the existing local bindings of
    `delimitedFold` documented, since it was touched; an extra Rocq lemma
    `find_app_found`; a fourth shape difference in
    `fact:fold-translation` (the Rocq fold takes any rejection, the
    Haskell one only forbidden characters). The two Rocq examples with
    `(fun _ => None)` are unchanged: that is $\zeta_\emptyset$.
  - Haskell: `delimitedFolds` (`HExpInternalSpec`) takes
    `ForbiddenCharacters`; ten `forbidNothing`, three `forbidZ` and the
    per-hole choice. `genDelimitedFoldCase` (`FillingFoldsSpec`) draws
    `""`, `"z"` or `"bz"`; new cover "rejected with b", measured
    13.2–14.1% over 3 runs, minimum 7.
  - Rocq (`Folds.v`): `memberOf`, `forbiddenRejection`,
    `forbiddenRejection_keepsReason`, `forbiddenDelimitedFold_lawful`;
    `z_held_back_then_rejected` uses `forbiddenRejection ["z"]` (the
    example module's `zRejection` removed); new example
    `first_forbidden_is_the_reason`; both checked in ghci with the same
    values. The delimited fold's doc says "the tests' [delimitedFold]".
    `Assumptions.v`: 147, all closed.
  - Metatheory: $\zeta_Z$ in `def:folds`; `lem:delimited-fold-lawful`
    part 2 with its paper proof and record; $\zeta_{\{z\}}$ in
    `conj:match-views`, `conj:rejects-on-step`, `conj:early-failure`;
    `fact:fold-translation` table row, shape difference and four
    examples.
  - Mutations (3 runs each, the changed property, all caught 3/3):
    `endedFold` forgets the text past its end; `rejectedWith`'s
    `foldMore` not rejected; `firstForbidden` reports the last forbidden
    character (in `test/Test/Helpers.hs`, approved by the plan), caught on
    chunking with `"bz"`.
  - Checks: stack 253/0 ×3 (about 1 s), cabal 253/0 (no warnings), wasm
    253/0 (4.2 s), rocq (147 closed), metatheory clean (only the two
    older overfull boxes), fourmolu, 80 columns, names, plan references
    clean.
- [x] **P1.14 `validateFold` keeps "a rejection is final" for every
  lawful fold.** Added 2026-12-18, from P1.12's findings. Counterexample:
  `bangFold` (`experiments/validatefold-rejection/`): lawful, but
  `validateFold needsBang bangFold` reading `axba` is rejected with whole
  reading `Right "a!"`. Options to propose at the task gate: when the
  check rejects an ended value, the whole reading becomes
  `Left reason`; or *clean at its end* becomes a fold law that the
  builders enforce. Changes library behaviour (CHANGELOG, PVP). Then
  `conj:folds-lawful`'s `validateFold` clause drops "clean at its end",
  and the property widens to inner folds that aren't.
  Done 2026-12-18 (reviewed). Approved plan:
  `~/.claude/plans/robust-zooming-sunset.md`.
  - Decision (your call, over my recommendation): a check-rejected ended
    filling gives `rejectedFold reason`, so its whole reading is always
    the check's reason. Not chosen: keep the inner reason when there is
    one (`checkedSoFar *> Left reason`, library outputs unchanged), or
    make *clean at its end* a fold law (stricter laws, reaches into
    `foldFilling`). Both fixes passed the laws on `bangFold` (3000 tests)
    in a scratchpad probe first.
  - Behaviour: `runFold (validateFold percent naturalFold) "250x"` now
    gives `Left "above 100"` (was `Left "unexpected 'x', …"`); same for
    every check-rejected ended filling. Matcher failures unchanged (they
    report `fillingRejected`). Haddock says so, with that example. No
    CHANGELOG entry: `validateFold` is unreleased ("Added").
  - Haskell (`FillingFoldsSpec`): property renamed "validateFold over
    folds that can end"; new `EndingFold` constructor `MarkedBeforeX`
    (the experiment's `bangFold`, via public `foldFilling`), drawn as
    often as the other six together (uniform gave only 1.2% of the exact
    case); `endsCleanly`, its conjunct and `innerAfterMore` removed; new
    cover "the check accepts the whole reading of a rejected end".
    Measured over 3 runs: ended 44–46% (minimum 22), the check rejects an
    ended filling 11–13% (5), the exact case 3.4–4.3% (2), rejected by
    its fold 25–26% (12; down from ~45%, since `MarkedBeforeX` never
    rejects).
  - Metatheory: "clean at its end" removed from `def:folds`;
    `conj:folds-lawful` covers `validateFold` of every lawful fold, the
    named-folds-clean claim and its bounded-search gap dropped; the
    `bangFold` example now explains why the rejected whole reading is
    the check's reason; the `atMostThree` remark kept as a paragraph.
  - Experiment: README gains a "Later" note (finding 2 no longer holds;
    rerun gives `Left "no bang"` and the law run passes); script and log
    kept as the original run. Script rerun: loads, no errors.
  - Mutations (3 runs each, the widened property): revert the fix, 3/3 on
    "a rejection is final" (also the blind-spot probe: wrong only on a
    `Right` whole reading); the ended branch drops the handed-back text,
    3/3.
  - Checks: stack 254/0 ×3 (1.06–1.22 s), cabal 254/0 (no warnings), wasm
    254/0 (4.3 s), rocq (147 closed), metatheory clean (only the two
    older overfull boxes), fourmolu, 80 columns, names, plan references
    clean.
- [x] **P1.15 When is a `foldFilling` fold lawful?** Added 2026-12-18,
  from P1.12's findings. Counterexample: `atMostThree`
  (`experiments/validatefold-rejection/`) breaks "chunking doesn't
  matter", since an ended `foldFilling` fold fixes its whole reading at
  the state the rejecting chunk reached. Find the condition on `result`
  for rejected states (or change `foldFilling` so it needs none), state
  it in `foldFilling`'s Haddock and the metatheory, and test it. A
  behaviour change goes through CHANGELOG and PVP. Related: P1.11.
  Done 2026-12-18 (reviewed). Approved plan (third version):
  `~/.claude/plans/robust-zooming-sunset.md`.
  - Your corrections: the first plan was rejected for pushing the bug
    onto users (outputs fixed at the first rejection, but two unchecked
    conditions left on every machine: "the step reads in turn" and "a
    rejected state stays rejected"); the second was sent back to answer
    how the change affects incremental matching and partial parses.
  - Decision (approved): public `foldFilling` takes a step per character
    (`state -> Char -> state`), reads the characters itself and never
    steps a rejected state, so no condition is left on the machine (the
    trap is fixed in the type, not by a warning). The old chunk builder
    becomes internal `foldChunks` (in `HExpInternal`, not exported by
    `HExp` or `Text`), with its two conditions in its Haddock; only
    `wholeFold`, `spanFold`, `realFloatFold` and the tests' `rejectZFold`
    use it, since they keep whole chunks in O(1) per chunk. Both
    builders give a rejected fold (and a rejected start) the whole
    reading `rejectedFold reason`, the rule chosen for `validateFold`;
    `stopped` removed.
  - Incremental matching: the matcher never shows the whole reading of
    an ended or rejected fold (only `orFold` reaches it indirectly), so
    library matching is unchanged. For a user's machine the hole's end
    no longer depends on how input arrives: schema `empty 1 +> "bc"` with
    a machine rejecting exactly 2 characters gave `IncFail` for `abc`
    pasted and `IncDone "$1(a)bc"` typed; now both give `IncDone`. Cost:
    one O(1) `rejection` check per character more.
  - Library outputs unchanged: `observeFold` of 17 library folds over
    every text of up to 4 characters, read whole and a character at a
    time, dumped before and after (3,547 lines), identical by `cmp`.
    `digitsFold`, `decimalFold`, `clockFold`, `keywordFold` and
    `charFold` pass `readCharacter`; their `rejected` clauses stay for
    totality.
  - Haskell (`FillingFoldsSpec`): new property "foldFilling over any
    machine" under "the fold laws": `CharMachine` (`RejectionKind`:
    rejection that stays, goes away at the limit, or comes and goes;
    limit -1..5; fixed or echoed reason; filling lengths), checks
    `prop_foldLaws` and the model `machineExpected`. Measured over 3
    runs of 2,000: ended 47–49% (minimum 23), rejected 27–29% (13), the
    rejection went away later 30–33% (15), a rejected state makes a
    filling 37–38% (18), the reason echoes the text 37–38% (18).
    `MarkedBeforeX`, `quotedFold` and `loudFold` step per character;
    the `validateFold` property's exact case still covered (4.0–4.9%).
    Suite 255 examples.
  - Metatheory: the fold of a machine $(\sigma,\rho,\zeta,s_0)$ in
    `def:folds`; new `conj:fold-filling-lawful` (record: property,
    domain, covers; Rocq not modelled; rests on nothing) and its summary
    row; `conj:folds-lawful` names the folds of machines and the chunk
    builder's folds, and the `atMostThree` paragraph explains why a
    whole-chunk step couldn't be lawful. Rocq unchanged.
  - Docs: README paragraph and example, `HExp` export comment,
    `foldFilling` Haddock (lawful for any machine, its example). CHANGELOG:
    "Added" says a step per character; "Changed" gains a **Breaking**
    line for the step and, for P1.14 (which had said none was needed),
    the `validateFold` line (`"250x"` gives `Left "above 100"`).
  - Experiment: `experiments/foldfilling-lawful/` (README, `probe.ghci`,
    `logs/run.txt`, results only, no local paths), run on `8d3ef66`:
    the old builder fails the laws, the per-character one passes, and
    pasted and typed input matched differently before. The
    `validatefold-rejection` README's "Later" note says its script no
    longer loads (checked: the step type).
  - Mutations (3 runs each, the new property, all caught 3/3): a
    rejected state is stepped; a rejected fold shows
    `rejectedWith (result next)`; a rejected start shows its result (the
    blind-spot probe: only limit -1, or 0 with `RejectsAtLimit`).
  - Checks: stack 255/0 ×3 (1.10–1.28 s; 1.14–1.18 s before), cabal
    255/0 (no warnings), wasm 255/0 (4.4 s), rocq (147 closed),
    metatheory clean (only the two older overfull boxes), fourmolu, 80
    columns, names, plan references clean.
- [x] **P1.16 Make `Data.HoleyExp.HExpInternal` non-exposed.** Added
  2026-12-18, at your request, reversing that day's decision to keep it
  exposed. Users could import it and reach every trap the earlier tasks
  kept out of the API (`endedFold`, `rejectedWith`, `foldChunks`, the raw
  `HExp` constructor). Done 2026-12-18 (reviewed). Approved plan
  (revised once, after a failed probe):
  `~/.claude/plans/robust-zooming-sunset.md`.
  - First approach, built and dropped: a private sublibrary
    `holeyexp:internal` with `reexported-modules`. It built, passed every
    suite and hid the module, but cabal 3.18.2's `--haddock-for-hackage`
    didn't read the sublibrary's interface: every export of `HExp` lost
    its documentation on the Hackage tarball, and the reexported modules
    got no pages (local `make d` was fine). References: cabal #11475,
    PR #11476 (fixed for `--haddock-all` in 3.18.1.0), haddock #563,
    hackage-server #1523.
  - Decision (approved): one library. `HExpInternal` and `NatKey` in
    `other-modules`; the test suite drops its `holeyexp` and
    `holeyexp:quickcheck` dependencies and compiles `src/public`,
    `src/internal` and `quickcheck` from source, listing their modules
    in its `other-modules`. Your corrections: sources split into
    `src/public` and `src/internal` (not two folders at the root); and
    "nothing is duplicated" made explicit (the moves are `git mv`).
  - Your call on the 6 `-Wname-shadowing` warnings the library's sources
    gave under the test suite's flags: rename the locals (`chunk` →
    `newText` twice, `decimal` → `decimalValue`, `c` → `character`, `err`
    → `errorMessage`, `genFilling` → `genPlugFilling`), not turn the
    warning off for tests. Comments added to the touched locals (`more`,
    `decimalValue`, `showErrorComponent'`) and the instance.
  - `common library-warnings` replaces the copied warning lists of the
    library and `quickcheck`. `hie.yaml` maps both folders to
    `lib:holeyexp`.
  - Probes: a scratchpad user package fails on `import
    Data.HoleyExp.HExpInternal` ("Could not load module"; registered under
    `hidden-modules`) and compiles the public imports; the Hackage docs
    are 100% for all six modules with the prose back.
  - `stack ghci` on the test suite now has the library's modules in
    scope, so `empty` is ambiguous; `:module Data.HoleyExp.Text
    Test.Helpers` fixes it (noted in `CLAUDE.md`).
    `experiments/foldfilling-lawful/probe.ghci` fails on `2f709b3` too
    (P1.15's step type), not because of this task.
  - Docs: CHANGELOG "Removed" (**Breaking**); `CLAUDE.md` Layout and
    experiments note; the metatheory's scope paragraph. The six "Gap:
    expressions that only `HExpInternal` can build" records kept as they
    are (still accurate, one name for one thing), not reworded as
    planned.
  - Cost: clean stack build 18.8 s → 21.6 s; clean cabal build 19.0 s →
    17.0 s wall, 17.8 s → 22.1 s CPU.
  - Findings: the `ld: warning: -U option is redundant` line on clean
    builds predates this task (seen on `2f709b3`); `fromHoleIndexList` is
    unused, and removing it no longer changes any API; the stale-pages
    bug in `make hackage` (fixed under Tooling).
  - Checks: stack 255/0 ×3 (1.08–1.15 s), cabal 255/0 (no warnings), wasm
    255/0 (3.7 s), rocq (147 closed), metatheory clean (only the two
    older overfull boxes), fourmolu, 80 columns, plan references clean.
- [x] **P1.17 Properties and lemmas as general as their claims.** Added
  2026-12-18, at your request, with the global rule
  `~/.claude/rules/general-claims.md` and the reworded time limit (a
  watchdog for hangs, not a budget). From an audit by reading: every
  property's generator, and every Rocq `Theorem`/`Corollary` statement.
  Each part is its own task (explain, types in plan mode, code), with a
  blind-spot mutation only the widened domain reaches. Order: f's T1 and
  T2 first (they change every property's base), then a to e.
  - [x] **P1.17a Fold properties** (`FillingFoldsSpec`; closed
    2026-12-24, every subtask done):
    - F1 `genDelimitedFoldCase`: forbidden ∈ {"", z, bz}, delimiter ∈
      {"", a, ab, aab}, text over abz → any delimiter and forbidden set
      (Rocq's `forbiddenDelimitedFold_lawful` holds for all).
    - F2 `genValidateCase`: 7 hand-written ending folds, 3 checks → any
      lawful ending fold (from F1, F3) and checks as random functions.
    - F3 `genMachineCase`: state = text read, 3 rejection kinds, limit
      −1..5, filling lengths ⊆ 0..6 → random step, result and rejection
      functions under the metatheory's lawfulness condition.
    - F4 `foldChecks` of `charFold`, `spanFold`, `nonEmptyFold`,
      `keywordFold`, `pairFold`, `listFold`: text over ab/abx, a fixed
      predicate, fixed separators → random text beside the biased
      branch, random predicate, random separators.
    - F5 `genNumberText`: add a branch of arbitrary text.
    - F6 fixed size caps: `genShortText` (0–3, shared), inputs of 3
      short texts (≤ 9), `genKeywordInput` (0–6), `genListText` (1–4),
      `genClockText` (0–3 later fields) → sized, short cases kept as a
      weighted branch.
    - Split 2026-12-23 (your call, through the plan), one task each, in
      this order: a1 F1; a2 F3; a3 F2 (draws its folds from a1 and a2);
      a4 F4; a5 F5; a6 F6 (last: touches every spec that uses
      `genShortText`).
    - a3 split 2026-12-23 (your call, through the plan) into a3a and
      a3b: a1 and a2 together don't reach every lawful fold (a machine
      fold ends at its longest complete reading before its first
      rejected state; a delimited fold's whole reading is all the text
      read), so a fold that ends at a delimiter and also rejects at
      random points is in neither.
    - a4 split 2026-12-23 (your call, through the plan) into a4a, a4b and
      a4c: the base folds are generator work, while the combinators over
      random lawful inner folds are likely to find bugs like
      `validateFold`'s frozen whole reading, each needing your decision.
    - [x] **P1.17a1** F1 `genDelimitedFoldCase`. Done 2026-12-23
      (reviewed).
      - `genDelimitedFoldCase`: forbidden set and delimiter of any
        characters, each sometimes empty, drawn with `genBiasedTo` from
        one pool (`"abz"` half the time, otherwise `listOf1
        genTextCharacter`); new `genDelimitedText`: sized text of single
        characters, copies of the delimiter and starts of it.
      - `genBiasedTo` moved from `HExpSpec` to `Test.QuickCheckHelpers`.
      - Covers (measured over 3 runs → minimum): ended 34–37 → 17,
        rejected 43–45 → 21, rejected with a delimiter character 21–23
        → 10, nothing forbidden 29 → 14, no delimiter 22–26 → 11,
        delimiter > 3 characters 63–65 → 30, text > 9 characters 73–75
        → 35, a character outside abz 91–92 → 45, delimiter's first
        character recurs 25–28 → 12, ends in a delimiter start 6.4–8.1
        → 3, ends in ≥ 3 held-back characters 4.0–5.3 → 2, ends in
        > 20 held-back characters 1.25–1.59 → 0.7. The last two covers
        were added beyond the plan's list: ≥ 3 guards the region the
        blind-spot mutation needs; > 20 (your call, after review) keeps
        the generator from drifting to short held-back starts. You
        approved 1% for it on a GHCi estimate of 2%; measured 1.4%, so
        0.7 (half, the project rule).
      - Held-back lengths reached: `experiments/held-back-lengths/`
        (5000 cases at sizes 0–99: 1.4% hold back more than 20
        characters, the longest 73); the mutant capped at 20 is caught
        3/3 (after 35–65 tests).
      - `/verify`: stack 272/0 (44.7 s), cabal 272/0 (65.4 s, no
        warnings), wasm 272/0 PASS (307.8 s, run beside stack, cabal
        and GHCi; 243.4 s on the first pass, 160.0 s before the task:
        cause not checked); `make metatheory` exit 0, the same 8
        overfull boxes; `make rocq` skipped (no `rocq/` change).
      - Blind-spot mutation: `delimitedFold`'s held-back suffix capped
        at 2 characters (`longest = minimum [2, …]`): old generator 0/3,
        new 3/3 (falsified after 11–24 tests, by the chunking law).
      - `lem:delimited-fold-lawful`'s record updated.
    - [x] **P1.17a2** F3 `genMachineCase`. Done 2026-12-23
      (reviewed).
      - Correction to F3's note: `conj:fold-filling-lawful` has no
        lawfulness condition; it is over every machine.
      - Decision (your call, through the plan): random machines over
        `Int` states with a random step (`Fun (Int, Char) Int`), result
        (`Fun Int MachineReading`, the state as its filling), rejection
        (`Fun Int MachineStop`) and first state, not machines whose
        state is the text read. One state type stands for all by
        parametricity in the state and filling types (Wadler,
        "Theorems for free!", doi:10.1145/99370.99404, in the
        metatheory as `wadler-free`); `foldFilling`'s `seq` on states
        is recorded as an assumption (Johann and Voigtländer, POPL
        2004, resolved but unread: not cited).
      - `RejectionKind` and `CharMachine` deleted; `RandomMachine`,
        `machineStepOn`, `machineReadUnlessRejected` (the model's step,
        written apart from `foldFilling`'s), `machinePrefixStates`;
        texts any characters, half from a and b (`genBiasedTo "ab"`),
        sized.
      - `MachineReading` and `MachineStop` moved from `HExpSpec` to
        `Test.Helpers` (both specs use them).
      - Covers (measured over 3 runs → minimum): ended 56.5–60.1 → 28,
        rejected 11.8–14.5 → 6, the first rejected state makes a
        filling 51.4–57.5 → 25, stepping past the rejection would leave
        it 60.0–62.8 → 30, a state recurs 25.3–29.2 → 12, the first
        state rejected 9.4–11.7 → 4.5, more than 20 characters read
        with no rejection 1.7–3.1 → 0.8, a character other than a and
        b 90.7–91.6 → 45. "The reason echoes the text" dropped: a
        reason is a random text per state.
      - Blind-spot mutation: `foldChunks` scanning only the first 9
        characters of a rejecting chunk (`latestWithin state (DT.take
        9 newText)`): old generator 0/3, new 3/3 (falsified after
        12–22 tests).
      - `/verify`: stack 272/0 (49.8 s), cabal 272/0 (59.2 s, no
        warnings), wasm 272/0 PASS (165.9 s, run beside stack and
        cabal only); `make metatheory` exit 0, the same 8 overfull
        boxes; `make rocq` skipped (no `rocq/` change).
    - [x] **P1.17a2b The forcing of states.** Done 2026-12-23
      (reviewed). Added 2026-12-23, from the
      assumption P1.17a2 left: one state type stood for every machine by
      Wadler's free theorem, but `foldFilling` forces states (`seq`,
      `foldl'`), which that theorem lacks.
      - Findings: Johann and Voigtländer (Fundamenta Informaticae
        69(1–2):63–102, 2006; authors' version read, pp. 1–24) recover
        parametricity with `seq` only for left-closed, total,
        admissible relations, mostly as inequations, and assume a
        parametric model of Haskell. The free-theorem argument also
        missed locality: no machine over the finite `Int` relates to a
        machine with infinitely many distinguishable states, so
        "agrees along the texts read" needs a fact about the code.
        Without "every visited state converges" the claim fails (a step
        that is always Ω).
      - Decision (your call, through the plan): a direct lemma on
        `foldFilling`'s code, `lem:fold-filling-visited` (a machine's
        fold depends only on the states it visits), proved on paper from
        the Haskell Report's `seq` and `foldl'`; corollary
        `cor:fold-filling-one-state-type`; neither in Rocq (Haskell's
        divergence and `seq` aren't expressible there; the model half
        waits for machine folds in Rocq). A metatheory subsection gives
        the reasons, the literature and why not Rocq (your call, at
        approval).
      - Decision (your call, at approval): notation. ⊥ keeps "none";
        "defined/undefined" keep their partial-function and hole-kind
        meanings; Haskell's divergent value is Ω (`\divergent`),
        "divergent"/"converges", in the metatheory and the code's docs;
        quotations of the Report and Johann–Voigtländer translate their
        ⊥ to Ω.
      - Tests: `RandomMachine` generalized over its state type; new
        property "foldFilling reads only the states it visits" over
        `[Int]` states and a numbered `Int` copy that follows a random
        machine off the visited states; `genMachineInput` shared by
        `genMachineCase` and `genNumberedCopyCase`.
      - Beyond the plan (reported at review): new axiom
        `ax:haskell-seq` (GHC's `seq` is the Report's), which the lemma
        rests on; `ax:text-sequences` extended with `foldl'`, `uncons`,
        `singleton`; divergence defined in "How to read this document"
        (the axioms use it before the subsection); the summary's second
        table split at Folds/Matching (3 new rows overflowed the page).
      - Experiment `experiments/divergent-step/`: the counterexample to
        dropping convergence, run in GHCi (`Left divergent step` vs
        `Left "none"`).
      - Covers (measured over 3 runs → minimum): off the visited states
        the copy follows the random machine 97.5–97.9 → 48, read in
        pieces 94.7–95.4 → 47, ended 59.2–62.2 → 29, rejected
        10.3–15.2 → 5, a state recurs before the first rejection
        4.7–5.4 → 2.3.
      - Mutations of `foldFilling`: `readUnlessRejected` also stopping
        when the state one step ahead on 'q' is rejected: new 3/3
        (after 2–8 tests), old 3/3 (9–17); `completeAt` asking the
        result of the state one step ahead: new 3/3 (5–19), old 3/3
        (6–18).
      - `/verify`: stack 273/0 (66.9 s), cabal 273/0 (54.5 s, no
        warnings on GHC 9.10 or 9.14), wasm 273/0 PASS (163.3 s);
        `make metatheory` exit 0, the same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change). One comment added after the three
        runs; the new property rerun alone, 1/0.
      - Open: `text` 2.1.3's rendered source didn't show whether
        `foldl'`'s loop forces each value (the proof needs it only on
        converging values).
      - Open: in "foldFilling reads only the states it visits", a state
        recurs before the first rejection in only about 5% of cases
        (minimum 2.3). That is enough for the lemma. If a mutation of
        `foldFilling` that only recurring states reach gets past it, a
        generator branch whose step returns to visited states would
        raise the rate (a suggestion, not decided).
    - [x] **P1.17a3a Random lawful folds.** A lawful fold over `Text`
      fillings as random functions of the text read (`RandomLawfulFold`,
      `LawfulStop`, `lawfulFoldOf`, `textReadOutputs` in
      `Test.Helpers`): a whole reading, and a stop that reads on,
      rejects with a reason, or ends at the n-th prefix whose reading is
      a filling. New `def:text-read-folds` and `lem:text-read-folds`
      (every such fold is lawful; every lawful fold shows what the one
      read off it shows), proved on paper. Properties: the fold laws
      over random lawful folds; the read-off over random lawful,
      delimited and machine folds. Rocq: P1.25.
      - Done 2026-12-23 (ticked and committed at your request, without a
        diff review in the session).
      - Code: `Test.Helpers` gains `RandomLawfulFold`, `LawfulStop`,
        `lawfulFoldOf`, `textReadOutputs` (internal `FirstStop`,
        `firstStopOf`), and `readingByText`, now shared with
        `randomSoFarOf`. `FillingFoldsSpec` gains `LawfulSource`,
        `foldOfSource`, `stopOfFold`, `genAnyFoldInput` (now also under
        `genPrefixFoldCase`), `genLawfulFoldCase`, `genLawfulSourceCase`,
        and the properties "a random lawful fold" (under "the fold laws")
        and "a lawful fold shows what the fold read off it shows".
      - Checked: `quickcheck-instances` 0.3.33 has no `Function Text`,
        so the functions stay over `String`.
      - Weights 8:1:1 kept (every cover reachable). Covers (measured over
        3 runs → minimum): laws: ended 37.5–38.2 → 18, rejected
        46.1–46.4 → 23, neither 15.7–16.2 → 7.5, a whole reading other
        than its value 36.9–37.6 → 18, ended before a longer filling
        15.1–15.8 → 7.5, a changed reason 4.46–4.57 → 2.2, more than 20
        characters before the stop 0.375–0.457 → 0.18; read-off: random
        30.4–34.0 → 15, delimited 30.9–35.1 → 15, machine 33.0–35.1 →
        16, ended 42.0–46.6 → 21, rejected 31.9–37.7 → 15, neither
        20.3–22.9 → 10. The 0.18 cover makes the laws property run
        3200–12800 tests (6.9–27.2 s for both properties). Option, not
        taken: a branch that stops rarely would raise that rate and
        shorten the run.
      - Mutations of `textReadOutputs`/`firstStopOf`, 3/3 each: a
        rejected fold keeps a `Right` reading (laws, after 7–13 tests);
        the end always at the longest filling (read-off, after 3–9; the
        laws' cover also fails); the reason fixed at the first (laws'
        cover only, 0% < 2.2%); stops only in the first 20 prefixes
        (read-off, after 25–33; the laws' cover also fails).
      - Finding: the read-off's independent sources (delimited folds,
        machines) never change their reason once rejected, so a lawful
        fold that does is reached only through the random folds by the
        text read; the third mutant is caught by a cover alone. Recorded
        as a gap in `lem:text-read-folds`'s record.
      - Metatheory: `def:text-read-folds`, `lem:text-read-folds` with
        its proof on paper, a paragraph on why the families fall short,
        a summary row. `DT.inits` is not in `ax:text-sequences`, so the
        record ties the helper to the definition through the properties
        only.
      - `/verify`: stack 275/0 (75.4 s), cabal 275/0 (94.2 s, beside
        wasm; no warnings), wasm 275/0 PASS
        (376.4 s, beside stack and cabal; 163.3 s before the task); `make metatheory` exit 0, no
        undefined reference, the same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change); fourmolu, 80 columns, names,
        imports and plan references clean.
    - [x] **P1.17a3b** F2 `genValidateCase` over random lawful folds,
      delimited folds and machines as biased branches, and checks as
      random functions. Planned on its own after a3a.
      - Decision (your call, 2026-12-23): delete `EndingFold`,
        `endingFoldOf`, `FillingCheck` and `checkOf`; the β fold
        (`MarkedBeforeX`) is a machine fold, so random machines reach
        its case. Add a line to `experiments/validatefold-rejection`'s
        README "Later" section (its script already doesn't load).
      - Done 2026-12-23 (reviewed; ticked and committed at your request).
      - Bug found by reading, confirmed by the new property (falsified
        after 24 tests on the old code): `validateFold` froze its whole
        reading when the inner fold ended (`endedFold checked
        checkedSoFar`), breaking law 1 over lawful folds whose whole
        reading changes after their end. Fixed in this task (your call):
        local `checkedEnd` keeps reading through the inner fold, check
        run once on the value. CHANGELOG Unreleased → Changed.
      - Decisions: checked type `Text` (machines shown with `DT.show`,
        through `foldOfSource`; parametricity argument in
        `conj:folds-lawful`'s record); `readingByText` renamed
        `eitherByText` and exported; `genLawfulSourceCase` returns the
        full fold input, shared by both properties; new `SourceFamily`
        (sum type, instead of a swappable Bool triple) for the family
        covers. Property renamed "validateFold over any lawful fold".
      - Covers (3 runs → minimum): random 30.8 → 15, delimited 32.5 →
        16, machine 33.5 → 16, ended 43.0 → 21, check rejects end 21.9 →
        11, β case 5.3 → 2.6, reading changes after end 10.9 → 5.4,
        check rejects a reading-on whole reading 8.5 → 4.2, rejected by
        its fold 33.4 → 16, text > 9 characters 68.8 → 34, a character
        outside abxz, 92.0 → 45. About 1.3 s per run.
      - Mutations of `validateFold`, 3/3 each: frozen whole reading (the
        old code; blind spot of the old domain) caught after 21–130
        tests; rejected end keeps the inner reading through the check,
        caught; handed-back text dropped, caught; inner rejection
        dropped before an end: lawful, so missed by the laws property,
        caught by "stops as soon as no text can complete it".
      - Findings, not raised as tasks: `listFold` freezes its whole
        reading at its end the same way (unchecked; a4's widened item
        folds should reach it); `validateFold`'s oracle property covers
        one inner fold and one check only (noted in the metatheory).
      - `/verify`: stack 275/0 (88.2 s), cabal 275/0 (74.1 s, no
        warnings), wasm 275/0 PASS (384.3 s; started before an 80-column
        rewrap, re-checked on stack); `make metatheory` exit 0, no
        undefined reference, the same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change); fourmolu, 80 columns, names and
        plan references clean.
    - [x] **P1.17a4a** F4, the base folds: `charFold`, `spanFold`
      (random test `Fun Char Bool` and description), `nonEmptyFold` and
      `keywordFold` (words of any characters beside `ab`), texts of any
      characters beside the biased branch. Shared `genAnyText` in
      `Test.QuickCheckHelpers` (replaces 8 copies);
      `foldChecksStopping` generalized to `foldFamilyChecks` with
      covers; new `conj:text-folds-read` in the metatheory. Size caps
      stay for a6.
      - Done 2026-12-23 (ticked and committed at your request, without a
        diff review in the session).
      - Code: `genAnyText` (`Test.QuickCheckHelpers`), used in
        `Test.Helpers` (3), `HExpSpec` (4, two local copies deleted)
        and `FillingFoldsSpec`. `FillingFoldsSpec`: `foldFamilyChecks`
        (`foldChecksStopping` is its instantiation at `()`),
        `genShortOrAnyText`, `SpanCase`, `spanAccepts`, `spanFoldOf`,
        `genSpanCase`, `genSpanText`, `expectedSpan` over a test,
        `keywordChecks`, `nonEmptyChecks`; `isAOrB` deleted;
        `genMaybeEmpty` and `genKeywordText` gain an any-text branch.
      - Generator fix: words of any characters dropped "a repeated word"
        to 14.2% (< 15%, failed once in 3). Fixed in the generator, not
        the minimum: `genKeywordInput` appends a random sublist of its
        words and shuffles (now 72%). Lists hold up to 12 words.
      - Covers (3 runs, lowest across the properties sharing them →
        minimum): charFold > 3 characters 39.4 → 19, other than a, b
        45.3 → 22; spanFold accepted > 3 characters 9.8 → 4.9, other
        than a, b, x 94.1 → 47, test rejects a or b or accepts x 86.7 →
        43; nonEmptyFold > 3 characters 28.7 → 14, other than a, b
        32.2 → 16; keywordFold word with other than a, b 68.8 → 34,
        text with other than a, b, x 39.7 → 19. The four blocks run in
        about 1.9 s.
      - Mutations, 3/3 each: `spanFold` ignores characters above U+00FF
        (oracle and stop, after 2–7 tests); `keywordFold` looks up
        characters above z as z (oracle and stop, after 11–23);
        `nonEmptyFold` rejects characters outside the BMP (oracle and
        "never rejects or ends", after 7–9); `charFold` accepts a second
        character (oracle, stop and the messages unit test, after 1–3).
        The first three are outside the old domains (no character above
        z in them), by reading the old generators; not run on the old
        tests.
      - Finding: no property checks the folds' messages (reasons); only
        unit tests do, so a mutant of `expectedAfter` that lists fewer
        characters would pass every property. Not raised as a task.
      - `/verify`: stack 275/0 (118.2 s, beside wasm), cabal 275/0
        (105.9 s, beside wasm; no warnings), wasm 275/0 PASS (321.1 s);
        all three before a rewrap of three lines over 80 columns
        (formatting and argument names only; re-checked: build without
        warnings, the four blocks 15/0 on stack); `make metatheory` exit
        0, no undefined reference, the same 8 overfull boxes; `make
        rocq` skipped (no `rocq/` change); fourmolu, 80 columns, names
        (string hits only) and plan references clean.
    - [x] **P1.17a4b** F4, `pairFold` and `listFold`: random separators
      and random lawful inner folds. Findings by reading, to decide per
      failure: `listFold` freezes its whole reading at its end (the two
      `endedFold … soFar …` calls); both put `rejectedFold reason` on an
      inner reason, which may freeze a reason a lawful fold changes.
      Planned on its own.
      - Done 2026-12-24 (ticked and committed at your request, after
        the formalization question; no line-by-line diff review in the
        session).
      - Decision: fix the combinators, keep the laws (as for
        `validateFold`). After a stop each combinator reads on through
        the inner fold: O(1) more space, one inner step per later chunk;
        the matcher stops feeding an ended fold, so matching pays
        nothing.
      - Bugs, each falsified on the old code before the fix (logs in the
        session scratchpad only): `pairFold` missed an early end when
        the separator came in the same chunk (after 10 tests, run 3);
        `pairFold` froze the first part's reason at an early end (after
        20); `listFold` froze its whole reading and reason when an item
        ended past its text or was rejected (after 43–78). The
        `rejectedFold reason` calls left sit at a separator, which the
        text places, so they keep law 1 (the properties pass).
      - Code: `pairFold` gains `endedEarly` and the early-end check in
        the separator branch; `listFold` gains `endedAtItems` and
        `withItems <$> currentFold`; `rejectedWith` dropped from
        `FillingFolds`' import (`HExpInternal` has no export list, so
        nothing there). Spec: `prop_pairFoldLaws`, `prop_listFoldLaws`,
        `genPairCase`, `genListCase`, `genLawfulSource`,
        `genDelimitedSource`, `genMachineText`, `genSeparator`,
        `genSeparated`, `genPairOver`; the oracle checks become
        `foldFamilyChecks` with a separator (`genPartSeparator`,
        `separatorChecks`), oracles `expectedPair`, `expectedList`,
        `pairCanComplete`, `listCanComplete` take it.
      - Generator fix: the later-item rejection cover sat at 0.45%
        (`checkCoverage` ran 819,200 tests). Short parts and copies of
        the first part did not lift it; the last part taking half the
        size did (1.6–2.1%). The two specs run in 3.3–3.6 s.
      - Covers (3 runs, about half → minimum): pair families 16/17/14
        and 16/16/15, ended 4, rejected 37, reading on 7, separator in
        the text 39, ended before the separator with a filling 5.3,
        ended early with another reading 14, > 9 characters 38, a
        character outside 46; list families 16/17/14, ended 23, rejected
        16, reading on 8, > 1 item 47, item ended early with another
        reading 12, later rejection changes 0.85, first rejection
        changes 1.5, > 9 characters 43, a character outside 46;
        separator checks 46 and 20.
      - Mutations, 3/3 each: `endedEarly` frozen (9–53 tests); early-end
        check removed (7–32); ended item frozen (47–60); rejected first
        item frozen (8–32); `endedAtItems` frozen (74–200); early end
        drops the rest of the chunk (16–25); `endedAtItems` hands back
        nothing (6–23). Blind spot, separator only below U+0100: oracle
        3/3, laws 0/3 (still lawful, as expected).
      - Deviations: the oracle checks use `genPartSeparator`, not
        `genSeparator`; the CHANGELOG examples are prose.
      - Formalization: no `rocq/` change and nothing breaks (`Lawful` is
        unchanged; `rejectedWith`, `endedFold` still translated).
        `pairFold` and `listFold` aren't modelled; a proof would need
        `fmap`, `endedEarly`, `endedAtItems` and the separator found at
        one place whatever the cuts (`breakOn_first`, `breakOn_extend`).
      - `/verify`: stack 277/0 (81.1 s), cabal 277/0 (151.9 s, no
        warnings), wasm 277/0 PASS (486.9 s, beside the others; was
        321 s, cause not checked); `make metatheory` exit 0, no
        undefined reference, the same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change); fourmolu, 80 columns, names and
        plan references clean.
    - [x] **P1.17a4c** (a4c1 and a4c2 done) `orFold` and `eitherFold`
      over random lawful folds. Planned 2026-12-24
      (`~/.claude/plans/ancient-floating-parrot.md`); split into a4c1
      and a4c2 before any code, since it grew. Two findings, both run
      against the code before the fix (scratchpad experiment, to be
      copied into `experiments/` in a4c2):
      - law 1: once a side rejects, `orFold` freezes that side's reason
        (`mapReasons (bothReasons leftReason) rightFold`). A left fold
        whose reason is the text read once it holds a z, against
        `naturalFold`: `z` then `a` gives `z; unexpected 'z', expecting
        a digit`, `za` whole gives `za; …`.
      - law 6, with library folds only: `eitherFold (validateFold
        atMost100 naturalFold) (keywordFold [("10", ())])` reading
        `1000,` ends with `(Right (), "00,")`, but `runFold` of `10` is
        `Right (Left 10)`. Split off as P1.17a4e (your call).
    - [x] **P1.17a4c1** the generator and its claim: folds by the text
      read that keep their fillings (once a fold shows a filling it
      never rejects, nor ends before that filling's text).
      - Done 2026-12-24 (reviewed by question, committed at your
        request).
      - Code (tests only): `Test.Helpers` gains `TextReadFamily`
        (`EveryLawfulFold`, `FillingsKept`), which `textReadOutputs`
        and `firstStopOf` take, and `keepingFoldOf` (one body with
        `lawfulFoldOf`, same O(n²) per output). Spec: `KeepingSource`
        (`KeepingRandom`, `KeepingMachine`), `foldOfKeeping`,
        `drawnFoldOf`, `isKeepingRandom`, `genKeepingSource`,
        `genKeepingSourceCase`, `machineFoldWith` (`machineFold` is
        `machineFoldWith machineResult`), `keepingResult`,
        `prop_keepsFillings`, `prop_keepingFoldLaws`,
        `prop_keepingFoldReadOff`.
      - Metatheory: `def:keeps-fillings` (also defining κ, the keeping
        folds by the text read), `lem:keeping-text-read-folds` proved on
        paper (κ lawful and keeping; reaches every keeping lawful fold;
        a machine whose rejected states make reasons keeps its
        fillings, with β as the counterexample without the
        hypothesis); a claims-table row. Rocq: none.
      - Delimited folds and raw random machines don't keep their
        fillings (delimiter `ab`: `Right "xa"`, then ends at `x` after
        `xab`), so they are left off the left side.
      - Covers (3 runs, about half → minimum): random 50 → 25, machine
        49 → 24, ended 67 → 33, rejected 10–12 → 5, reading on 20–22 →
        10, whole reading a filling 14–15 → 7, drawn rejection made an
        end 18–19 → 9, drawn filling past the end made a reason 32 →
        16, > 9 characters 67 → 33; read-off the same families and
        stops.
      - Mutations (`Test/Helpers.hs`), 3/3 each, all by the properties
        (Falsified), not by a cover: ends at the shortest filling;
        a rejection after a filling stays one; a filling past the end
        stays a filling; probe, `keepingFoldOf` as every lawful fold.
        The third passed the read-off 3/3: see the gap below.
      - Gap (recorded in the lemma's record): in the read-off of part
        2, the random family is κ itself, so a κ that is wrong agrees
        with itself; only machines' folds test it. Closed in a4c2 by
        a third family (your call).
      - Checks: `make t` 279/0 (92.8 s); `make metatheory` exit 0, no
        undefined reference, the same 8 overfull boxes; fourmolu,
        80 columns, names and plan references clean. cabal and wasm at
        a4c2's `/verify`; `make rocq` skipped (no `rocq/` change).
    - [x] **P1.17a4c2** the fix and the laws: `orFold` reads on a
      rejected side (cheap: one more `foldMore` per chunk, O(1) for
      library folds); `mapReasons` deleted; laws for `orFold` and
      `eitherFold` over a keeping left fold and any lawful right fold;
      `orFold` keeps its fillings when both sides do;
      `lem:or-fold-lawful` on paper; `conj:folds-lawful` narrowed to a
      keeping left fold; CHANGELOG; the experiment copied in.
      - Added (your call, 2026-12-24): `orFold` over two keeping folds
        as a family of the keeping properties. Corrected the same day
        (your call): that family alone doesn't close a4c1's gap, since
        its reasons change after rejecting only when a side's do, and
        only κ's do. So two families were added: `KeepingGrowingReason`
        (a keeping machine under `growingReasons`, whose reason is
        followed by all the text read once it rejects: independent of
        κ, and lawful when cut anywhere, unlike "the text since the
        rejection") and `KeepingAlternative` (`orFold`/`eitherFold`
        over two keeping sources, nested at half the size).
      - Done 2026-12-24 (ticked and committed at your request).
      - Code: `orFold` decides every step from both sides' current
        outputs and reads both on; outputs at the chunk where a side
        first rejects are unchanged, so doc examples and unit tests keep
        theirs. Haddock: lawful when the left fold keeps its fillings,
        with the `validateFold` example; `eitherFold` likewise.
      - Tests: `Test.Helpers` gains `growingReasons` (moved from the
        spec: it needs the `FillingFold` constructor). Spec:
        `OrCombinator`, `alternativeOf`, `KeepingFamily`,
        `keepingFamily`, `keepingMachineFold`, `keepingFamilyCovers`,
        `reasonMoved`, `genOrCase`, `prop_orFoldLaws` ("orFold and
        eitherFold over a left fold that keeps its fillings and any
        lawful right fold"); `isKeepingRandom` dropped; one property
        for both combinators instead of two (`orCovers` not needed).
      - Covers (3 runs, about half → minimum): or laws: orFold 50 /
        eitherFold 49 → 24; left families 22–27 → 11/11/12/11; right
        31–36 → 15/16/15; ended 53–58 → 26; rejected 3.0–3.4 → 1.5;
        reading on 39–44 → 19; a side's reason moved 4.5–5.8 → 2.2;
        right side's end 13–14 → 6.5; > 9 characters 68 → 33; other
        character 91 → 45. Keeping laws: families 24–26 → 12; ended 60 →
        30; rejected 8.6–8.9 → 4; reading on 30 → 15; filling 23 → 11;
        rejection made an end 9.7–10.5 → 4.8; filling made a reason
        36.5 → 18. Read-off: ended 60 → 30; rejected 8.3 → 4; neither
        30.5 → 15; a non-random fold's reason moved 2.8–3.6 → 1.4.
      - Mutations, 3/3 each: left reason frozen and right reason frozen
        (or laws); right filling first (or laws "where it ends", oracle,
        unit test); shorter reading wins (or laws, oracle stop); the
        rejected side's end (lawful, so only the oracle's "stops as soon
        as no text can complete it"); probe, left fold any lawful fold
        (or laws, "where it ends": confirms law 6 on random folds); κ
        rebuild keeps its first reason (keeping read-off, every time via
        `KeepingGrowingReason`: the gap is closed).
      - Metatheory: `def:or-fold` (the either fold),
        `lem:or-fold-lawful` on paper (lawful when the left keeps its
        fillings; keeping when both do; `eitherFold` via `fmap`), with
        counterexamples for each hypothesis and the frozen-reason
        remark; `conj:folds-lawful` narrowed and resting on it; the
        keeping lemma's record updated (four families, gap closed); a
        claims-table row. Rocq: none.
      - Experiment: `experiments/orfold-laws` (README, `run.ghci`, logs
        before and after the fix).
      - `/verify`: stack 280/0 (116.2 s), cabal 280/0 (127.7 s, no
        warnings), wasm 280/0 PASS (411.3 s), all beside each other;
        `make metatheory` exit 0, no undefined reference, the same 8
        overfull boxes; `make rocq` skipped (no `rocq/` change);
        fourmolu, 80 columns, imports, names and plan references clean.
    - [x] **P1.17a4e** (new, 2026-12-24, your call to split it off)
      `orFold`'s end where the left fold takes back a filling (law 6;
      the `validateFold` example above). Options set out: keep the left
      fold's history; keep the restricted claim (a trap: it compiles and
      gives an unlawful end); or a `KeepingFold` type (API break, and
      `validateFold` could never be a left side).
      - Decided (your call, 2026-12-24): the left fold's history. When
        the right fold ends with `(v, back)` after the text read `x`,
        the end value is settled to `fromRight v (runFold leftStart c)`,
        `c` being `x` without its last `|back|` characters: the left
        filling at `c` if it shows one, which is `orFold`'s own whole
        reading there. History is held only while the right fold reads
        on: once it ends, `c` is fixed (law 4) and the value is one
        shared thunk; once it rejects, it never ends.
      - Done 2026-12-24 (ticked and committed at your request).
      - Findings (read off the code, no claim written): every base fold
        keeps its fillings (the eight `foldFilling` folds by part 3 of
        `lem:keeping-text-read-folds`, `spanFold` and `realFloatFold`
        the same way, `textFold`/`wholeFold`/`rejectedFold`
        trivially); `fmap` and `orFold` pass keeping on (proved);
        `pairFold` keeps when its second fold does and `listFold` when
        its item fold does (unproved, untested); `validateFold` and a
        user's machine whose rejected state makes a filling don't. A
        natural counterexample turned up: `eitherFold (validateFold
        atMost100 naturalFold) (boundedFold @Int8)` reading `1000,`
        ended `Right 100`, whole reading of `100` `Left 100`.
      - Code: `orFold` = `alternativesWith (LeftSince leftFold [])`;
        new `LeftPast` (`LeftSince` start fold and chunks /
        `LeftForgotten`), `alternativesWith`, `settledRightValue`,
        `withEndValue`; `fromRight` and `runFold` imported. Haddock:
        lawful whenever both folds are, the cost, an Int8 example;
        `eitherFold` likewise. No API change. Cost: one cons per chunk
        while the right fold reads on; O(text read) plus the left fold
        over `c`, once, when the end's value is forced. Not chosen: a
        left fold per chunk boundary (refeed one chunk, but holds every
        state).
      - Tests: `genOrCase` and `prop_orFoldLaws` ("orFold and eitherFold
        over any lawful folds") draw the left from `genLawfulSource`;
        new `leftFillingAtEnd`; unit test `test_validatedLeftCounts`
        ("orFold: the left filling counts at the right fold's end").
        The keeping property is unchanged.
      - Covers (one run, about half → minimum): left families 33/33/33
        → 16/16/16; right side's end where the left shows a filling 9.8
        → 4.8, a reason 13.3 → 6.6; the others unchanged (measured:
        ended 47, rejected 13.6, reading on 39, reason moved 3.2, right
        side's end 23).
      - Mutations, 3/3 each: end value always the right one, refeed from
        the current left fold, refeed over the whole text read, and
        history dropped when the left side rejects (or laws and unit
        test); `withEndValue` not passed on by `foldMore` (or laws).
      - Metatheory: `def:or-fold` (end settled), `lem:or-fold-lawful`
        retitled "The either fold is lawful", part 1 with no hypothesis,
        proof rewritten, a design remark with both examples and why a
        keeping left fold never needs settling; record, `conj:folds-
        lawful` and the claims-table row follow. Rocq: none.
      - Experiment: `experiments/orfold-laws` gains the Int8 case and
        logs `before-history.txt` / `after-history.txt`; guesses held.
      - CHANGELOG: a Changed entry for the settled end.
      - `/verify`: stack 281/0 (136.0 s), cabal 281/0 (124.7 s, no
        warnings), wasm 281/0 PASS (503.8 s), all beside each other;
        `make metatheory` exit 0, no
        undefined reference, the same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change); fourmolu, 80 columns, imports,
        names and plan references clean.
      - Follow-up, your call: P1.17a4f, a claim for which ready-made
        folds keep their fillings, with properties (nothing rests on it
        now).
    - [x] **P1.17a4f** (new, agreed 2026-12-24, planned 2026-12-24) a
      metatheory claim, with properties, for which ready-made folds keep
      their fillings (`def:keeps-fillings`). Nothing rests on it since
      a4e; it documents what users get from the library. Starting
      points, read off the code in a4e (see its Findings): every base
      fold keeps (the eight `foldFilling` folds by part 3 of
      `lem:keeping-text-read-folds`; `spanFold`, `realFloatFold`;
      `textFold`, `wholeFold`, `rejectedFold`); `fmap` and `orFold`
      pass keeping on (proved); `pairFold` keeps when its second fold
      does and `listFold` when its item fold does (to prove and test);
      `validateFold` doesn't (counterexample: `validateFold atMost100
      naturalFold` shows 10 at `10`, rejects at `1000,`). Properties
      over the keeping families of `genKeepingSource`, and the base
      folds over their own texts. Starts at explain, in plan mode.
      - Planned (2026-12-24, approved): full plan in
        `~/.claude/plans/peaceful-jumping-sedgewick.md`. Finding: the
        `listFold` guess is false (`listFold ',' decimalFold` shows `[5]`
        at `5`, rejects at `5.,`); split off as P1.17a4h, your call. In
        short:
        - `lem:library-folds-keep` (proved on paper): part 1, every base
          fold keeps; part 2, `pairFold` keeps when its second fold does,
          for any first fold. Counterexamples (unit tests): `validateFold`,
          `pairFold` with a non-keeping second, `listFold` over
          `decimalFold`. Rests on `conj:fold-filling-lawful`.
        - Rocq: `rejectedFold_keepsFillings`.
        - Tests: `FillingPromise` (`PromisesNothing`, `PromisesKeeping`)
          on `foldFamilyChecks`, adding "keeps its fillings" per family;
          the same for `keywordFold`, `nonEmptyFold` and `wholeFold` over
          random parsers; "pairFold keeps its fillings when its second
          fold does" over any first fold and `AnyKeepingSource` (with
          `keepingRandomFoldOf`, a fold by the text read made to keep its
          fillings, not necessarily lawful).
      - Done (2026-12-24, reviewed):
        - Counterexamples confirmed in ghci before writing them: all four
          as predicted, with the reasons the unit tests now check
          ("above 100", "expecting a digit"). Every base fold's rejected
          state makes a `Left`, read off the code.
        - Metatheory: `lem:library-folds-keep` as planned (parts 1 and 2,
          the `fmap`/`orFold` sentence, the counterexample remarks, the
          proof, record, claims-table row proved on paper / in part).
        - Rocq: `rejectedFold_keepsFillings` (`cbn` unfolds the
          cofixpoint); `Assumptions.v` 208 lines, all closed.
        - Tests: as planned, plus, beyond the sketch:
          `stoppedAfterFillingCover` (the stop cover apart from the
          filling cover, since `wholeFold` and `nonEmptyFold` never stop),
          a `Double` minimum argument on both cover helpers (one minimum
          can't fit both 13% and 4.7%), `genWholeFoldCase`,
          `wholeFoldCaseTables`, `prop_wholeFoldKeepsFillings`, and a
          more-text bias in `genKeepingPairCase` (half the time the
          second fold's own texts joined by the separator; it barely
          moved the rates).
        - Decision (finding from `/mutation-check`): `prop_keepsFillings`
          now reads the text and the more text whole, as
          `def:keeps-fillings` does, instead of the more text as a
          second chunk; the two agree only for lawful folds, and part 2
          is about any fold. A `foldChunks` ending at the earliest
          complete prefix passed 3/3 before, caught 3/3 after. Its other
          users also check the laws, so nothing is lost.
        - Covers (measured, set at half): family checks 6.5% filling / 6%
          stopped (lowest measured 13.3% `boundedFold @Word8`, 12.0%
          `charFold`); `keywordFold` 17 / 13; `nonEmptyFold` 42;
          `wholeFold` 25; pair 2.3 / 0.42, separator 38, second families
          25 each.
        - `/mutation-check`, 3 runs each: `spanFold`'s rejected result a
          `Right` caught 3/3; `foldChunks` earliest complete prefix
          caught 3/3 (after the fix); `pairFold` at the last separator
          caught 3/3; `keepingRandomFoldOf`'s end bound dropped (probe)
          caught 3/3.
        - `/verify`: stack 313/0 (51.1 s), cabal 313/0 (45.4 s, no
          warnings), wasm 313/0 PASS (154.2 s), beside each other;
          `make metatheory` exit 0, no undefined reference, the same 8
          overfull boxes; `make rocq` exit 0, 208 closed; fourmolu, 80
          columns, imports, names and plan references clean.
        - Follow-ups (your call, added as tasks): P1.17a4i (the pair
          property's low rates), P1.17a4j (a property for
          `rejectedFold`).
    - [x] **P1.17a4h** (new, split from P1.17a4f 2026-12-24; done
      2026-12-24) folds that hold their fillings (`listFold` moved to
      P1.17a4k).
      `def:holds-fillings`: a fold holds its fillings when it keeps them
      and, once it shows a filling, shows one until it ends. Starting
      points: `naturalFold`, `integerFold`, `boundedFold`, `charFold`,
      `spanFold`, `nonEmptyFold`, `textFold` and `rejectedFold` hold;
      `decimalFold` (`5`, then `5.`), `realFloatFold`, `clockFold`,
      `keywordFold [("a", …), ("abc", …)]` (at `ab`) and `wholeFold` need
      not. `listFold` keeps its fillings when its item fold holds them,
      for any item fold, lawful or not (from the code: an item that is
      neither a filling nor ended at a separator makes the list reject,
      or end before the item). Tests: a holding family of folds by the
      text read (`FillingsHeld` in `TextReadFamily`: after the first
      filling and before the stop, a reason is shown as a filling); a
      `PromisesHolding` constructor for `FillingPromise`; `listFold ','
      naturalFold` switched to `PromisesKeeping`. Starts at explain, in
      plan mode.
      - Planned (2026-12-24, approved): full plan in
        `~/.claude/plans/unified-riding-avalanche.md`. Your calls: split,
        with `listFold` moved to P1.17a4k; its hypothesis "lawful, and
        holds". Finding: `listFold` reads a stopped item's fold on in a
        second chunk, so an unlawful item fold that holds its fillings
        read whole can still make the list reject. In short:
        - `def:holds-fillings`, and the held fold by the text read (the
          kept fold over a reading where, from the first filling until the
          stop, a reason is shown as a filling).
        - `lem:holding-text-read-folds`: part 1, the held fold is lawful
          and holds; part 2, it reaches every lawful fold that holds;
          part 3, a machine's fold holds when, besides the keeping
          condition, a state that makes a filling steps to one that makes
          a filling or is rejected.
        - `lem:library-folds-hold`: `textFold`, `rejectedFold`, the
          natural, integer and bounded folds, `charFold`, `spanFold`,
          `nonEmptyFold`; `keywordFold` exactly when every text that
          begins with a word and begins a word is a word; `wholeFold`
          exactly when its parser accepts every longer text.
          Counterexamples: `decimalFold`, `realFloatFold`, `clockFold`,
          `keywordFold [("a", …), ("abc", …)]`, `wholeFold (runFold
          naturalFold)`.
        - Rocq: `HoldsFillings`, `rejectedFold_holdsFillings`.
        - Tests: `FillingsHeld`, `heldFoldOf`; `PromisesHolding` with
          "holds its fillings" per family; `HoldingSource` (random,
          `heldMachineFold`, growing reasons) with laws and read-off
          properties; `keywordFold` over `withWordsBetween`, `wholeFold`
          over `acceptingLonger`; five unit tests; `genKeywordInput`'s
          word count made sized (finding: fixed cap of 6).
      - Done (2026-12-24, reviewed):
        - Counterexamples confirmed in ghci first, all five as predicted,
          each a reason without a rejection or an end: `decimalFold` and
          `realFloatFold` "expecting a digit", `clockFold` "expecting a
          digit from 0 to 5", `keywordFold` "expecting 'c'", `wholeFold
          (runFold naturalFold)` "unexpected 'a', expecting a digit".
        - Helpers: `FillingsHeld`, `heldFoldOf`, `keepsFillingsIn`; the
          held reading is worked out inside `firstStopOf`'s walk (O(n)
          calls per text, as before), which now starts at the empty prefix
          and carries the reading at the whole text in `NeverStops`, so
          the walk has no unreachable case; `allPrefixes` exported.
        - Spec, beyond the sketch: `fillingAtTextCover` (shared by
          `prop_keepsFillingsCovered` and the new
          `prop_holdsFillingsCovered`), `HoldingFamily`,
          `holdingSourceCaseTables`, the `FillingThenReason` type synonym,
          and `genCutFoldInput`: the shared holding check draws, half the
          time, one of the fold's texts cut in two. Without it the case
          where holding says more than keeping (a filling, then reading
          on) was 0.4% for `boundedFold @Word8` and 0.9% for `@Int8`;
          with it the lowest is 4.2% (`Word8`). `wholeFoldCaseTables` now
          shows the parser at every prefix, which `acceptingLonger` reads.
        - Covers (measured, set at half): shared holding check 6.5
          filling / 2 reading on (lowest 12.9% / 4.2%, `Word8`);
          `nonEmptyFold` 42; `keywordFold` holding 39 words added / 25 /
          7; `wholeFold` holding 47 / 24; holding families 15 each, laws
          37 ended / 6 rejected / 7 reading on / 6 filling / 2 reading on
          after a filling / 0.6 a reason made a filling / 1.7 a later end
          / 33 long; read-off 37 / 6 / 7 / 2. `keywordFold`'s other covers
          still pass with the sized word count (34 vs 90%, 19 vs 37%,
          repeated word 15 vs 91%; keeps 17 vs 49%, stopped 13 vs 35%).
        - Metatheory: `def:holds-fillings` (with the held reading and
          `η`, and a remark that the two halves are apart: `decimalFold`
          keeps but doesn't hold, the tests' delimited fold shows a
          filling until it ends but doesn't keep),
          `lem:holding-text-read-folds`, `lem:library-folds-hold`, their
          proofs, records and two claims-table rows; `keywordFold`'s
          record no longer lists "more than 6 distinct words" as a gap.
        - Rocq: `HoldsFillings`, `rejectedFold_holdsFillings`;
          `Assumptions.v` 209 lines, all closed.
        - `/mutation-check`, 3 runs each, all caught 3/3: `charFold`'s
          second character makes `CharNone`; `spanFold`'s rejecting chunk
          makes `SpanRead []`; `keywordFold`'s missing child goes to an
          empty trie node (keeping and the laws pass it; only holding
          catches it); probe of `firstStopOf` (`NeverStops` given the
          drawn reading), caught by the fold laws of "a fold that holds
          its fillings holds them, and is lawful". Each failure was the
          holding counterexample, except the probe's ("where it ends").
          Files restored, checked with `cmp`.
        - `/verify`: stack 332/0 (55.3 s), cabal 332/0 (49.0 s, no
          warnings), wasm 332/0 PASS (189.5 s), beside each other;
          `make metatheory` exit 0, no undefined reference, the same 8
          overfull boxes; `make rocq` exit 0, 209 closed; fourmolu, 80
          columns, names and plan references clean. After the runs, three
          `let` bindings got their comments (no code change); rebuilt and
          rechecked format, columns and plan references.
    - [x] **P1.17a4k** (new, split from P1.17a4h 2026-12-24; done
      2026-12-24) `listFold` keeps its fillings over a lawful item fold that
      holds them (your call: this hypothesis, not the end laws alone; the
      proof uses only the end laws, which the record notes). Also:
      - the counterexample without lawfulness: an item fold like
        `naturalFold` on texts that start with a digit, which at `a` has
        ended at the empty text and rejects on its next chunk; the list
        shows `[1]` at `1` and rejects at `1,a,b` (check in ghci);
      - `listFold` need not hold its fillings (`1`, then `1,`);
      - `fmap` passes holding on: a part of `lem:fold-map`, and
        `mapFold_holdsFillings` in Rocq;
      - a property over the holding families as item folds;
      - `listFold ',' naturalFold` switched to `PromisesKeeping`.
      Starts at explain, in plan mode.
      - Planned (2026-12-24, approved): full plan in
        `~/.claude/plans/dapper-launching-neumann.md`. In short:
        - a new lemma `lem:list-fold-keeps`, after `lem:library-folds-hold`
          (so it follows `def:holds-fillings`), not a part 3 of
          `lem:library-folds-keep`; the proof uses laws 4 and 6 of the
          item fold only; counterexamples for holding (`decimalFold`,
          moved there) and lawfulness (a unit test);
        - `lem:library-folds-hold` gains `listFold ',' naturalFold` at `1`,
          then `1,`; `lem:fold-map` part 2 gains holding, with
          `mapFold_holdsFillings` in Rocq;
        - tests: `prop_listKeepsFillings` over the holding families
          (half the input a cut text), `prop_fmapKeepsHolding`,
          `holdingSourceTables` takes a separator, two unit tests, and the
          `listFold` family switched to `PromisesKeeping`;
        - finding, fixed here: `genListText` drew a fixed 1 to 4 parts; it
          is replaced by the sized `genSeparated`.
        - Revised at step 2 (approved): the public API exports
          `FillingFold` without its constructor, so the unlawful item fold
          is `endsBeforeNonDigits` in `Test.Helpers`, not local to the spec.
      - Done (2026-12-24, reviewed):
        - ghci first: `listFold ',' endsBeforeNonDigits` shows `[1]` at
          `1`, rejects at `1,a,b` ("read on after its end"), and at `1,a`
          has ended with `([1,0], "a")`; `listFold ',' naturalFold` at `1,`
          shows "expecting a digit", neither rejected nor ended.
        - `genListText` kept, on `genSeparated`, with a branch of natural
          numbers only (`arbitrarySizedNatural @Integer`): with
          `genPartText` alone the family's covers failed ("accepted" 5.3
          vs 6, keeping 5.4 / 4.8 vs 6.5 / 6), and `genNumberText` is
          mostly not naturals. Now 50 / 25 / 51; new cover `manyItemsCheck`
          (more than four items, 84%, set 42).
        - `genKeepingListCase` has three kinds, not two: plain, cut, and a
          cut whose more text, up to its first separator or else none of
          it, is followed by a separator and an item the item fold rejects
          (`suchThatMaybe` over its own texts). Without it, "a filling,
          then a rejected item ends the list" was 0.08%, and the mutation
          there was caught 1 of 3; now 0.8%. Found rates of a rejected
          item: 49% random, about 30% machines' folds.
        - Covers (measured, set at half): list keeping 45 separator in the
          text / 12 filling / 8 stopped / 3.5 last item reads on to a
          separator / 0.4 a rejected item ends the list; family covers 15;
          `fmap` holding 36 ended / 7 two fillings joined / 6 filling / 2
          reading on.
        - Metatheory: `lem:list-fold-keeps` with proof, remarks (laws 4
          and 6 only; holding and lawfulness each with a counterexample),
          record and table row; `lem:library-folds-hold` six examples;
          `lem:fold-map` part 2 with holding; `conj:folds-lawful`'s record
          gives the list texts.
        - Rocq: `mapFold_holdsFillings`; `Assumptions.v` 210, all closed.
        - `/mutation-check`, 3 runs each, files restored (`cmp`): later
          item with no filling rejects the list, caught 3/3 (new property,
          family keeping, family stop); rejected item after items rejects
          the list, caught 3/3 after the generator fix; `fmap` drops the
          end, caught 3/3 (8 properties, the holding one among them).
          Probe: the plain cut branch dropped still passes (reads on 6.0
          vs 7.2%), as the rejected-item branch cuts too; kept, as it is
          the only one with more items after the separator (your call).
        - `/verify`: stack 337/0 (64.6 s), cabal 337/0 (48.0 s, no
          warnings), wasm 337/0 PASS (156.6 s), beside each other;
          `make metatheory` exit 0, no undefined reference, the same 8
          overfull boxes; `make rocq` exit 0, 210 closed; fourmolu, 80
          columns, names and plan references clean.
    - [x] **P1.17a4i** (new, from P1.17a4f's open questions, 2026-12-24;
      done 2026-12-24) strengthen "pairFold keeps its fillings when its
      second fold does". Measured in P1.17a4f: only 5.2% of cases show a
      filling at the text, and 0.95% a filling then a stop after the more
      text (covers 2.3% and 0.42%). Cause, measured in ghci over 3000
      cases: the first part makes a filling at the separator in 36% of
      lawful first folds but only 15% of folds by the text read and 14% of
      folds by the chunks read (random unlawful folds mostly end before
      the separator, handing back text); given that, the second part
      shows a filling about a third of the time. Options to weigh: weight
      the first-fold families toward the lawful ones, or bias the random
      folds' ends toward handing back nothing, as a branch beside the
      general case (bias, not narrowing, per `general-claims.md`); and
      raise the stop rate. Fix the generator, not the minimums; then
      re-measure, reset the covers at half, and update the record of
      `lem:library-folds-keep`. Starts at explain, in plan mode.
      - Planned (2026-12-24, approved, then revised and approved): plan in
        `~/.claude/plans/recursive-frolicking-toast.md`. Neither listed
        option: search for the rare case on purpose (P1.17a4k's lesson),
        in a half of the cases beside the unchanged draw (your call).
      - Done (2026-12-24, reviewed), in two steps:
        - Step 1: `genKeepingPairCase` gained a searched half
          (`suchThatMaybe`: a first part the pair reads past the separator
          after, a second part the second fold shows a filling at, more
          text the pair stops after; a part not found is the drawn one).
          Filling 20% / stop 13%. Open point found: the searched half
          reached a filling only ~40% of the time.
        - ghci probes (scratchpad, 3000–4000 cases): the second search
          found ~86%; the first only 22% for random first folds vs 61–77%
          lawful. Cause: QuickCheck draws a random `Maybe` as `Just` 3 in
          4, so ~74% of random folds have ended before reading anything,
          mostly handing back text, and `pairFold`'s `endsEarly` check at
          the start makes the pair reject at every text (70% of random
          first folds: no part passes). Also a confound: the search asked
          the real pair, so a second fold rejecting before reading
          anything (22.6% of cases; keeping random folds need not be
          lawful) failed it.
        - Step 2 (your call: fix it, and share the pair): the first
          fold's family is drawn first (`AnyFoldFamily`, `anyFoldFamily`,
          `genAnyFoldSourceOf`, on the `KeepingFamily` pattern;
          `genAnyFoldSource` and `anyFamilyCovers` rewritten on them, same
          distribution and labels); the searched half searches a fold of
          that family together with its part, against a pair whose second
          fold never rejects (`wholeFold Right`); `keepingPairFoldOf`
          shared by the generator and the property. Prototype in ghci
          first: 19.2 → 38.5% filling, 12.8 → 26.2% stop, families even.
        - Covers (measured over 3 × 4000, set at half): filling 40% (set
          20), stop 26.5% (13), new "first: a fold that need not be
          lawful, and a filling at the text" 23% (11); separator 88% (38)
          and family covers unchanged.
        - Metatheory: the record of `lem:library-folds-keep` describes
          the family drawn first, the joint search, why, and the minimums.
        - `/mutation-check` after each step, 3 runs each, file restored
          (`cmp`): `pairFold`'s second part's end hands back the separator
          before its text, caught 3/3; its end becomes a rejection, caught
          3/3.
        - `/verify` (step 2): stack 337/0 (53.4 s), cabal 337/0 (54.2 s,
          no warnings), wasm 337/0 PASS (190.0 s; 156.6 s before the task,
          185.5 s after step 1), beside each other; `make metatheory`
          exit 0, the same 8 overfull boxes; `make rocq` skipped (no
          `rocq/` change); fourmolu, 80 columns, names and plan
          references clean.
    - [x] **P1.17a4j** (new, from P1.17a4f's open questions, 2026-12-24;
      done 2026-12-24) a property for `rejectedFold` keeping its fillings.
      It is covered only by the Rocq proof `rejectedFold_keepsFillings`,
      as its laws are by `rejectedFold_lawful` (`conj:folds-lawful`'s
      record lists it as a gap). The property is vacuous on its own (the
      fold never shows a filling), so the task is to decide whether a
      property adds anything: e.g. "never shows a filling, for any reason
      and any text" (which is what makes keeping hold), over random
      reasons and fold input, beside the laws; and whether
      `conj:folds-lawful`'s gap for `wholeFold` and `rejectedFold` gets
      the same treatment. Update the record of `lem:library-folds-keep`.
      Starts at explain, in plan mode.
      - Planned (2026-12-24, approved): plan in
        `~/.claude/plans/fizzy-wibbling-mango.md`. Found: the paper proof
        of `lem:library-folds-keep` rests on "`rejectedFold r` shows the
        whole reading r after every text"; that exact behaviour is the
        property, and the laws, keeping and holding follow from it.
      - Decisions: "shows only its reason" alone for `rejectedFold`, no
        laws property beside it (it fails on every mutation the laws
        catch, and two the laws miss: another whole reading, another
        rejection reason). The `parserFold` local of the `wholeFold`
        properties stays duplicated, not lifted (your call, by approving
        the plan as written).
      - Done (2026-12-24, reviewed), in `FillingFoldsSpec`:
        - "rejectedFold shows only its reason, before and after any
          text" (`prop_rejectedFoldShowsOnlyReason`, generator
          `genRejectedFoldCase`): any reason and any text, cut at random
          points, then read further; every output is the reason as whole
          reading, rejected with it, not ended. Covers (measured):
          pieces 45% (95.7%), a reason not empty 47% (94.3%), a text of
          more than 9 characters 33% (66.5%).
        - "the fold laws, for any parser" under "wholeFold"
          (`prop_wholeFoldLaws`), over `genWholeFoldCase`; a filling at
          the text 25% (50.6%).
        - Metatheory: the records of `conj:folds-lawful` (gap gone),
          `lem:library-folds-keep` and `lem:library-folds-hold` cite the
          properties; Rocq status unchanged.
        - `/mutation-check`, each 3 of 3: whole reading `Left ""`;
          rejected with `Just ""`; `foldMore` with another reason;
          `wholeFold` without reversing its chunks, with only the last
          chunk, with only the last 3 (blind-spot probe). "Ended while
          rejected" can't be written: no filling to end with, and the
          filling type is polymorphic.
        - `/verify`: stack 339/0 (53.2 s), cabal 339/0 (50.2 s, no
          warnings), wasm 339/0 PASS (233.2 s; 190.0 s before), beside
          each other; `make metatheory` exit 0, the same 8 overfull
          boxes; `make rocq` skipped (no `rocq/` change); fourmolu, 80
          columns, names and plan references clean. The wasm slowdown is
          not explained: the two properties are linear in the text;
          machine noise is a guess, untested.
    - [x] **P1.17a4l** (new, from P1.17a4j's findings, 2026-12-24; done
      2026-12-24) a property that `wholeFold parser`, read in pieces, shows
      what `parser` gives on the whole text: its whole reading after
      every cut of a text is `parser` of the text so far. Nothing checks
      it now. "the fold laws, for any parser" compares a reading in
      pieces with the whole reading, not with the parser, and the
      keeping and holding properties never compare with the parser
      either. So a `wholeFold` that changed the text before parsing
      (`parser . DT.toUpper . concatReversed`) would pass those
      properties; untested, and the unit tests that use `wholeFold` may
      catch it, but over fixed parsers only. Find or state the claim in
      the metatheory (it is used, in prose, in the proof of
      `lem:library-folds-keep`), and test it over a random parser and
      random cuts (`genWholeFoldCase`), with `/mutation-check`.
      `textFold` is the instance whose parser is `Right`. Starts at
      explain, in plan mode.
      - Planned (2026-12-24, approved): plan in
        `~/.claude/plans/delightful-frolicking-twilight.md`. Found, before
        planning, on the full stack suite, 3 runs each: `DT.toUpper`
        before the parser is caught only by unit tests and the round trip
        (through `textFold`); `"!"` on every reason only by the unit test
        "a parser that rejects a longer text"; `"!"` on reasons after more
        than 2 characters is missed (339/0). No `wholeFold` property
        failed on any.
      - Decisions: lift the `parserFold` local to a top-level
        `randomParserFold = wholeFold . eitherByText` in the spec (your
        call, 2026-12-24: a fourth copy breaks the no-duplication rule),
        used by the keeping, laws and new properties; the holding
        property keeps its own local (a different fold). The claim is a
        lemma proved on paper from `foldChunks`' code, not a conjecture.
        `ax:text-sequences` gains `concat`, under its existing `text`
        2.1.3 reference (the version both stack and cabal resolve).
      - Done (2026-12-24, reviewed), in `FillingFoldsSpec`:
        - "shows its parser's reading of the text read so far, for any
          parser" under "wholeFold" (`prop_wholeFoldShowsParser`), over
          `genWholeFoldCase`: before any text and after each piece and
          the further text, the outputs are the parser's reading of the
          text so far, not rejected, not ended. Covers (measured): read
          in pieces 47% (94.8%), a filling at a cut 48% (96.2%), a
          reason at a cut 48% (96.8%), both 46% (93.0%).
        - Metatheory: new `lem:whole-fold-shows-parser` (proved on
          paper; Rocq: not modelled; rests on `ax:text-sequences` and
          `ax:haskell-seq`); the proofs of `lem:library-folds-keep` and
          `lem:library-folds-hold` cite it, and list it under "Rests on";
          `ax:text-sequences` says `concat` is concatenation, and its
          record names the property.
        - `/mutation-check` of the new property, each 3 of 3: the three
          mutations above (the last the blind-spot probe) and "only the
          latest piece" (`take 1`).
        - `/verify`: stack 340/0 (60.1 s), cabal 340/0 (56.6 s, no
          warnings), wasm 340/0 PASS (197.8 s; 233.2 s before), beside
          each other; `make metatheory` exit 0, the same 8 overfull
          boxes; `make rocq` skipped (no `rocq/` change); fourmolu, 80
          columns, names and plan references clean. The faster wasm run
          fits the guess that the last slowdown was noise; untested.
    - [x] **P1.17a4d** (new, agreed 2026-12-24; done 2026-12-24) give the
      fmap argument its own metatheory claim. `conj:folds-lawful`'s
      record says, in prose only, that texts stand for any countable
      filling type: mapping a one-to-one function over a fold's
      fillings keeps and reflects lawfulness, and `validateFold`,
      `pairFold` and `listFold` commute with such maps. No entry, no
      property, no Rocq status. Sketch, to propose in plan mode:
      - a claim with three parts: `observeFold` of `fmap g` is the
        observation mapped by `g`, for any `g` and any cuts; a
        one-to-one `g` keeps and reflects the laws (on paper, from the
        first part, since the laws compare only for equality and
        shape); the combinators commute with `fmap`, for any functions
        (they never look inside a filling);
      - properties with random `Fun`s over `LawfulSource` folds, not
        only one-to-one ones (the commutation holds for every function).
        `validateFold`'s free theorem splits into two testable
        instances that compose to the general one: `g` any with `h =
        id` and `k = k' . g`; `g = id` with `k' = fmap h . k`;
      - the record's prose points to the new claim; it gains
        `orFold` and `eitherFold` parts, over any lawful folds since
        a4e (the settled end reads only `runFold`, so it commutes with
        `fmap` too);
      - Rocq: none yet (`fmap` on folds isn't modelled).
      - Planned (2026-12-24, approved): full plan in
        `~/.claude/plans/temporal-dazzling-cook.md`. In short:
        - `lem:fold-map` (proved on paper): part 1, `fmap mapping`
          reaches `fmap mapping` of what the fold reaches, after any
          pieces; part 2, lawful ⇒ lawful for any map, the converse for
          one-to-one maps (counterexample: a Bool fold breaking only
          law 6, made lawful by a constant map), keeping fillings ⇔ for
          any map. Takes over `lem:or-fold-lawful` part 3's argument.
        - `conj:fold-map-commutes` (conjecture; orFold/eitherFold over
          lawful folds on paper from `def:or-fold`): the five
          combinators commute with maps, over any folds and functions;
          validateFold as two composable instances.
        - Domain widened to every fold (general-claims): new
          `RandomChunksFold` in `Test.Helpers` (outputs as `Fun`s of the
          chunks read), beside `LawfulSource` and `RandomFold`, as
          `AnyFoldSource` in the spec. Helpers `observePieces` (replaces
          the local `readings`) and `textByText`.
        - Nine properties under "fmap over a fold's fillings"; covers
          from measured rates.
        - Finding: the combinators are parametric, so only mutants of
          `fmap` or ones that add a constraint can break commutation;
          seven named mutants planned.
        - Follow-up, your call: model `fmap` in Rocq and prove the lemma.
      - Done (2026-12-24):
        - Metatheory: `def:folds` defines `g·φ` and `ĝ` once (the copies
          in `def:or-fold` and `conj:folds-lawful`'s record are gone).
          New `lem:fold-map` (proved on paper, with the Bool
          counterexample for the one-to-one hypothesis) and
          `conj:fold-map-commutes` (conjecture; parts 1–2 proved on
          paper for lawful folds), both in the claims table.
          `lem:or-fold-lawful` part 3 and its proof now cite
          `lem:fold-map` (it now rests on it); the records of
          `conj:folds-lawful` and `lem:or-fold-lawful` cite both
          entries. Rocq: none.
        - Tests: `Test.Helpers` gains `RandomChunksFold` /
          `randomChunksFoldOf`, `observePieces` and `textByText`;
          `FillingFoldsSpec` gains `AnyFoldSource` (lawful, by the text
          read, by the chunks read), `genMapping`, case generators,
          shared cover helpers and nine properties under "fmap over a
          fold's fillings". `prop_numberedCopyFoldsAlike` uses
          `observePieces`. The docs of the validate/pair/list/or laws
          properties cite the new entries.
        - Decision (generator finding): random `Fun String String` maps
          almost never collide (two fillings made one: 1–3%, list items
          0.5%), so `genMapping` draws three kinds as often: any, results
          of at most one character, and two-valued. Collisions are what
          the constraint mutants need.
        - Covers: set to about half the rates measured with
          `genMapping` (e.g. collisions 41/22/22%, list items 4.7% → 20,
          11, 10, 2.3). Recorded in the metatheory.
        - Gap (recorded): the converse of `lem:fold-map` part 2 has no
          direct property (follows from part 1; would need the laws as a
          verdict).
        - Mutations, 3/3 each, run over the whole block: fmap ignores
          the chunk (8 of 9 props), reads each chunk twice (all 9),
          skips empty chunks (6; not the two "keeps" ones, so the
          chunks-read family is needed); listFold drops an equal item,
          pairFold shows its first value, orFold swaps on equal first
          fillings, validateFold shows the rejected value: each caught
          only by its own commutation property (validate: by the
          "check after the map" one).
        - Time: the nine properties alone 167 s with stack startup
          (listFold 41 s, pairFold 31 s, part 1 26 s, orFold 25 s),
          above the 10–40 s guessed in the plan. A first run with
          minimums of 1 near low rates took 5 min, and an unreachable
          minimum 19 min, before the covers were set.
        - `/verify`: stack 290/0 (383.4 s, beside the others); cabal
          290/0 (436.9 s, no warnings); wasm 290/0 PASS (1041.7 s; was 503.8 s); `make metatheory` exit 0, no undefined
          reference, the same 8 overfull boxes; `make rocq` skipped (no
          `rocq/` change); fourmolu, 80 columns, imports, names, module
          lists and plan references clean. No CHANGELOG entry (tests and
          metatheory only).
    - [x] **P1.17a4g** (new, agreed 2026-12-24, planned 2026-12-24) prove
      `lem:fold-map` in Rocq: model `fmap` on folds in `HoleyExp.Folds`
      (a cofixpoint), and "keeps its fillings" (`def:keeps-fillings`),
      then prove part 1 (reading pieces commutes with the map; outputs
      and `runFold` mapped) and part 2 (lawful kept for any map,
      reflected for one-to-one maps; keeping its fillings kept and
      reflected for any map). Add them to `rocq/Assumptions.v`, update
      `fact:fold-translation`, and move the lemma's status to proved in
      Rocq. Starts at explain, in plan mode; P1.17a4f follows.
      - Plan (approved 2026-12-24):
        - Definitions in `Folds.v`'s `Section Folds`, after `endedFold`:
          `mapFilling` (Stdlib has no map on sums, checked in Rocq
          9.3.0), `mapEnded`, `mapOutputs` (the metatheory's g-hat) and
          the cofixpoint `mapFold` (not `fmap`: `HExp.fmap` exists, and
          `MatcherFedSuffixes` imports both); `KeepsFillings` after
          `Lawful`.
        - Lemmas after `rejectedFold_lawful`: `mapFold_reached`,
          `foldOutputs_mapFold`, `runFold_mapFold` (part 1);
          `mapOutputs_injective` (helper), `mapFold_lawful`,
          `mapFold_lawful_reflected` (one-to-one), `mapFold_keepsFillings`
          (iff, any map) (part 2).
        - Choice: the converse's counterexample stays on paper, not in
          Rocq (recommended, accepted with the plan).
        - Then `rocq/Assumptions.v`, the module header,
          `fact:fold-translation`'s table, the lemma's record and the
          claims-table row. Checks: `make rocq`, `make metatheory`; the
          Haskell suites are skipped (no `.hs` change).
      - Done (2026-12-24, reviewed):
        - `Folds.v`: the definitions as planned, and the seven lemmas,
          plus one helper beyond the plan, `foldMore_mapFold` (one chunk
          commutes with the map), which the rewrites need: `rewrite`
          doesn't match the step up to conversion. Every proof went
          through on the first build. The helpers `foldMore_mapFold` and
          `mapOutputs_injective` are not in `Assumptions.v`.
        - `Assumptions.v`: six new lines (the part 1 and part 2 lemmas);
          207 lines, all closed.
        - Metatheory: `lem:fold-map` proved in Rocq (record names the
          lemmas; the converse's counterexample on paper only);
          claims-table row proved / proved; `fact:fold-translation`
          gains three rows and cites `def:keeps-fillings`, and says why
          the map is `mapFold`.
        - Decision: the counterexample for the one-to-one hypothesis
          stays on paper (the plan's choice, accepted).
        - Checks: `make rocq` exit 0, no `Admitted`; `make metatheory`
          exit 0, no undefined reference, the same 8 overfull boxes;
          plan references and 80 columns clean. Skipped: the stack,
          cabal and wasm suites (no `.hs`, `.cabal` or test change), and
          `/mutation-check` (no property changed).
  - [x] **P1.17b Matcher properties** (`HExpSpec`; done 2026-12-24,
    its subtasks b1–b5 closed):
    - M1 equal chunks (`DT.chunksOf`) in `prop_earlyFailure`,
      `prop_roundTrip` → any split (`genNonEmptySplits`).
      (`prop_foldPerHole` was replaced by `prop_rejectingFold`, over any
      split, in P1.10e5a1; `prop_fedTextsArePieceSuffixes` was rewritten over
      any split, empty pieces included, in P1.10e5b1.)
    - M4 (finding, P1.10e5a1) `prop_ambiguousMatcher`'s later folds come
      from the three folds of `FoldChoice`, a sub-family → any fold
      (`RandomFold`).
    - M5 (finding, P1.17a2b; not yet raised with you) "an empty hole
      read in pieces" (`prop_holeInPieces`) reads its hole with
      `ScanMachine`, whose state is the text read so far (`Fun String
      MachineReading`, `Fun String MachineStop`): a sub-family of
      machines → any machine (`RandomMachine state`, over `Int`
      states, as in `FillingFoldsSpec`). `RandomMachine` would then
      serve two specs, so it moves to `Test.Helpers` with
      `machineFold` and its generator. You decide at the proposal.
    - M2 one cut fed as one piece in `prop_prefixPartial` and
      `genMatch` → pieces fed in turn (Rocq's
      `matchIncrementalWith_views` is over every sequence).
    - M3 folds forbid nothing or z only → a random forbidden set.
    - Rename the one-letter names in `genFilledInput` and
      `prop_filledInputNonTrivial`.
    - Split 2026-12-24 (approved plan:
      `~/.claude/plans/binary-wibbling-salamander.md`). Found at the
      split: `prop_roundTrip` and `prop_prefixPartial` already have M1,
      M2 and M3; `genFilledInput`'s names are already renamed. M5's
      "sub-family" holds only in distribution (the text-read machine
      can stand for any machine, but no state of it recurs); its real
      reason is the second machine encoding beside `RandomMachine`.
      Finding: `prop_matchKindsDisjoint` cuts equal chunks and reads
      every hole with `textFold`; proposed for P1.17c E2, recorded at
      close if you agree.
    - [x] **P1.17b1 Early failure over any split and forbidden set**
      (M1, M3, renames): `prop_earlyFailure` over `genNonEmptySplits`
      and a random forbidden set (`genForbiddenOver`); `firstForbidden`
      lifted out of `delimitedFold`; `rejectForbidden` replaces
      `rejectZ`; `prop_filledInputNonTrivial` renamed and documented;
      `conj:early-failure` restated over any forbidden set.
      - Done 2026-12-24 (reviewed). As planned. `genMatch` uses
        `rejectForbidden forbidZ` until P1.17b2. `genForbiddenOutside`
        now filters a `genForbiddenOver` draw. The folds definition in
        the metatheory says the tests draw Z at random, and defines
        `rejectForbidden`.
      - Covers (3 runs → minimum): 3+ pieces 87.7–88.0 → 44, unequal
        pieces 86.4–86.7 → 43, a filling holds a forbidden character
        83.6 → 42, a delimiter character forbidden 79.5–79.7 → 40,
        nothing forbidden 5.1–5.2 → 2.5. Runs at 51 200 tests
        (`checkCoverage` settling).
      - Mutations, 3 runs each, old against new, `cmp` identical:
        - Caught by new only: `delimitedFold` naming its forbidden
          character in the set's order (new 3/3 after 13–16 tests, old
          0/3).
        - Dropped as blind spots: a literal dropping a character after
          a longer piece (missed by both: the property compares two
          matches that share all piece handling); `delimitedFold`
          checking held-back text (old caught it too: z occurs in
          delimiters).
        - No mutation found that only unequal pieces reach. Two tried in
          the hole scan (ignore a rejection on a longer, or a shorter,
          piece) were missed by both: they only delay early failures,
          which keeps the claim true, since late fails at the filling's
          end.
      - `/verify`: stack 340/0 (63.9 s), cabal 340/0 (47.7 s, no
        warnings), wasm 340/0 PASS (174.6 s), side by side;
        `make metatheory` exit 0, same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change). One Haddock reflow (comment only)
        made during the runs.
    - [x] **P1.17b2 The match views over pieces** (M2, M3): `genMatch`
      gives a `MatchCase` fed in pieces, with a random forbidden set,
      early or late rejection; an experiment first decides whether the
      views properties and `conj:match-views` widen to every fold, or
      every reachable schema too.
      - Done 2026-12-24 (reviewed). Approved plan:
        `~/.claude/plans/temporal-prancing-nest.md`.
      - Experiment (`experiments/match-views-domain`, at `bde7ef3`):
        both parts passed 10 000 cases in (a) and in (b). Outcome (b)
        matches the guess written before the run, from
        `def:matcher-views` and `lem:matcher-function-views`. So the
        domain is every reachable schema (`genSchemaRendering`:
        delimited with repeats, ambiguous, reachable), every fold, and
        any input (3:1 a prefix of the rendering plus any text, else any
        text) in non-empty pieces, finished or not.
      - Types as planned: `RejectionTiming`, `MatchInputSource`,
        `MatchCase` (fields `expMatchSchema`, `matchInputPieces`: the
        planned `expMatched` and `matchPieces` would shadow existing
        locals), `genMatch`, `matchCaseResult`, `matchCaseTables`,
        `matchCaseCovers`. `delimitedOrRandom` now takes the delimited
        folds (two callers updated); `forbiddenPool` was lifted from
        `prop_earlyFailure`. The cover check for forbidden characters
        reuses `firstForbidden`.
      - Decision (your call, mid-task): the widened domain mostly fails
        early (83% failed), so two 1:1 bias branches were added: every
        hole delimited, and the forbidden set from outside the fillings
        (`genForbiddenOutside`). The domain is unchanged.
      - Covers (3 runs → minimum): sources 31.8–35.4 → 15 each, any text
        24.5–25.5 → 12, 3+ pieces 81.7–82.7 → 40, unequal pieces
        72.7–73.7 → 36, random fold 38.5–41.3 → 19, a forbidden
        character read early 33.4–36.6 → 16 and at the end 33.5–37.2 →
        16, filled by the match 22.6–25.8 → 11, partial 12.8–15.3 → 6,
        failed 75.8–78.1 → 37, prefix fills 37.4–39.6 → 18. The old
        minimums (35/15/30/40) were for the narrow domain.
      - Mutations, 3 runs each, old against new, `cmp` identical:
        - `scan`'s schema view keeping the previous piece's reading on a
          later piece: old 0/3, new 3/3 (after 7–28 tests). Only pieces
          reach it.
        - The ambiguity failure swapping its views: old 0/3, new 3/3
          (after 4–22 tests). Only the widened schemas reach it.
      - `conj:match-views` restated over the new domain; it now rests on
        `lem:matcher-function-views` and
        `fact:matcher-function-translation`, not
        `lem:delimited-fold-lawful`. It is still a conjecture, with a
        note on why it should follow from the views lemma.
      - Follow-ups, agreed 2026-12-24: P1.17b5 (`genWithViews`), the
        `prop_matchKindsDisjoint` widening in P1.17c E2, and P1.26 (the
        proof on paper and in Rocq).
      - `/verify`: stack 340/0 (47.0 s), cabal 340/0 (55.8 s, no
        warnings), wasm 340/0 PASS (188.7 s), side by side;
        `make metatheory` exit 0, same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change).
    - [x] **P1.17b3 Any fold after the ambiguous hole** (M4):
      `AmbiguousCase`'s later folds are `Maybe RandomFold`.
      - Done 2026-12-24 (reviewed). Approved plan:
        `~/.claude/plans/moonlit-juggling-summit.md`.
      - Types as planned: `AmbiguousCase`'s last component is
        `RandomFunction HoleIndex (Maybe RandomFold)`;
        `ambiguousCaseTables` maps `describeRandomFold`. The `FoldChoice`
        and `foldOf` imports left `HExpSpec`; both stay in `Test.Helpers`
        for `genWithViews` (P1.17b5).
      - Decision: `caseFolds` reuses `delimitedOrRandom` (with a local
        `delimitedHoleFolds`) rather than the inline
        `maybe delimitedHere randomFoldOf` the handoff named: the same
        code, without a copy.
      - Decision: a new cover for the widened region, "the ambiguous
        hole's fold ended before reading" (`endedBeforeReading`: a
        random fold whose `fillingEnded` is set at the empty text, which
        none of the three old folds is). Measured 56.8–57.7% over 3 runs
        (guess before: 56%) → minimum 28. The other covers didn't move
        (repeat 40.9–43.8, 3+ pieces 88.4–89.4, unequal 86.9–87.8,
        filling 73.1–76.2, text after 95.0–96.0, hole before 74.3–77.6,
        forbids a delimiter 78.2–80.0, random fold 75.8–77.5); their
        minimums stay.
      - Mutation, 3 runs each, old against new, `cmp` identical: in
        `onEmpty`, the ambiguity reported only when the hole's fold has
        not ended: old 0/3, new 3/3 (after 1–2 tests). Only random folds
        reach it.
      - Metatheory: `thm:ambiguous-matcher`'s record says the later holes
        are read by the delimited fold or a random fold
        (`randomFoldOf`), the Rocq lemma's domain, and gains the 28%
        cover. The claim is unchanged.
      - `/verify`: stack 340/0 (53.3 s), cabal 340/0 (41.0 s, no
        warnings), wasm 340/0 PASS (198.1 s), side by side;
        `make metatheory` exit 0, same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change).
    - [x] **P1.17b4 One machine encoding** (M5): `RandomMachine` and its
      helpers move to `Test.Helpers`; `ScanMachine (RandomMachine Int)`;
      shared `machineStatesToRejection` and `machineStateRecurs`
      replace `FillingFoldsSpec`'s two local copies; a cover for a
      recurring state.
      - Done 2026-12-24 (reviewed). Approved plan:
        `~/.claude/plans/gleaming-twirling-acorn.md`.
      - Moved unchanged into a "Random machines" export section of
        `Test.Helpers` (after "Filling folds", so that section isn't
        split): `RandomMachine (..)` and its instance, `machineFold`,
        `machineFoldWith`, `machineStepOn`, `machineResult`,
        `machineRejection`, `machineReadUnlessRejected`,
        `machinePrefixStates`, `machineTables`. `Test.Helpers` gained
        `TypeApplications`. `FillingFoldsSpec` keeps `keepingResult`,
        the numbering and copy helpers, `machineFirstRejection` and
        `machineExpected`.
      - Decision: `machineStateRecurs :: Ord state => …`, by a `Set`,
        O(n log n), in place of the two `nub` copies (O(n²)); every
        caller's state is `Ord`. `machineStatesToRejection` is a local
        binding, not an export: nothing else would use it.
      - Decision: `prop_holeInPieces`'s new cover uses a local `Bool`,
        `machineStateRecursInBody`, not a `ScanFold -> Text -> Bool`
        function: the case and input are in scope.
      - `MachineReading`'s doc no longer mentions the text-read state.
      - Covers: "a machine's state recurs before it stops" measured
        8.31% → minimum 4. The other scan covers stayed far above their
        minimums; `FillingFoldsSpec`'s recurrence covers measured 25.8%
        (min 12) and 5.9% (min 2.3), unchanged.
      - Finding: the planned mutation (cache a reading by state in
        `foldFilling`) can't compile: it needs `Eq state`, and no
        library fold state derives `Eq` (`keywordFold`'s
        `KeywordReading value` never could). The text-read machine
        already reaches every `foldFilling` behaviour, so no mutation
        separates old from new in principle, only in rate.
      - Mutations, 3 runs each, old spec against new, all files `cmp`
        identical after: `foldFilling` stepping a rejected state: old
        3/3 (8, 17, 8 tests), new 3/3 (35, 14, 30); `latestWithin`
        keeping the earliest complete state: old 3/3 (30, 18, 20), new
        3/3 (37, 17, 52). Finding: the new spec takes about 1.5–3× as
        many tests to catch these; not tuned.
      - Metatheory: `lem:scan-pieces`'s record describes machines over
        `Int`, standing for every converging machine
        (`cor:fold-filling-one-state-type`), and gains the 4% cover.
      - `/verify`: stack 340/0 (57.3 s), cabal 340/0 (59.0 s, no
        warnings), wasm 340/0 PASS (227.0 s), side by side;
        `make metatheory` exit 0, same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change).
    - [x] **P1.17b5 The matcher views in `genWithViews`** (added
      2026-12-24, your call, from P1.17b2's finding): `genWithViews`
      (`test/Test/Helpers.hs`, used by `NormalFormSpec`, cited in
      `lem:reachable`'s record) matches one cut fed whole, and reads
      every hole with one of three `FoldChoice` folds. Widen it to
      pieces and any fold (`RandomFold`, as `genMatch` does), keeping
      its covers; update `lem:reachable`'s record. If no other user of
      `FoldChoice` is left, it and `foldOf` go.
      - Done 2026-12-24 (reviewed). Approved plan:
        `~/.claude/plans/jaunty-booping-piglet.md`.
      - Decision (your choice): `RandomChunksFold`, not `RandomFold`.
        `RandomFold` sees only the whole text read, so it can't tell
        `"ab"` from `"a"` then `"b"`; `RandomChunksFold` stands for
        every fold.
      - Decision (your choice): one shared record, `MatchRun` (schema,
        input source, pieces, folds, finished), drawn by `genMatchRun`
        and run by `matchRunResult`, in `Test.Helpers`. `MatchCase` is
        `MatchRun` plus source, forbidden characters and timing;
        `MatchedView` is `MatchRun` plus result and view kind. This
        avoided a second copy of the five fields.
      - Decision (your choice): `genMatch` widened to `RandomChunksFold`
        too; `conj:match-views`'s record says so. Its two properties
        pass, covers unchanged (random fold 40.1%, min 19).
      - The input widened too (general-claims): a random-filled
        rendering prefix then any text, or any text, as `genMatch`'s.
        The ambiguous-first-hole filter (your call, 2026-12-18) stays.
      - Moved from `HExpSpec` to `Test.Helpers`: `feedPieces`,
        `feedAll`, `delimitedFolds`, `genReachableRendering`,
        `holeChoiceTables`, `MatchInputSource`; and, beyond the plan,
        the chain `delimitedFolds` needs: `delimiters`, `schemaPieces`,
        `Kind`, `kindOf` (one-letter names renamed, constructors
        documented). `delimitedOrRandom` now takes built folds (callers
        write `fmap randomFoldOf <$> folds`); `describeRandomFold` is
        `Maybe randomFold -> String`. `unequalPieces` moved to
        `Test.QuickCheckHelpers`. `FoldChoice`, `foldOf` and
        `matchedFold` are gone.
      - `NormalFormSpec`: new covers, measured → minimum: 3+ pieces
        43.3% → 21, unequal pieces 40.1% → 20, a random fold 21.0% →
        10, any text 13.4% → 6. Old covers still far above (prefix
        view with an empty hole 8.2%, min 3; ended early 7.3%, min 3).
        Failing cases show the fold table (`viewOriginTables`).
      - `Stats.hs`: folds, pieces and input lines. Outcomes 22.5%
        partial, 9.9% done, 67.5% failed (was 23/10/67).
      - Mutations, 3 runs each, files `cmp` identical after: a done
        result fed a later piece gains an index its structure lacks
        (3/3); a hole read on a later piece also marked empty (3/3);
        generator one piece only, delimited folds only, input from the
        rendering only (3/3 each, by coverage). Neither library
        mutation is reachable by the old one-piece generator. No
        mutation separates chunk-dependent folds: the claim holds for
        every fold.
      - Finding, for you to place: `RejectingCase`, `AmbiguousCase` and
        the renaming case in `HExpSpec` still draw `RandomFold`, a
        sub-family of every fold.
      - `/verify`: stack 340/0 (65.9 s), cabal 340/0 (49.3 s, no
        warnings), wasm 340/0 PASS (148.2 s), side by side;
        `make metatheory` exit 0, same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change).
  - [x] **P1.17c Expression properties** (`HExpSpec`; done 2026-12-24):
    - E1 `forAllPairs`, `prop_pluggedCommit`, `prop_decomposeKinds` use
      `genSomePluggedHExp`; E2 the fill/empty laws,
      `prop_matchKindsDisjoint`, `prop_repeatedOracle` use `genHExp` →
      `genReachable`, or a hypothesis with a counterexample.
      `prop_matchKindsDisjoint` also cuts its input into equal chunks
      and reads every hole with `textFold`: widen it to any split
      (`genNonEmptySplits`) and any fold too (added 2026-12-24, your
      call, from P1.17b's split).
    - E3 `prop_pluggedCommit`'s index from the holes or 0..3 → also any
      index.
    - E4 hard ranges in the public generators
      (`quickcheck/Test/QuickCheck/HExp.hs`): you decide, since users'
      tests change.
    - Check whether another `TextLike` instance ships; if one does,
      test at it too.
    - E5 (added 2026-12-24, your call, from P1.17b5's finding)
      `RejectingCase`, `AmbiguousCase` and the renaming case draw
      `RandomFold`, whose outputs see only the whole text read → any
      fold (`RandomChunksFold`, as `MatchRun` does), with each record in
      the metatheory updated.
    - Done 2026-12-24 (reviewed). One task, not split (your call), in
      five parts c1–c5; approved plan
      `~/.claude/plans/noble-orbiting-coral.md`, rechecked for
      duplication at your request before approval.
      - c1 (E4, your call through the plan): one index generator,
        `genHoleIndex` (exported; was `genReachable`'s local `index`),
        used by `genReachable`, `genHExpNat`, NatMapSpec and NatSetSpec;
        `genWordKey` deleted. `genInjectiveRenaming` moved from `HExpSpec`
        to `Test.QuickCheck.HExp` (exported), fresh targets from
        `genHoleIndex`, `nubOrd` (O(m log m)). `genSchema` renames
        `[1 .. n]` with it. `genSmallCount` (1–3 three times in four,
        else up to the size) for pool size and atoms; pool texts short
        three times in four. CHANGELOG: Added (two exports), Changed
        (distributions). New `GeneratorsSpec` covers for both linear
        generators: large index 68.2 → 34, index 0 48.0 → 24, indices
        other than 1..n 82.5 → 41.
      - c2 (E1, E2 laws, E3): `forAllPairs`, `prop_pluggedCommit` (index
        from the holes or `genHoleIndex`), decompose, fill/empty laws,
        `prop_repeatedOracle` over `genReachable`; all held at 10 000
        cases first (ghci), so no hypothesis. `hasPluggedHole` shared in
        `Test.Helpers`, and all five inline copies replaced (your call,
        after review). Covers (2 runs → minimum): shared 44–46 → 22,
        both plugged 25–26 → 12; an index it has 49–55 → 24, fresh 45–51
        → 22, large 22 → 10; plugged hole 47–49 → 23 (fill/empty,
        decompose); holes after the first run 46–49 → 22; repeated
        plugged index 11.5–13 → 6; "has filled holes" 45 → 29 (57–61%
        on `genReachable`).
      - c3: the deletion recommended in the plan failed its check. A
        schema whose first empty hole is ambiguous fails with a prefix
        view holding the filled and plugged holes read before it, and
        `genWithViews` leaves those schemas out (its `readsAHole`
        comment said they "hold no hole"; corrected). So, as the plan's
        fallback said, `prop_matchKindsDisjoint` stays, widened: any
        `genReachable` schema with `genMatchRun`'s input, pieces and
        folds, every result checked. `matchRunFolds` lifted out of
        `matchRunResult`. Covers: ambiguous first empty hole 22–23 →
        11, 3+ pieces 79–81 → 40, random fold 26–27 → 13, any text
        25–28 → 12, matched 20 → 10.
      - c4 (E5): the three cases draw `RandomChunksFold`;
        `rejectingAlways` (any fold) replaces `rejectingFoldOf`. Covers
        "random fold and 2+ pieces": rejecting 47–48 → 23, ambiguous
        69–70 → 34, renaming 78–79 → 38.
      - c5 (`TextLike`): `String` is the one other shipped text type
        the matcher takes. "the text laws hold at Text/String"
        (`prop_textLaws`); `arbitrary :: Gen String` drew no surrogate
        in 10 000, so `genStringWithSurrogates` adds a branch (surrogate
        64–66 → 32, none 34–36 → 17). `isSurrogate` lifted to
        `Test.QuickCheckHelpers`. Metatheory: `conj:string-text-laws`;
        the nine text-type gaps restated (six rest on the conjecture,
        three need no law); the references note on U+FFFD corrected
        (it happens in `toText` at `String`, not in `fromText`).
      - Mutations, 3 runs each, files restored (`filecmp`): `update`
        dropping plugged holes and `repeatedHoles` skipping plugged
        indices (old 0/3, new 3/3); a plugged literal also recorded as
        filled (kinds along the way, old 0/3, new 3/3); key conversion
        dropping the top bit (round trip, new 3/3; old unreachable by
        construction); `TextLike String` dropping its last character
        (new 3/3). Not caught: the matcher joining pieces for a fold, in
        the three c4 properties (new 0/3): their later folds are never
        called, the rejecting fold rejects anything, and the renaming
        property compares one matcher with itself. Old runs for c1, c4,
        c5 were impossible (HEAD's spec doesn't compile against the new
        helpers).
      - Slower suite, measured alone with `--print-slow-items`: HEAD
        59.9 s, this tree 80.4 s; "matching commutes with renaming" 7.0
        → 21.1 s, "every text fed to a fold is a suffix" 2.3 → 9.8 s,
        the linear-schema properties +1–1.5 s each. Attributed, not
        measured apart, to longer pool chunks (c1) and the chunks folds
        (c4). The plan's "chunks folds are cheaper" was wrong: each
        output is a random function of all chunks read, O(n) as before.
      - Also: the NatMap union statistic re-measured, 77% → 78%.
      - `/verify` (after the dedup): stack 342/0 (69.3 s), cabal 342/0
        (66.2 s, no warnings), wasm 342/0 PASS (337.3 s), side by side;
        `make metatheory` exit 0, same 8 overfull boxes; `make rocq`
        skipped (no `rocq/` change); fourmolu, columns, names and plan
        references clean.
  - [x] **P1.17d Support modules:** N1 `genNatPair` uses keys 0..9 →
    `genHoleIndex` (`genWordKey` was replaced by it in P1.17c).
    - Done 2026-12-24 (reviewed). Removed rather than widened (your call,
      through AskUserQuestion; this reopens R1's "fixed and kept"):
      `subset`, `diff` and their generic `filter` are gone from
      `Data.NatMap`, with their 3 properties and 4 unit tests,
      `genNatPair` and `genListPair` (used only there). CHANGELOG:
      Unreleased → Removed, breaking. `CLAUDE.md` examples now name
      `genBiasedTo`. The "Comparison" export heading is now "Folds"
      (`foldrWithKey` only).
    - Findings that led there:
      - Nothing in `src/` used either function.
      - Each is a base idiom: ``all (`elem` ys) xs`` and
        ``filter (`notElem` ys) xs``. base 4.22.0.0 `Data.List` has no
        exact equivalent: `(\\)` removes only first occurrences, and
        `isSubsequenceOf` needs order. `Data.Set`'s versions need `Ord`.
      - `diff` had a trap: its `filter` built results with `pure` and
        `<>`, so `diff (Identity [1]) (Identity [1])` was `Identity []`
        (checked in GHC 9.14.1).
      - The real narrowing of N1 was the pool (at most 10 distinct
        values), not the key range, since both functions see elements
        only through `==`; and only `Word`'s equality was tested. Moot
        now.
      - Verified in ghc-internal 9.1401.0: base's Foldable laws say
        nothing about `elem` or `toList`.
    - `/verify`: stack 335/0 (73.4 s), cabal 335/0 (83.9 s, no
      warnings), wasm 335/0 PASS (288.4 s), side by side; `make
      metatheory` and `make rocq` skipped (no `docs/` or `rocq/`
      change); fourmolu, columns, names and plan references clean.
  - [x] **P1.17e Rocq hypotheses** (e1 to e3 done 2026-12-25;
    reopened 2026-12-25 for e4, your call): try `WellFormed` for `Reachable` in
    `reachable_render_defined`, `reachable_repeatedHoles_compose`,
    `matchIncrementalWith_reachable`; record counterexamples for
    `compose_emptyExp_r`'s `RunsMaximal` and `delimitedFold_lawful`'s
    `KeepsReason`; the same check over the lemmas `Assumptions.v`
    lists. Types need no change: every section is over abstract types.
    Split 2026-12-24 (your call): `Assumptions.v` lists 210 lemmas,
    about 120 with hypotheses.
    - [x] **P1.17e1** the five named lemmas; NatMap, NatSet and HExp
      support; the invariant, normal-form, monoid, hole-kind, hole-query
      and soundness lemmas.
      - Done 2026-12-24 (reviewed). Plan:
        `~/.claude/plans/steady-conjuring-metcalfe.md`.
        - Seven weakenings, in place, under the same names:
          `render_defined` and `repeatedHoles_compose` (`PropsAgree`);
          `allHoles_structure` split into `allHoles_holeIndices`
          (`PropsAgree`) and `allHoles_noDup` (`HPropsOk`);
          `update_fillThenEmpty` and `update_emptyThenRefill`
          (`HPropsOk`); `wellFormed_sound` (`IndicesDefined`);
          `wellFormed_sameIndices` (`RunsMaximal` and `PropsAgree`);
          `wellFormed_agreeing` (`HPropsOk` and `IndicesDefined` of the
          schema).
        - `Reachable.v`: `IndicesDefined`, which also replaces
          `MatcherRoundTrip`'s two `allDefined` copies and
          `normalized_sound`'s inline one (beyond the plan);
          `propsAgree_indicesDefined` (beyond the plan: saves the same
          proof at four callers); four shared counterexample expressions.
        - Eight proved Examples, listed in `Assumptions.v` (now 219
          entries, all closed): `delimitedFold_needs_keepsReason`,
          `render_needs_agreeing_props`,
          `repeatedHoles_compose_needs_agreeing_props`,
          `allHoles_needs_invariants`,
          `update_round_trips_need_consistent_props`,
          `soundness_needs_invariants`, `normalize_needs_consistent_props`,
          `matcher_views_need_wellFormed_schema` (module `ViewExamples`,
          so its name fits 80 columns).
        - Metatheory: a "Hypotheses" paragraph, the "Scope" sentence,
          `IndicesDefined` in `def:invariants`, prose counterexamples in
          each entry, and a gap note on every widened record.
        - Checks: `make rocq` and `make metatheory` pass; the ghci
          cross-check of every Example with a Haskell twin matches;
          Haskell suites skipped (no `.hs` change).
      - Decisions:
        - weakened in place, under the same names;
        - `IndicesDefined` shared with `MatcherRoundTrip`;
        - no new matcher corollary: `matchIncrementalWith_views` and
          `matcherView_wellFormed` already give it, and
          `matchIncrementalWith_reachable` concludes `Reachable`;
        - counterexamples in prose, with proved Examples only where they
          need computing;
        - test gaps recorded, not widened.
      - Surprises: `RenderingAndSchemas.v` must import `String` before
        `List`, or `String.length` shadows `List.length`; `auto` can't
        close a conjunction of seven (depth 5), so the Examples use
        `repeat split`.
    - [x] **P1.17e2** folds and the matcher (`Folds` beyond
      `delimitedFold_lawful`, `MatcherFunction`, `MatcherRejection`,
      `MatcherRoundTrip`, `MatcherFedSuffixes`, `resultsRelate_*`) and
      renaming (`Renaming`, `MatcherRenaming`, `NormalFormRenaming`,
      `MatcherRespectsEquality`, with
      `matchIncrementalWith_respectsEq_firstDelimited`). Starts at
      explain, in plan mode, after P1.17e1.
      - Done 2026-12-24 (reviewed). Plan:
        `~/.claude/plans/snoopy-percolating-waffle.md`. Kept as one task
        (your call), 58 lemmas, about 155 hypotheses.
        - One weakening, in place: `scan_pieces_ended`, `_rejected` and
          `_reading` take `ReadsPiecesAtOnce` (new, beside `ReadsOn`;
          laws 1 and 2) for `Lawful`; `lawful_pieces` keeps its name and
          concludes it. `scan_pieces_ended`'s "not rejected", implied by
          law 5 before, is now needed.
        - Finding fixed: the empty-piece bullets of
          `thm:prefix-partial` and `thm:ambiguous-matcher` said
          `μ_expect`; model and library give `μ_end`. Proved by the
          Example `empty_piece_ends_the_input` (on `repeatedSchemaRead`
          and `expAmbiguousRunRead`; no new expression).
        - Metatheory: new bullets in the round trip, prefix,
          ambiguous, rejected, renaming, renaming-equal and
          respects-equality entries; new lists for
          `cor:delimited-matches` and `lem:lit-pieces`; `lem:scan-pieces`
          restated, with a gap note; a sentence in `lem:fold-map`; the
          "Hypotheses" paragraph names the one hypothesis with no known
          counterexample.
        - Rocq docs: counterexamples on `resultsRelate_*`, the
          `Renaming.v` lemmas, `node_renamed`, `labelTable_*`,
          `firstDelimiter_renamed` and the first-delimited corollary,
          each shared one written once.
        - `Assumptions.v`: 221 entries, all closed (adds the Example and
          `lawful_pieces`).
        - Checks: `make rocq`, `make metatheory`; ghci cross-check of
          every computed case matches; Haskell suites skipped (no `.hs`
          change).
      - Decisions:
        - one task, not split (you);
        - the past-delimiter reason half kept, recorded, P1.17e3 added
          (you);
        - `ReadsPiecesAtOnce` as the three equations, not a
          `foldOutputs` equation: same meaning, fewer proof lines;
        - `renamedProps_changedAt` not made pointwise: internal, every
          caller has `InjectiveOn`, no claim widens;
        - counterexamples in prose, one Example where computing showed
          the prose was wrong; test gap recorded, not widened.
      - Surprise: `injection` simplifies its equations, unfolding
        `fold_left` on a cons, so it can't take the equations apart
        here; destructing a conjunction keeps their form.
    - [x] **P1.17e3 Folds that agree until they end** (added 2026-12-24,
      your call in P1.17e2): matches whose folds differ only once they
      have ended give related results. Drops the past-delimiter half of
      `matchIncrementalWith_respectsEq_firstDelimited`'s shared reasons,
      which has no known counterexample (the delimited fold shows its
      reason only after ending, and `scanFrom` never reads an ended
      fold), and widens `matchIncrementalWith_renamed`'s "folds
      correspond". Needs a walk like `node_renamed`'s over folds related
      until they end. Starts at explain.
      - Done 2026-12-25 (reviewed). Plan:
        `~/.claude/plans/magical-sprouting-alpaca.md`.
        - Folds.v: `FoldsAgreeOnPieces` (a `Fixpoint` over pieces,
          matching on the first fold's rejection and end as `scanFrom`
          does, `foldOutputs` while reading), `FoldsAgreeUntilEnded`,
          `foldsAgreeUntilEnded_refl`, and `readFrom_agreeUntilEnded`
          (any two reasons) in a new section.
        - `resultsRelate_scanFrom` widened in place: two folds from one
          shared text read (`MkHoleProgress`), so no text-read
          hypothesis. The walk in `node_renamed` changed by 2 lines,
          not the ~150 the handoff feared.
        - `matchIncrementalWith_renamed` and `_respectsEq` take folds
          that agree until they end; the corollary takes only shared
          rejections. The metatheory's "Hypotheses" paragraph no longer
          names a hypothesis without a counterexample.
        - Metatheory: the relation as a paragraph of `def:folds`, the
          delimited fold's reason, both entries, their proofs and test
          fields.
        - Tests: `agreeingUntilEnded` (Test.Helpers) reads the second
          side in `prop_matchRenamed` and `prop_equalIsRenaming`;
          `foldEndsBeforeFinish` (exact: marks every end's filling and
          compares) and `failsAtRejection` (lifted from
          `rejectsSomewhere`) give the covers: renaming 12.75% ends,
          50.5% rejects (minimums 6, 25); equality 11.06% (minimum 5).
        - Mutations in `scan` (end read after the empty text, reason
          from the reading, starting fold's rejection): 0/18 caught
          before the widening, all caught after, except the reason one
          by `prop_equalIsRenaming`, whose folds never reject.
        - `/verify`: stack 335/0 (76.9 s), cabal 335/0 (78.7 s), wasm
          335/0 PASS (285.0 s), run at once; `make rocq` 223 closed;
          `make metatheory`; fourmolu, 80 columns, plan references
          clean.
      - Decisions:
        - a `Fixpoint` over pieces, not a `CoInductive`;
        - `resultsRelate_scanFrom` generalised in place;
        - counterexamples in prose, checked in ghci;
        - the first "ends before the finish" measure (done before the
          finish) reached 0.68%: replaced by an exact one, not a lower
          minimum.
      - Finding: `MatcherRoundTrip.v`'s `reachedFold` is also an
        equality of folds and may widen the same way; not a task yet.
    - [x] **P1.17e4 `reachedFold`, folds that agree until they end**
      (added 2026-12-25, your call; the finding from P1.17e3). In
      `MatcherRoundTrip.v`, the hypothesis `reachedFold` asks that each
      empty hole the walk reaches be read by exactly the delimited
      fold (`givenFold hole = holeFold hole`). Like the renaming and
      equality lemmas in P1.17e3, it may need only folds that agree
      until they end (`FoldsAgreeUntilEnded` in `Folds.v`), since the
      walk never reads a fold past its end. Weaken it in place if the
      proof goes through, or record a counterexample to the weaker
      form; update the round trip's metatheory entry, and widen its
      Haskell property's folds to match, as P1.17e3 did (`40f811c`).
      Starts at explain.
      - Done 2026-12-26 (reviewed; nightly green). Plan:
        `~/.claude/plans/fluffy-petting-giraffe.md`.
        - The weaker form holds; no counterexample. All five results
          widen: the round trip and the prefix claim (which took no
          given fold before), the ambiguous and rejected failures, and
          `delimited_matches`.
        - Rocq: `reachedFold` → `reachedFoldsAgree`, `foldsBefore` →
          `foldsAgreeBefore`; new `sameResult_sym` (`MatcherFunction.v`),
          `cutsTo_same`, and the walk's hypothesis `sameKeeps`,
          discharged by the existing `readsAhead_cut`,
          `partialAhead_cut` and `failsAhead_cut`. The step uses
          `resultsRelate_scanFrom eq eq` (`SameResult` is
          `ResultsRelate eq eq`). `MatcherRoundTrip.v` imports
          `MatcherFunctionViews`.
        - Metatheory: stated once in the delimited setting with
          repeats; the ambiguous and rejected statements, one sentence
          in the round trip's proof, the five Rocq and test fields, and
          a corollary counterexample with empty fillings (a fold that
          rejects whatever it reads).
        - Tests: `agreeingUntilEnded` generalized in place to the shape
          both callers used; `agreeingAt` (HExpSpec) merges the two
          `caseFolds` copies; `randomAtLiteralHole` for the covers. The
          five properties read empty holes by agreeing folds and filled
          or plugged ones by any fold. Covers (measured → minimum): fold
          ends before the finish, round trip 90 → 45, prefix 70.7 → 35,
          delimited 88.8 → 44, ambiguous 79.5 → 40, rejecting 65.25 →
          32; random fold at a filled or plugged hole, round trip 89.25
          → 45, prefix 87.8 → 44, delimited 87.8 → 44.
        - Mutations in `scan` (end read after the empty text, the
          starting fold's rejection): HEAD's tests 0/30, widened 30/30.
          Reason from the reading: outside these properties' domain (no
          agreeing fold rejects); one run caught it only through the
          rejected hole's random fold. The two mutations were rewritten
          from P1.17e3's descriptions.
        - Checks: `make rocq` 12.4 s; `make metatheory` exit 0, 16
          overfull boxes; `make t` 367/0 in 566.8 s (439.4 s before,
          +29%, from the doubled fold work; not tuned); fourmolu, 80
          columns, names, plan references clean. Skipped wasm, cabal
          and `make d`.
        - Your calls: the plan rechecked for duplication before
          approval (three transfer lemmas replaced by the cut lemmas;
          `agreeingUntilEnded` generalized, not wrapped).
      - Finding: `thm:fed-suffixes` (`MatcherFedSuffixes.v`) still asks
        for exactly the delimited folds; it may widen the same way. Not
        a task yet. Taken up as P1.17e5.
    - [x] **P1.17e5 `thm:fed-suffixes`, folds that hand back fed
      suffixes** (added 2026-12-26, your call; the finding from P1.17e4).
      Widest form (your call): each empty hole's fold is any fold that,
      whenever it ends after reading on, hands back a suffix of its
      hole's first delimiter, then a suffix of one of the texts it was
      fed; the fresh fold's "not ended" premise goes (the scan feeds
      before it looks). Plan: `~/.claude/plans/cheeky-marinating-squid.md`.
      - Rocq: `HandsBackAfter` restated in place in the shape of
        `FoldsAgreeOnPieces` (`HandsBackOnPieces`, reusing
        `IsPieceSuffix`); `scanFrom_agrees` and `node_agrees` over any
        `givenFolds` with `emptyHandsBack`.
      - Metatheory: `def:fed-suffix-hand-back`; the theorem, its
        counterexamples, proof and record.
      - Tests: `holeDelimiter`, `mapEnds`, `resultsDiffer`,
        `randomAtSomeHole` generalized from existing code (three
        duplicates merged); `HandBackChoice`; the property's folds
        delimited, or re-chosen hand-backs over delimited or random
        folds; three covers; `/mutation-check` in the scan.
      - Done 2026-12-26 (ticked at your request; nightly green:
        `logs/nightly/2026-12-26-2138` on `8f1e84b`).
        - Rocq: as planned. `IsPieceSuffix` and `isPieceSuffix_suffix`
          moved to their own section; new `isPieceSuffix_within`;
          `handsBackAfter_more` inlined into `scanFrom_agrees`;
          `delimitedFold_not_ended` and `pendingInput_no_input` deleted
          (unused); `readFrom_hands_back` takes "delimiter not read so
          far". The walk's `plainFolds` is a `Variable` with
          `emptyHandsBack`.
        - Metatheory: `def:fed-suffix-hand-back`; the theorem, its
          counterexamples, the proof's empty-hole paragraph and the
          record changed in place.
        - Tests: `holeDelimiter` (Helpers; `delimitedFolds`,
          `genFillings`), `mapEnds`, `resultsDiffer`, `randomAtSomeHole`
          (`randomAtLiteralHole`, `randomLater`, `randomEmptyHole`) from
          existing code; `HandBackChoice`; one case field. Weights: 2/3
          delimited, else delimited or random 1:1 (QuickCheck's `Maybe`
          gave the delimited base only a quarter). Covers (measured →
          minimum): random fold at an empty hole 53.7 → 28, at a filled
          or plugged hole 54.8 → 27, random fold ended before it is fed
          20.3 → 10, re-chosen hand-back changes the match 6.4 → 3.
        - Finding from `/mutation-check`, fixed: the first generator
          re-chose fresh ends too, so a scan that goes on from a fold's
          end before feeding it passed (0/3). Fresh ends now keep the
          fold's own hand-back after a random suffix of the delimiter
          (any text, biased to pass the literal), with a cover.
        - Mutations in `scan` (`HExpInternal.hs`): end before feeding,
          HEAD's spec 0/3, widened 3/3 (all `Falsified`); held text
          re-fed, HEAD 3/3, widened 3/3. Files restored and checked
          with `cmp`.
        - Checks: `make rocq` 11.9 s, closed; `make metatheory` exit 0,
          16 overfull boxes, no undefined references; the spec alone
          21–65 s (with rebuilds); fourmolu, 80 columns, names, plan
          references clean. `make t` was running when this was
          committed; the first run died of a SIGBUS after 396 s, with the
          repo volume unmounted, and the rerun on `ee298b5` passed: 367
          examples, 0 failures, 596 s. Skipped wasm (no word-width
          change), cabal and `make d`.
  - [x] **P1.17f Test volume, with time not a budget** (T1 to T10 all done by
    2026-12-26; T7 nightly green: `logs/nightly/2026-12-26-2138` on
    `8f1e84b`):
    - [x] T1 every property runs QuickCheck's default 100 tests → raise
      suite-wide (e.g. 1000) through an hspec `SpecHook` module (check
      that the installed `hspec-discover` supports it; a new test module
      touches `holeyexp.cabal`, so ask). Measure, and raise the
      contract's limit to fit.
      - Done 2026-12-23 (reviewed). `test/SpecHook.hs`: `hook =
        modifyMaxSuccess (max minimumTests)`, `minimumTests = 1000`;
        listed in the test suite's `other-modules` (your OK, through
        the plan). `CLAUDE.md` Layout and Tests say so.
      - Decisions:
        - A floor, not a default (you, through the plan):
          `--qc-max-success` raises the count, never lowers it. Needs
          only `hspec`; hspec-core's `modifyConfig` would let the
          command line lower it and needs `hspec-core` as a direct
          dependency.
        - "Raise the contract's limit" dropped: the watchdog was
          removed on 2026-12-22.
        - Version alignment across the builds is its own task (your
          call), under Tooling.
      - Checked against the versions in use: `SpecHook` in
        hspec-discover 2.11.17 and 2.11.18 (identical sources);
        QuickCheck 2.15.0.1 and 2.18.0.0 share the stopping rule (under
        `checkCoverage`, at least `maxSuccess` tests, coverage checked
        at `maxSuccess` and at 100 × 2^k) and the size cycle (0..99, ten
        times at 1000).
      - Blind-spot mutation, before the hook: `NatSet.fromList` dropping
        every element after the 60th (changes 6 in 1000 cases, measured
        in ghci): `agrees with Data.Set` caught it 1/5 at 100 (that run
        reached 194 tests through `checkCoverage`), 5/5 at 1000.
      - Floor checks: `--qc-max-success=50` ran 1000, `=2000` ran 2000.
      - `/verify`: stack 267/0 (42.5 s; 33.4–61.3 s at 100), cabal
        267/0 (50.3 s, no warnings), wasm 267/0 PASS (195.0 s; 162.9 s
        at 100); no property at 100 tests in any log. Skipped `make
        rocq` and `make metatheory` (no `rocq/` or `docs/` change).
        fourmolu, columns, names, module list, sdist and plan
        references clean.
    - [x] T2 `genFilledInput`'s `suchThatMaybe` falls back to the empty
      filling → cut before the delimiter's first occurrence; never
      fails.
      - Done 2026-12-23 (reviewed). `genEndingBefore :: Text -> Gen Text
        -> Gen Text` in `HExpSpec` is the one cut: `genFillingEndingAt`
        and `genBracketFilling` both draw through it, and
        `genBracketFilling`'s local `cutBeforeClosing` and `closing`
        are gone, along with the `suchThatMaybe` import.
        `prop_cutEndsAtDelimiter`, with `CutCase` and `genCutCase`,
        and four unit tests under "Cutting a filling before its
        delimiter". `lem:cut-before-delimiter` in the metatheory.
      - Decisions:
        - The helper's arguments have different types, so they can't
          be swapped. It stays in `HExpSpec`, since both its users
          are there.
        - The Rocq proof is its own task, P1.24 (your call, through
          the plan).
        - `ax:text-sequences` now covers `breakOn` (text 2.1.3's docs,
          fetched; 2.1.4's source says the same). It covers only a
          pattern that occurs, which is all the lemma needs.
        - "The occurrence runs into the delimiter" was covered too.
          It is the case only the appended delimiter handles.
      - Finding: the fallback almost never fired (1 hole in 12,638;
        `suchThatMaybe` makes n + 1 tries at size n). The cut moves
        every cover of "genFilledInput is non-trivial" by at most a
        point. So T2 makes the generator total and removes the
        duplicate cut; it opens no new cases. Evidence:
        `experiments/filling-cut/`.
      - Covers, at about half of the lowest measured rate:
        - shortens 3.5% (measured 6.9–9.1%);
        - ends in part of the delimiter 25% (52–55%);
        - empty delimiter 2.5% (4.7–5.9%);
        - cut to empty 1.2% (2.1–3.6%);
        - runs into the delimiter 1% (1.7–2.5%).

        The last one makes `checkCoverage` run 3200–6400 tests (56 ms).
      - Mutants, run on copies in GHCi (`HExpSpec` is never mutated),
        3 runs at 1000 tests each:
        - the text cut alone, without the delimiter appended: caught
          3/3;
        - no cut: caught 3/3;
        - no guard for the empty delimiter: caught 3/3;
        - control: passed 3/3.
      - `/verify`:
        - stack 272/0 (80.1 s, beside wasm), cabal 272/0 (48.4 s, no
          warnings), wasm 272/0 PASS (160.0 s);
        - `make metatheory` exit 0, 8 overfull boxes (unchanged);
        - fourmolu, columns, names and plan references clean;
        - `make rocq` skipped (no `rocq/` change).
    - [x] T3 `genWordKey`/`genLargeIndex`: nothing between 9 and the top
      bit → add any `Word` (`genLargeIndex` is public: you decide).
      Since P1.17c the keys come from `genHoleIndex`, so the gap now
      runs from the size (about 99) to the top bit. Proposed 2026-12-24:
      add a branch for any `Word` and one near a random power of two,
      at small weights, with covers and a `wordToKey`-drops-bit-40
      mutation.
      - Done 2026-12-25 (reviewed). Plan:
        `~/.claude/plans/misty-stargazing-turing.md`.
        `genLargeIndex` is `frequency [(2, genNearTopBit), (1,
        genNearPowerOfTwo), (1, choose (minBound, maxBound))]`, with
        `genNearPowerOfTwo` local (2^k ± 2, k below `finiteBitSize`).
        New `prop "genLargeIndex"` (GeneratorsSpec, `largeIndexRegions`):
        near an end 25 (measured 49.7%), lower gap above 100 and below
        the top bit 17 (33.5%), upper gap 7 (13.9%). CHANGELOG and the
        metatheory records (model axiom, plugged-hole part 3,
        `conj:word-keys`) say the keys come from the whole range.
      - Decisions:
        - Widen the public `genLargeIndex` itself (you), not a branch in
          `genHoleIndex` only and not a new export. Both are unreleased.
        - Raise `genLargeIndex`'s weight in `genHoleIndex` from 2 to 4
          (you): at 2, part 3's "a large index" sat at 13% against 10
          and needed 3200 tests to settle; at 4 it measures 19–24% and
          settles at 1000. Top-bit share is back to about 21%.
        - The near-power-of-two branch stays beside the uniform one: a
          uniform `Word` falls below 2^40 with chance 2^-24, so 2^31 and
          2^32 would never be reached.
        - Plan rechecked for duplication (your call): `nearTopBit`'s
          helpers not lifted, no `popCount` cover; the lower-gap cover
          also guards the power-of-two branch.
      - Mutations of `wordToKey` (stack, 3 runs each on "agrees with
        Data.Map" and "agrees with Data.Set"): `word - 1` for words in
        (1000, top bit), and for words more than 2 from the top bit and
        `maxBound`. Before: missed 12/12. After: caught 12/12, all
        falsified within 3–17 tests.
      - `/verify` (weight 4, all three at once): stack 336/0 (74.4 s),
        cabal 336/0 (79.0 s, no warnings), wasm 336/0 PASS (276.8 s);
        `make metatheory` exit 0 (13 overfull boxes, none in the edited
        lines); fourmolu, columns, names and plan references clean;
        `make rocq` skipped (no `rocq/` change).
      - Findings, not tasks yet: `genShortText`'s fixed `choose (0, 3)`
        length (no reason written); "has an index with its top bit set"
        written three times (NatSetSpec, NatMapSpec, GeneratorsSpec).
    - [x] T4 (T4a and T4b+c done) the "however the input is split" claims → also every split of
      short inputs (applied in d3 to `prop_rejectsOnItsStep`). Split
      2026-12-25, before any code (approved plan:
      `~/.claude/plans/silly-hugging-robin.md`), into T4a and one joint
      task for T4b and T4c (your call: one plan for both).
      - [x] T4a the seven matcher properties over non-empty splits
        (`HExpSpec`): `prop_earlyFailure`, `prop_rejectingFold`,
        `prop_literalInPieces`, `prop_ambiguousMatcher`,
        `prop_delimitedMatches`, `prop_roundTrip`, `prop_prefixPartial`.
        - Done 2026-12-25 (reviewed). `forSplitsToCheck` in
          `Test.QuickCheckHelpers` (every split up to the bound, one
          random split beyond; split covers as `Check [[Text]]` through
          `covering`; drawn with `forAllBlind`, a failure shows only its
          split), with `everySplitChecked`, `inThreeOrMorePieces` and
          `inUnequalPieces`. `prop_rejectsOnItsStep` and
          `prop_holeInPieces` moved to it. `genSplitsToCheck` and
          `genForbiddenAndSplit` deleted; `RejectingCase` and
          `AmbiguousCase` lose their pieces (input rebuilt with
          `renderedBefore`). Metatheory: the seven test records.
        - Decisions:
          - Reuse rechecked (you rejected the first draft): one
            combinator on `Check`/`covering`, no new type, no new bound
            constant.
          - Bound: `allSplitsLength` (18) for all seven, each alone
            natively under 30 s (literal about 20 s, 30% of its inputs
            short; the others 2–9 s). Only 18 was timed: all fit, so 14
            and 16 would not have changed the choice.
          - Finding: `forAll (genSplitsToCheck …)` printed every split
            (up to 131,072) on failure; fixed by `forAllBlind`.
          - `prop_holeInPieces`'s covers each recompute `firstScanStop`;
            its time is within the noise of `checkCoverage`'s run length
            (3.9–15.7 s on either tree), so they stay separate checks.
        - Covers ("every split checked", measured → minimum): early
          failure 5.9 → 3, rejecting fold 10.3 → 5, literal 30.0 → 15,
          ambiguous 7.7 → 4, delimited matches 6.6 → 3, round trip 5.9 →
          3, proper prefix 8.5 → 4. Literal "failed at the first piece"
          18.0 → 9 (was 6), "at a later piece" 36.8 → 18 (was 6).
        - Mutations (`lit` in `HExpInternal`, full stack suite, 3 runs;
          before = HEAD exported with `git archive` to the scratchpad):
          - pieces of 1 then 2 characters at a literal's start: caught
            3/3 before too (8 properties): random splits reach local
            patterns.
          - four 2-character pieces from a literal's start: delimited
            matches, round trip, proper prefix 0/3 → 3/3; ambiguous 1/3
            → 3/3; rejecting fold 2/3 → 3/3; literal 3/3 → 3/3; early
            failure 0/3 → 0/3 (it compares two matches that share all
            piece handling, as found in P1.17b1). `cmp` identical.
        - `/verify`, all three at once: stack 350/0 (120.3 s; 85.2 s at
          HEAD), cabal 350/0 (155.8 s; 74.5 s, no warnings), wasm 350/0
          PASS (505.1 s; 282.3 s); `make metatheory` exit 0 (16 overfull
          boxes, as at HEAD); fourmolu, columns, names, imports and plan
          references clean; `make rocq` skipped (no `rocq/` change).
      - [x] T4b+c (done 2026-12-26; one task, one plan in two steps,
        each reviewed; approved plan: `~/.claude/plans/optimized-wondering-elephant.md`;
        you rejected the first draft for duplicated code): the splits
        with empty pieces. Scope as planned:
        - matcher properties over `genSplits`:
          `prop_fedTextsArePieceSuffixes`, `prop_matchRenamed` (about
          70 s already), `prop_equalIsRenaming`; and the `MatchRun`
          users of `genMatchRun` (`prop_matchKindsDisjoint`, the views
          properties through `genMatch`, `NormalFormSpec`'s
          `genWithViews`);
        - the fold laws in `FillingFoldsSpec` (`genFoldInput`,
          `genCutFoldInput`, `genAnyKeepingSource`, `genKeywordInput`);
        - the "3+ pieces" and "unequal pieces" covers left inline there
          move to the shared checks;
        - `forSplitsToCheck`'s random split is fixed to
          `genNonEmptySplits`: generalize it if the decision needs to,
          and move `allSplitsLength` where `FillingFoldsSpec` can use it.
        - [x] Step 1: the shared helpers and the matcher side. Done
          2026-12-25 (reviewed).
          - `Test.QuickCheckHelpers`: `allSplits` (at most one empty
            piece at each boundary: 4·3^(n−1) splits, 2 for the empty
            text), `allSplitsCount`, `allNonEmptySplitsCount`,
            `mostSplitsChecked`, `forDrawnAndListedSplits` (the drawn
            split, then every listed one within the bound; shares the
            private `checkEachSplit` with `forSplitsToCheck`),
            `onSomeSplit`, `withAnEmptyPiece`, `checkOn`.
            `inThreeOrMorePieces`, `inUnequalPieces` and
            `someSplitStops` rebuilt on `onSomeSplit`.
          - Moved to it: fed suffixes, matching commutes with renaming,
            `==` is a renaming (`matchesAlike` only), one kind along the
            way, both views properties (through a shared
            `forMatchCaseSplits`). `NormalFormSpec` keeps one split per
            view; its piece covers go through `checkOn`.
          - `genMatchRun` draws with `genSplits` (was
            `genNonEmptySplits`); `viewMatchFolds` in `Test.Helpers`
            names the folds `genWithViews` matches with.
          - `GeneratorsSpec`: `allSplits` and `allNonEmptySplits` tested
            (count, distinct, join back, form, the drawn split listed).
          - Metatheory: `conj:match-views` widened to any pieces, empty
            ones included; the records of each moved property.
        - Decisions:
          - The listed family: at most one empty piece at each boundary,
            general to both sides; runs of empty pieces stay reachable
            through the drawn split.
          - Bounds count splits, not characters (`Integer`, for 32-bit
            wasm `Int`), so a length bound can't be passed with the
            wrong family: `mostSplitsChecked` 131,072 (18 characters
            non-empty, 10 with empty pieces); `fewerSplitsChecked` 8,192
            (14 or 7) where a property grew more than 30 s at the
            larger bound (one kind along the way, schema view shape,
            renaming, and `prop_holeInPieces`).
          - `endedEarly` (your call: exact predicate): the match is
            replayed on the pieces before the first empty piece,
            unfinished. A non-empty bias in `genMatchRun` was tried
            first and removed.
        - Times, each property alone natively (HEAD → after): one kind
          0.4 → 1.7 s, schema view shape 1.1 → about 10 s, views agree
          1.0 → 4.0 s, fed suffixes 4.7 → 18.9 s, renaming 11.0 → 33.9
          s, `==` 0.9 → 19.5 s, normal form 0.3 → 0.3–0.7 s; the two
          listing tests 2.9 and 2.2 s.
        - Covers (measured → minimum): an empty piece: one kind 82.9 →
          41, views 70.9/75.0 → 35, fed suffixes 30 → 14, renaming 49 →
          24, `==` 22.4 → 11, normal form 37.7 → 19; every split
          checked: one kind 16.2 → 8, views 13.6/18.2 → 6, fed suffixes
          6.5 → 3, renaming 5.4 → 2.5, `==` 4.8 → 2; a fold ended before
          the input did 5.5 (minimum 3, unchanged).
        - Mutations (`HExpInternal`, full stack suite, 3 runs, HEAD
          tree beside the working tree): four 2-character pieces from a
          literal's start, and an empty piece after one character not
          taken as the end of input: no step-1 property catches either,
          before or after (the T4a properties catch both 3/3); a `scan`
          fault joining a 2-character piece to the one before it after
          three in a row in one hole: fed suffixes 0/3 → 1/3 (it needs
          8 characters in one filling; the listing reaches 10). Most
          step-1 properties compare two matches that share the code.
        - `/verify`, all three at once: stack 352/0 (225.0 s; 120.3 s
          before), cabal 352/0 (230.2 s; 155.8 s, no warnings), wasm
          352/0 PASS (704.6 s; 505.1 s); `make metatheory` exit 0 (16
          overfull boxes, as before); fourmolu, columns, names, imports
          and plan references clean; `make rocq` skipped (no `rocq/`
          change).
        - Findings, not fixed: the schema view shape's "partial" (8–9%
          against 6, 16.3% at HEAD) settles at 3,200 tests, since an
          empty piece ends the input and long inputs have only their
          drawn split; the fold triple's swappable texts (added to
          step 2).
        - [x] Step 2: the fold side, in `FillingFoldsSpec`:
          `forFoldSplits`, and the fold laws moved to it `describe`
          block by `describe` block, with their metatheory records.
          Done 2026-12-26 (reviewed). Approved plan, re-planned after
          your rejection for duplication (no `FoldInput` type, one local
          helper); condensed in `~/.claude/plans/fold-splits-step-2b.md`.
          - 2a: fold input is the pair `([Text], Text)` (the pieces, then
            the more text), so the two texts differ in type and can't
            be swapped; the text is `DT.concat` of the pieces. Eight long
            heads bind `text` in `where` instead of in the pattern, to
            avoid re-indenting their bodies (999 → 367 diff lines).
          - 2b: `forFoldSplits` (local to `FillingFoldsSpec`, on
            `forDrawnAndListedSplits`) checks a claim on the drawn split
            and every listed split, each with the same more text, with
            shared checks: 3+ pieces 45, an empty piece 40, every split
            checked 4 (lowest measured 93.2, 79.5, 8.0). Used by
            `prop_foldLaws` (the chunking law per split, the other five
            laws once), `prop_foldsShowAlike` and the parser, rejected,
            numbered-copy and fmap-shown properties. Each property's
            inline "read in pieces", "an empty piece" and "two or more
            pieces" covers removed; `readInPieces`, `readsEmptyPiece`
            deleted. `fewerSplitsChecked` moved to
            `Test.QuickCheckHelpers` (shared with `HExpSpec`).
          - Deviation: spec sites keep `forAllShow … showWithTables`, so
            the once-checked laws keep their tables; a failing split
            shows its own tables, labelled "on this split".
          - Budgets (your call, after the stop-and-ask): 20 properties at
            `fewerSplitsChecked` (each grew more than 30 s at 131,072:
            random lawful 0.4 → 998 s, or/either 1.6 → 431 s, numbered
            copy 1.3 → 681 s, commutes with orFold 0.8 → 415 s); the
            random lawful fold accepted at +33 s once, then +7.9 s. Fold
            module 17 → 256 s natively, no property more than +23 s.
          - Metatheory: one paragraph at the start of the Folds
            subsection (`sec:folds`) says how fold input is read, both
            budgets, the 20 properties at 8,192 and the minimums; 16
            records point to it in place of their own piece rates.
          - Mutations (`foldChunks`, full stack suite, 3 runs, HEAD tree
            beside): two empty chunks in a row dropping the last
            complete point 3/3 → 3/3; an empty chunk after exactly two
            chunks dropping it 3/3 → 3/3; after four single-character
            chunks, the text handed back losing the earliest (a
            blind-spot probe) 3/3 → 3/3. HEAD's random splits with empty
            pieces already reach all three; none shows the listing's
            gain.
          - `/verify`, all three at once: stack 352/0 (467.7 s; 225.0 s
            before), cabal 352/0 (536.5 s; 230.2 s, no warnings), wasm
            352/0 PASS (1928.5 s; 704.6 s); `make metatheory` exit 0 (16
            overfull boxes); fourmolu, columns, names, imports and plan
            references clean; `make rocq` skipped (no `rocq/` change
            since P1.27).
          - Findings, not fixed: properties that never read the pieces
            (the fold laws checked once) still draw them; no mutation
            yet separates the listed splits from the drawn one on the
            fold side.
          - Also (added 2026-12-25, your call; a finding from step 1):
            the fold triple's two texts can be swapped. The fold laws
            take their input as `(Text, [Text], Text)`: a text, the
            same text cut into pieces, and more text to read after it
            (`genFoldInput`, `genCutFoldInput`, `genAnyKeepingSource`,
            `genKeywordInput` and the case generators built on them),
            about 100 times across `FillingFoldsSpec` and
            `Test.Helpers`. A law that reads the text and the more text
            in the wrong order still compiles and checks another claim:
            a trap (`engineering.md`, "No traps"). Make the swap fail
            to compile, for example a record with a named field for
            each part, as `MatchRun` does. It is not in the approved
            plan, so step 2 is re-planned before code. Same domain,
            sizes, covers and 1000-test floor.
    - [x] T5 `/mutation-check`'s 3 runs: noted, unchanged.
    - [x] T6 (added 2026-12-24, from the faster-test-suite task's open
      question) covers that `checkCoverage` settles only past 1000
      tests, because the measured rate sits close to its minimum: orFold
      laws 2.9% against 2.2, the random lawful fold 0.45% against 0.18.
      Make the generator reach those cases more often, with a biased
      branch beside the general case, so they settle sooner. The minimum
      is never lowered, and the domain never narrowed
      (`general-claims.md`). Measure the time before and after.
      Plan: `~/.claude/plans/concurrent-inventing-piglet.md`.
      - Done 2026-12-26 (reviewed; nightly green). Decisions:
        - Cause: `Arbitrary LawfulStop` drew the stop at each text on
          its own (8 : 1 : 1), so each prefix stopped with chance about
          1/5, independently: 21 prefixes reading on is 0.8^21, and a
          moved reason needs a second rejection at the whole text. A mix
          of weights per text keeps one average, so the weight is drawn
          once per fold.
        - `Arbitrary RandomLawfulFold` draws the reading-on weight once
          per fold: 8 half the time, otherwise `atRandomSize getSize`
          (0 up to the size), against 1 for rejecting and 1 for ending.
          `genLawfulStop :: Int -> Gen LawfulStop` replaces
          `instance Arbitrary LawfulStop` (its only use).
          `genRandomFunction` (`Test.QuickCheckHelpers`, via QuickCheck's
          `liftArbitrary`) is new, since `RandomFunction`'s constructor
          is hidden; the `Arbitrary RandomFunction` instance is rebuilt
          on it (the same draw).
        - Six schemes measured (`experiments/stop-weights/`). Your call,
          on a duplication recheck of the first plan: the single weight
          (scheme 6) over three branches with a `StopKind` type
          (scheme 4), which settled orFold a little more often at 1000
          for more code. A product of two drawn weights (scheme 3)
          ruled out: it overflows a 32-bit `Int` past size 2^15.
          QuickCheck 2.15.0.1 and 2.18.0.0 `frequency` accept a 0
          weight (read in both sources).
        - Metatheory: the record of `lem:text-read-folds` describes the
          new draw of τ; no claim or minimum changed.
        - Your call (after the full run): keep the change although
          listFold's later-item cover fell, and add T9 for it.
      - Times (stack, `--times`; before = HEAD `b882f32`): the random
        lawful fold 6400–12800 tests (8.5–17.1 s) → 1000 (1.4–1.7 s);
        orFold and eitherFold 6400–12800 (7.8–15.7 s) → 1000–3200
        (1.1–4.5 s); validateFold laws 3200 → 1000; pairFold laws 26.4 s
        → 17.0–21.5 s; listFold laws 3200 (0.8 s) → 6400–12800
        (1.6–4.2 s); fmap commutes with orFold and with eitherFold
        11.4–11.6 s → 13.9–14.3 s (cost per test, 1000 tests). Full
        suite 366/0: 465.5 s → 452.9 s (one run each, run alone; a run
        beside `make metatheory` took 473.1 s).
      - Covers after (3 runs): lawful fold "stops late" 1.7–2.1%
        (0.18), "a reason other than the first" 6.9–7.9% (2.2); orFold
        "a reason other than its first" 4.2–5.1% (2.2); listFold
        "an item after a separator … changes" 1.28–1.53% (0.85; was
        1.6–2.1%).
      - Mutations (3 runs each, restored): `textReadOutputs`'s reason
        fixed at the first caught 3/3 (0% against 2.2, after 3200
        tests); `firstStopOf` limited to 20 prefixes caught 3/3
        (read-off falsified after 22–36 tests; "stops late" 0% after
        25,600).
      - Checks: build with no GHC warning; fourmolu, 80 columns and
        imports clean; `make metatheory` exit 0 (16 overfull boxes, as
        at HEAD); `make rocq`, cabal and wasm not run (no `rocq/`
        change; no width dependence: weights stay at most the size
        plus 2; the nightly runs cabal and wasm).
    - [x] T7 (added 2026-12-24, from P1.17a4k's open question)
      `genKeepingListCase`'s plain cut branch. A probe found that the
      properties still pass without it (reads on 6.0% against 7.2%),
      since the rejected-item branch also cuts. You chose on 2026-12-24
      to keep it, because it is the only branch with more items after the
      separator. Settle it: keep it as decided, or drop it with a cover
      that keeps "more items after the separator" reached.
      - Done 2026-12-26 (reviewed; nightly green:
        `logs/nightly/2026-12-26-2138` on `8f1e84b`). Plan:
        `~/.claude/plans/t7-plain-cut-branch.md`. Decisions:
        - The reason to keep it didn't hold: the plain fold-input branch
          also reads on past a separator into later items, and so does
          the rejected-item branch's fallback (no rejected item found:
          the cut text keeps its own more text).
        - New cover in `prop_listKeepsFillings`, "a filling, then the
          list reads on past a separator into a later item"
          (`readsPastSeparator`, the name `genListCase` uses for the same
          notion), minimum 0.7. The more text's split and `afterMore` are
          shared `where` bindings now, not computed in each cover.
        - Measured at 10000 tests: the new case 1.57% with the branch,
          1.46% without; every other cover at least 1.5 × its minimum
          without it; so dropped, by the rule approved in the plan. The
          rejected-item cover rose 0.81 → 1.04%; in `make t` the property
          settled at 1600 tests (6400–25600 in the nightly before).
        - Probes on the spec, restored (`cmp`): with branch 1's
          separators removed, the case still came up at 0.90% through
          the fallback; with the fallback's too, `checkCoverage` failed
          (0.00% against 0.7).
        - Haddock and `lem:list-fold-keeps`'s record: two kinds of input,
          the fallback named, the new cover.
        - `make t` 367/0 (542.9 s); `make metatheory` clean, 16 overfull
          boxes; fourmolu, 80 columns, names, plan references clean.
    - [x] T8 (added 2026-12-25, from T3's findings) widen every fixed
      small range in the generators, and share the top-bit test. Plan:
      `~/.claude/plans/tranquil-tinkering-cherny.md`. One task, reviewed
      once (you: no splitting). Steps: `hasTopBitSet` (public, your OK);
      `genTextOver` and `genAlphabetOrAnyText` replace `genShortText`,
      and `prop_literalInPieces` takes any literal; the number and clock
      texts grow with the size; `atRandomSize` (public, your OK) replaces
      the fixed sizes of `genSmallCount`, `genPool`, `genFilling`,
      `genShortPieces` and `PairSmall`. Boundary offsets (±2, ±3) stay,
      with a reason written (you). Baseline, all three at once: stack
      336/0 (73.0 s), cabal 336/0 (93.4 s), wasm 336/0 PASS (321.2 s).
      - Done 2026-12-25 (reviewed). Decisions:
        - Global rule first: `general-claims.md` gains "a bias reweights
          the whole domain; it never shrinks it" (you), after you
          rejected a plan with a `resize 3` short branch.
        - Shared code: `genTextOver`, `genAlphabetOrAnyText` and
          `genBiasedText` (`Test.QuickCheckHelpers`) replace
          `genShortText`, `genShortOrAnyText`, `genDigits` and seven
          inline copies of `listOf (genBiasedTo pool)`; `genFiniteFloat`
          replaces the fixed three-scale `genExponentScale`; `widthChecks`
          and `integerBounds` write the width checks once.
        - `atRandomSize` is log-uniform (the size's binary magnitude
          uniform, then a size within it): a uniform size left
          `genReachable`'s "a chunk of 1-3 characters" at 6.8–17%
          against 20. At size 99, a size of at most 3 has chance 3/8.
        - Pool texts are drawn only by `atRandomSize` (it reaches every
          size), and a chunk is sometimes one pool text.
        - Index pools (`genIndexPool`, `genPooledIndex`): the holes of
          one expression share indices half the time. Without them
          "a plugged index repeats" fell to 4.3% against 6, and the
          equality property's repeated-index cover ran 102,400 tests
          (4.93% against 5); with them 12.3% and 8.88% at 1600.
        - `genHoleIndex`'s small branch, `choose (0, 5)`, missed by the
          first search, now grows with the size.
        - `HExpSpec`'s fillings hold any characters (`xyz` dropped);
          `genLiteralInput` breaks a literal now and then with its own
          character in another case: the caseless mutant was caught
          only 2/3 before (cover 11.0%, minimum 5.5).
        - `charFold` texts draw the fold's own fillings
          (`genCharFoldText`), and keyword input an extended word
          followed by part of its extension (`genOnIntoLonger`): both
          covers fell after the widening (4.3% against 6; 1.5–1.9%
          against 7, now 30.4%).
        - `genNumberText` gains an all-character branch without the
          characters that `read` would accept (`isReadOnly`: spaces,
          parentheses, hex, octal, `Infinity` and `NaN` letters).
        - Mutants substituted: `value >= topBit` doesn't compile (no
          `Ord`), so an off-by-one `|| testBit (n-2)`; an 18-digit block
          is an equivalent mutant, so `blockDigits = 20` (overflow) and
          digits beyond the 57th lost.
        - `conj:top-bit-set` stays a conjecture: the signed bit layout
          is undocumented. A Rocq proof is your open question.
      - Mutations (3 runs each; before = HEAD's full suite): first 6
        literal characters, caseless literal, clock first field at 3
        digits, digits past 57 lost: missed 3/3 before, caught 3/3
        after. 20-digit block, fillings parsed from 3 characters,
        partial pieces up to 2: caught before and after. `genTextOver`
        at 3, `atRandomSize` at 3, three `hasTopBitSet` mutants: caught
        3/3.
      - `/verify`, all three at once: stack 350/0 (67.4 s), cabal 350/0
        (72.2 s, no warnings), wasm 350/0 PASS (310.8 s); `make
        metatheory` exit 0 (16 overfull boxes, as at HEAD); fourmolu,
        columns, imports, names, docs and plan references clean; `make
        rocq` skipped (no `rocq/` change).
      - Watch: `genReachable`'s chunk cover sits at 21–23% against 20,
        as at baseline (22.97%). "matching commutes with renaming"
        takes about 70 s at 1600 tests: larger inputs, not more tests.
    - [x] T9 (added 2026-12-26, your call, from T6's full run) listFold's
      cover "an item after a separator is rejected, and what it shows
      changes after its rejection" fell from 1.6–2.1% to 1.28–1.53%
      (minimum 0.85) once random lawful folds draw their reading-on
      weight per fold, so "listFold over any lawful fold" settles at
      6400–12800 tests (was about 3200). Likely cause: folds of weight 0
      or near it stop in the first item, so later items are reached less
      often. Reach that case more often without lowering the minimum or
      narrowing the domain. Related finding: `PrefixEnd` and
      `MachineStop` also draw their stops per argument (9 : 1).
      Plan: `~/.claude/plans/frolicking-stirring-tide.md`, since
      overwritten by T10's plan; T9's decisions are recorded here.
      - Done 2026-12-26 (reviewed; nightly green). Decisions:
        - Cause, measured (`experiments/list-later-rejection/`): the
          guess was only part of it. Weight 0–1 folds reach the cover
          2.0% of the time against 5.2% at weight 8, but the biggest
          loss (41% of random-fold cases) is an earlier item read
          through whose whole reading at the separator is a reason, so
          the list rejects there. The second is short later items,
          which seldom reject before their own end.
        - `genListCase` draws half its texts as before
          (`genSeparated`), and half as a first item of the fold's own
          texts without the separator, at half the size, searched for
          so that the list reads on past the separator after it, then
          the separator and one last item at the whole size. Only texts
          are searched for, never the fold.
        - Measured and ruled out: reweighting `genSeparated`'s branches
          (1.8–3.0%, up to 6400 tests, and it would change every pair
          and keeping-list case); the searched first item with later
          items as `genSeparated` draws them, or also searched (1.5–2.9%);
          the long last item without the search (worse than before);
          changing the random fold's weight draw (would undo T6).
        - `searchedOrDrawn` moves from `genKeepingPairCase` to
          `Test.QuickCheckHelpers` (two users).
        - Metatheory: the record of the listFold texts describes the
          searched half; no claim or minimum changed.
      - Covers (one `stack test --times` run): later item 4.00%
        (0.85), first item 3.94% (1.5), rejected 22.3% (16; was about
        33%), settled at 1600 tests in 969 ms (T6: 1.6–4.2 s at
        6400–12800). The first-item cover now settles last.
      - Mutation (3 runs each, restored): `endedAtItems` no longer
        reading through a rejected item's fold is caught 3/3 before
        (after 9, 35, 230 tests) and after (19, 21, 47).
      - Checks: suite 366/0 in 433.9 s (was 452.9 s); `make metatheory`
        exit 0 (16 overfull boxes, as before); fourmolu, 80 columns,
        names, docs, plan references clean; cabal, wasm and `make rocq`
        not run (no width dependence, no `rocq/` change).
    - [x] T10 (added 2026-12-26, your call, from T9's review) one
      predicate for "a fold has rejected or ended", which was written
      out inline 11 times in `FillingFoldsSpec` and once in `listFold`.
      Plan: `~/.claude/plans/frolicking-stirring-tide.md`.
      - Done 2026-12-26 (reviewed; nightly green). Decisions:
        - Your call: export it, and use it in the library too. Name
          `fillingStopped` (beside the fields `fillingSoFar`,
          `fillingRejected`, `fillingEnded`), over `fillingReadsOn`;
          defined beside `runFold` in `HExpInternal`, exported from
          `Data.HoleyExp.HExp` after `fillingEnded`; CHANGELOG bullet
          under Unreleased.
        - `listFold`'s local `isStopped` deleted. Left inline, since they
          check something else: `prop_listFoldLaws`'s `isStopped`
          (stopped before its text's end), `endIsFinal`, `notBoth`, the
          one-field checks, the matcher's `case` in `HExpInternal`, and
          the experiment scripts.
        - New property "holds exactly when a fold has rejected or ended,
          for any fold" (`genAnyFoldCase`, `anyCaseTables`, both new):
          the fields read by a `case` as oracle, before any text and
          after each piece. Covers of the four cases, at about half the
          measured rates: rejected only 12 (22.7–26.3%), ended only 13
          (26.6–27.1%), both 18 (36.9–39.2%), neither 5 (9.7–11.3%).
      - Mutation (restored): `fillingStopped` ignoring `fillingEnded` is
        caught 3/3 by the new property (after 1–2 tests); the whole
        suite on it fails 25 specs (the listFold and pairFold laws, the
        keeping properties among them).
      - Checks: suite 367/0 in 439.4 s; `make d` 100% documented in
        every module; fourmolu, 80 columns, names, plan references clean;
        cabal, wasm, `make metatheory` and `make rocq` not run (no width
        dependence; no `docs/` or `rocq/` change in this task).
- [x] **P1.18 The tests' prefix fold is lawful, in Rocq** (~150–250, a
  guess). Added 2026-12-19, at your request, from P1.10e1's notes.
  `lem:prefix-fold-lawful` is proved on paper only; model
  `firstPrefixFold` (`Test.Helpers`: ends at the shortest prefix a test
  accepts, the empty one included) in `Folds.v` beside
  `delimitedFold`, and prove it lawful beside `delimitedFold_lawful`,
  for any test. Then list it in `rocq/Assumptions.v` and move the
  metatheory's entry to "proved in Rocq". Independent of P1.10e.
  - Done 2026-12-23 (reviewed). Decisions:
    - A faithful translation, not a state model: `prefixReadOn` is the
      tests' `readOn` with `readMore` inline as its `foldMore`, and
      `find … (seq 1 (length moreText))` for the Haskell search, so the
      proof covers the code the tests run, each new prefix tested once.
    - `firstPrefixFold_lawful` has no hypotheses: any `Character` type,
      any test. Specification: `shortestAccepted` (the length of π_p)
      and `prefixOutputs`; lemmas `shortestAccepted_found`, `_split`,
      `_extends`, `_after_none`, `_self`, `prefixReadOn_reached`,
      `firstPrefixFold_reached`.
    - Stdlib 9.3.0 has no `find_map` and no `find_ext_in`: added the
      generic `find_ext_in` and `find_seq_shift` beside
      `find_app_found`. The proof section sits after
      `End ForbiddenRejection.`, since it uses `find_app_found` and
      `find_app_none`.
    - Three worked examples in `FoldExamples` (accept-every-text,
      two-character prefix, ending at a piece's end), each evaluated in
      GHCi against `firstPrefixFold` with the same value.
    - Metatheory: the record is now "proved in Rocq"; the fold
      translation table gains `firstPrefixFold` and `shortestAccepted`
      rows; the examples record and summary row are updated.
    Checks: `make rocq` exit 0, 201 closed (200 + 1); the 200 earlier
    statements identical (`Check` of each, diffed); `make metatheory`
    exit 0, no warning or undefined reference, the same 8 overfull boxes
    (also a forced `latexmk -g` rebuild); no new line over 80 columns;
    plan-reference hook and grep clean. Stack, cabal and wasm runs
    skipped: no `.hs` or build file changed.
    Size: `Folds.v` +364/−6, against ~150–250; TeX +22/−7.
- [x] **P1.19 `ambiguousHoles` skips later occurrences of a repeated empty
  index?** Added 2026-12-22, at your request, from P1.10e4a's review.
  With a repeated empty index, `ambiguousHoles` reports more than the
  matcher fails on, never less (no missed holes: `cor:delimited-matches`;
  the converse reasoned from the model, not proved). Two kinds of false
  report:
  - `empty 1 +> "-" +> empty 2 +> "-" +> empty 1 +> empty 3` gives `[1]`
    for the *second* occurrence of 1, which the matcher always reads as a
    literal, so it can never fail there; and the bare index reads as if
    hole 1 were ambiguous. Fixable: skip later occurrences.
  - `empty 1 +> "a" +> empty 2 +> empty 1` gives `[2]`; whether 2 is
    ambiguous depends on hole 1's filling at match time. Not fixable from
    the schema alone; reporting it is the safe answer.

  Changing the result of a public function needs a CHANGELOG entry, a
  PVP bump and a property. Decide after P1.10e4, which proves only the
  case with no repeated empty index and doesn't depend on it. P1.10e4 is
  done, so this can be decided now.
  - Done 2026-12-23 (reviewed). Decision: **keep `ambiguousHoles` as it
    is, and document why**, at your choice (option 1 of 3; you confirmed
    the examples are expected, since `==` works on normal forms and the
    matcher on the schema as written). Findings that decided it, both
    measured in GHCi:
    - the later-occurrence report keeps `thm:respects-eq` true:
      `$1()-$1()$3()` lists `[1]`, is `==` to `$1()-$1()`, and on
      `x-xyz` the first is done with `3=yz`, the second with `yz` left
      over; skipping later occurrences would make the theorem false;
    - skipping would break `lem:normalize-ambiguity`:
      `empty 2 +> empty 1 +> "a" +> empty 1 +> filled 5 "" +> empty 3`
      lists `[2,1]`, `normalize` of it `[1]`; skipping gives `[2]` and
      `[1]`.
    Changes: the Haddock of `ambiguousHoles` and its Rocq mirror say
    what the list is; Rocq examples `later_repeat_equal` and
    `later_repeat_matches_differently`; unit test "a later empty index
    is ambiguous for =="; metatheory design fact `fact:ambiguous-lists`,
    an example in `thm:respects-eq`'s note, a summary row; the
    Unreleased CHANGELOG entry extended. No behaviour change, no PVP
    bump. "Never fewer holes than the matcher fails at" is not claimed:
    unproved.
    Mutation (the rejected fix): the new unit test caught it 3/3 and
    `prop_equalIsRenaming` 3/3; "normalize resolves ambiguity and adds
    none" missed it 3/3: `genReachable` rarely makes a first occurrence
    that `normalize` merges away followed by a later one without a
    delimiter. Follow-up: P1.23.
    Checks: stack 267/0 (61.3 s), cabal 267/0 (67.3 s), wasm 267/0 PASS
    (234.4 s); `make rocq` exit 0, 201 closed; `make metatheory` exit 0,
    the same 8 overfull boxes; `make d` no warning; fourmolu, 80
    columns, naming check, plan-reference hook and grep clean.
- [x] **P1.20 A public `normalize`.** Done 2026-12-22: every part
  below is done and reviewed. Added 2026-12-22, your decision on
  P1.10e4c2b's review (option C). `normalize :: HExp text filling ->
  HExp text filling` merges each stretch of consecutive empty holes in a
  run into its first, keeping the original indices, so a caller can
  match `normalize expSchema` and have such a stretch read as one hole.
  The matcher stays structural. Additive (PVP minor). Needs its own
  plan: types, properties (`normalize e == e`, idempotent, the
  normal-form invariants, no two adjacent empty holes in a run), a
  metatheory claim, the CHANGELOG, and whether to prove it in Rocq here
  or later.
  Split in two. Choice 1 (you, 2026-12-22): A, `normalForm` defined by
  `normalize`, so the merge rule exists once.
  - [x] **P1.20a The function and its tests.** Approved plan
    `~/.claude/plans/shiny-wiggling-shamir.md`. Done 2026-12-22
    (reviewed, `970ec98`). Notes and decisions:
    - `normalize` drops each empty hole right after an empty hole it
      kept (`keepAfter`), and filters the empty set to the indices that
      still occur. `normalForm` is the renumbered view of `normalize e`;
      its `merge`, `mergedRun` and `index` are deleted.
    - Finding (mutation check): under Choice A, `==` rests on
      `normalize`, so `normalize e == e` holds for any merge applied
      consistently. A merge that also dropped an empty hole after a
      filled one passed every property and the whole suite (264
      examples), and would have changed `==`. Added (beyond the plan)
      "normalize drops exactly the empty holes after an empty hole",
      against `markedOccurrences` (new in `Test.Helpers`;
      `hasEmptyRun` now built on it).
    - Planned mutation "compare with the previous hole, not the kept
      one" is equivalent to the code (a dropped hole is empty, like the
      kept one); replaced by a real pairs-only merge. Results: pairs
      only, dropped index left in the empty set, empty merged into a
      filled hole: each caught 3/3.
    - Cost, corrected: `==` pays an extra O(n), not O(k): `normalize`
      builds a set of every remaining index. Still O(n log n).
    - Covers measured: 28–35% of `genReachable` has an empty run, so no
      biased branch; minimums 14% and 36%.
    - Metatheory: `def:normal-form` restated (`nf = view ∘ normalize`,
      the old form kept as the inline normal form `nfin`, which the Rocq
      model computes); `conj:normalize` parts 1–6, placed after
      `lem:merge`; part 1 from part 2 on paper. `thm:soundness`,
      `thm:monoid-laws`, `lem:well-formed-sound` and `lem:nf-kinds`
      rest on part 6 (`nf = nfin`) until P1.20b.
    - `/verify`: stack 265/0 (47.9 s), cabal 265/0 (72.1 s, no
      warnings), wasm 265/0 PASS (144.1 s), metatheory exit 0, rocq
      skipped (no `rocq/` file changed), format, columns and plan
      references clean.
  - [x] **P1.20b The Rocq model and proof.** Model `normalize` in Rocq;
    redefine the model's `normalForm` by it, with a lemma that it
    unfolds as the inline form did, so that `normalForm_ext`, soundness
    and the monoid laws still go through; prove `conj:normalize`
    (part 6 at least: `nf = nfin`; the other parts as they come).
    Rename the local `normalize` variable in `Soundness.v` to avoid the
    clash. List the new lemmas in `rocq/Assumptions.v`, and move the
    metatheory's records (`conj:normalize`, and the "rests on" of the
    four results above) to match. Needs its own plan.
    Split in three (you, 2026-12-22). Choice 1 (you): A, keep the old
    form as `normalFormInline` and prove `normalForm_inline`, so the
    existing proofs change by one line each.
    - [x] **P1.20b1 The model, `nf = nfin`, no adjacent empty holes.**
      Approved plan `~/.claude/plans/jaunty-beaming-melody.md`. Done
      2026-12-22 (reviewed, `886af9c`). Notes and decisions:
      - `HExp.v`: `isEmptyHole`, `keepAfter`, `mergeRun`, `mergeFrom`,
        `normalize` (the library's locals, at the top level with the
        props as an argument); the old body renamed `normalFormInline`;
        the new `normalForm` is the library's `viewFrom`. Example
        `normalize_merges_a_stretch`, replayed in ghci (same structure,
        empty set `[1,2]`).
      - New `Normalize.v` (before `Soundness.v`): `normalForm_inline`
        for every expression, no hypothesis, via `keepAfter_indices`,
        `keepAfter_kinds`, `mergeRun_indices`, `mergeRun_kinds`,
        `holeRuns_mergeFrom`, `normalize_kinds`.
      - `Soundness.v`: section variable renamed `structureNormalForm`;
        new `normalize_noAdjacentEmpty`. `normalForm_ext` and
        `wellFormed_sound` start with `rewrite normalForm_inline`.
      - Metatheory: old parts 6 and 4 of `conj:normalize` moved into
        `lem:normalize-inline` (proved in Rocq, proof on paper), placed
        after `lem:merge`; `conj:normalize` keeps parts 1–4 (equal,
        idempotent, keeps `WellFormed`, ambiguity). Soundness, monoid
        laws, `lem:well-formed-sound`, `lem:nf-kinds` rest on the lemma.
      - Proof pitfalls: `generalize dependent` on a record term fails
        with "No product"; use `set` and restate the hypothesis for the
        set variable (by conversion, after undoing any `rewrite` inside
        the record), then `clearbody`.
      - Size: ~390 Rocq lines (`Normalize.v` 211), over the 250–300
        guess, under the 450 stop line.
      - `make rocq` exit 0, 163 closed; `make metatheory` exit 0; stack,
        cabal and wasm skipped (no `.hs` file changed).
    - [x] **P1.20b2 Idempotence, equality, invariants.** Prove
      `conj:normalize` parts 2 (idempotent: `merge` is the identity on a
      list with no adjacent empty holes; filtering the empty set twice is
      filtering once, by `NatSet.extensionality`), 1 (from 2, as on
      paper) and 3 (`normalize` keeps `WellFormed`). Done 2026-12-22
      (reviewed; committed with b3). Notes and decisions:
      - New `NormalizeLaws.v` (after `Soundness.v`):
        `normalize_idempotent` and `normalize_equal`, for every
        expression; idempotence reuses `normalize_noAdjacentEmpty`
        (merging a run with no adjacent empty holes changes nothing).
      - Choice 1 (you): A, one invariant at a time:
        `normalize_runsMaximal`, `normalize_hPropsOk`,
        `normalize_propsAgree` (needs `HPropsOk`: an index both empty
        and filled, right after an empty hole, is dropped but still
        defined), and `normalize_wellFormed`.
      - Metatheory: `lem:normalize-laws` (proved in Rocq, proofs on
        paper, a counterexample per hypothesis); `conj:normalize` kept
        only the ambiguity claim.
      - Pitfall: `isDefined` is `(empty || filled) || plugged`, left
        associated; split hypotheses with `orb_prop` rather than
        rewriting.
      - Size: 324 Rocq lines, over the ~250 guess, under 400.
      - `make rocq` exit 0, 169 closed; `make metatheory` exit 0.
    - [x] **P1.20b3 Ambiguity.** Part 4 of `conj:normalize`
      (`ambiguous (normalize e)` is a subsequence of `ambiguous e`).
      Decision (you, 2026-12-22): prove it, in the same commit as b2.
      Done 2026-12-22 (reviewed). Notes:
      - New `NormalizeAmbiguity.v` (last in `_RocqProject`, to reuse
        `ambiguousInRun`, `ambiguousFrom`, `ambiguousHoles_from`,
        `isAmbiguousAt`, `delimiter_cons`, `caseHole_kind` from
        `MatcherRoundTrip.v`): `normalize_ambiguousHoles` for every
        expression, via `delimiter_normalized_none` and
        `ambiguous_normalized_subsequence`. Defines `Subsequence` (the
        Stdlib has no sublist relation). Example
        `normalize_resolves_an_ambiguous_hole`.
      - Metatheory: `conj:normalize` became `lem:normalize-ambiguity`,
        proved in Rocq, with the scan argument on paper. No claim about
        `normalize` is left open.
      - Pitfall: numerals in a file without `NArith` are `nat`; import
        it and write `0%N`, or open `N_scope` for examples.
      - Size: 290 Rocq lines, over the 150–220 guess, under 350.
      - `make rocq` exit 0, 170 closed; `make metatheory` exit 0; stack,
        cabal and wasm skipped (no `.hs` file changed).
- [x] **P1.21 `prop_matchRenamed` draws undefined indices** (~60
  Haskell, ~10 TeX). Added 2026-12-22, at your request, from P1.10f2b's
  replan. `prop_matchRenamed` never draws a schema with an index that the
  structure has and the props don't define, so its matches never fail
  with "undefined hole index". The Rocq theorem that matching commutes
  with renaming (P1.10f2b2) covers that case (`UndefinedHole`, renamed),
  so the test's domain is narrower than its lemma's. The public API can't
  build such a schema, but `HExpInternalSpec` imports the internals and
  can (the `HExp` constructor with props missing an index), so
  `general-claims.md`'s "the generator can't reach it" doesn't apply.
  - A biased branch of `genSchemaRendering` (or of the property's own
    generator) that drops one index's kind from the props, beside the
    three sources; a cover for it, measured first and set at about half.
  - `renameMessage` in the tests gains the undefined-index form, with its
    documentation updated (it now says the public API builds none).
  - `/mutation-check`: the matcher names the wrong index in the undefined
    message, 3 runs.
  - The metatheory record of the renaming claim lists the new branch and
    cover, and drops the gap if it names one.
  - Widened 2026-12-23 (P1.10f2b2): the record names a second gap, props
    that give an index two kinds, which the proof covers too. A second
    biased branch that gives one index a second kind in the props (the
    internals can build it), with its own cover; check what the renamed
    side's props must then be for `IsRenaming` to hold.
  Needs its own plan; independent of P1.10f2b2, but its test record
  changes there too, so do it after.
  Done 2026-12-23. Decisions:
  - Found when planning: `HExpInternalSpec` imports only the public API
    (the note above was wrong), and its `rename` rebuilds through the
    public operations, turning an undefined hole into `mempty` and losing
    a second kind. So both changes are built in `Test.Helpers`.
  - `Test.Helpers`: `renameIndices` renames the structure and every key
    of the props exactly (the Rocq `IsRenaming`); `KindChange` (a sum
    type: `Undefine`, `AlsoEmpty`, `AlsoFilled`, `AlsoPlugged`) and
    `changeKind`. The specs' `rename` stays for the tests whose maps
    merge indices.
  - `prop_matchRenamed`: half the schemas get one hole of the structure
    left undefined or given a kind it lacks (the property's own
    generator, not `genSchemaRendering`, which three other properties
    share). The renaming and the hole come from the structure's indices
    (`nub (occurrences …)`), since `allHoles` reads the props. The
    renamed side and the view comparison use `renameIndices`.
    `undefinedMsg` added; `renameMessage` renames it.
  - The renamed props: every key renamed, so each renamed index keeps
    the original's kinds, both of them when there are two.
  - Covers, measured over 3 runs (17.5/17.1/15.2% undefined, 27.6/29.4/
    31.1% two kinds, 4.1/3.5/3.8% failing at the undefined hole): set at
    8, 14 and 2. "The match is done" fell to 8–9.4%, still above its 5.
  - The metatheory record lists the changed half, the exact renaming and
    the new covers; its two gaps are gone.
  Checks: `/mutation-check`, both caught 3 of 3 and the file restored
  (`cmp`): the undefined message naming `hole + 1`, and `caseHole`
  checking filled before empty for an even index. The second is
  invisible without two kinds, since one kind matches one pattern.
  `/verify`: stack 266 examples, 0 failures, 74.8 s; cabal 266, 0, 46.9
  s, no warnings; wasm 266, 0, PASS, 180.4 s; `make metatheory` exit 0,
  no warning, the same 8 overfull boxes; Rocq skipped (no `rocq/`
  change); fourmolu, 80 columns, naming check, plan-reference hook and
  grep clean; no new module. Size: `Test.Helpers` +98, the spec
  +103/−15, TeX +17/−13.
- [x] **P1.22 Rename `HExpInternalSpec` to `HExpSpec`** (~45 lines
  touched, no logic). Added 2026-12-23, at your request, from P1.21's
  finding. Since `ff92371` the spec imports only the public API, so
  "Internal" in its name is wrong, and it misled P1.21's note. Its
  subject is `Data.HoleyExp.HExp`, as `TextSpec`'s is
  `Data.HoleyExp.Text`. There is no `HExpSpec` to merge it into. The
  references: 1 in `holeyexp.cabal` (the test suite's `other-modules`,
  asked for in its plan), 2 in the module's header, 34 in the
  metatheory's test records, 6 in `experiments/` READMEs. hspec's
  top-level group becomes `Data.HoleyExp.HExp`; `-m` filters on
  property names are unchanged. Its own plan.
  Done 2026-12-23. Decisions:
  - `git mv` to `test/Data/HoleyExp/HExpSpec.hs`; its header and
    `module` line, the cabal `other-modules` entry and the 34
    metatheory references renamed. No line needed rewrapping.
  - Correction to the count above: the 6 `experiments/` hits are 2
    lines, in two recorded logs of `wasm32-number-folds` (compiler
    output), not READMEs. Left as they are: they record what ran then.
  - The plan's done notes keep the old name; the open tasks P1.17b and
    P1.17c now name `HExpSpec` (your call, after review).
  Checks: `git grep HExpInternalSpec` finds only the two logs and this
  plan. `/verify`: stack 266 examples, 0 failures, 76.6 s, group
  `Data.HoleyExp.HExp`; cabal 266, 0, 60.1 s, no code warning; wasm 266,
  0, PASS, 245.1 s; `make metatheory` exit 0, no warning, the same 8
  overfull boxes; Rocq skipped (no `rocq/` change); fourmolu and 80
  columns clean; plan-reference hook and grep clean.
- [x] **P1.23 "normalize resolves ambiguity and adds none" misses a
  repeated empty index.** Added 2026-12-23, at your request, from
  P1.19's mutation check. Making `ambiguousHoles` skip later
  occurrences of a repeated empty index breaks `lem:normalize-ambiguity`
  (`empty 2 +> empty 1 +> "a" +> empty 1 +> filled 5 "" +> empty 3`),
  but the property over `genReachable` passed 3/3: the generator rarely
  makes a first occurrence that `normalize` merges away, followed by a
  later occurrence of that index with no delimiter. Widen the
  property's domain so that it reaches the case, with a cover, and show
  the mutation is caught.
  - Done 2026-12-23 (reviewed). Decisions:
    - Measured first (`experiments/normalize-ambiguity-coverage`, 20,000
      samples at sizes 0–99): `genReachable` catches the mutant in 11
      (0.06%). Dropped first occurrences are common (6.5%); the rare
      part is the later occurrence being ambiguous after `normalize`,
      which needs a unit-text hole between it and the next empty hole.
      The guess that `genRepeatedEmpty` would help was wrong (8 caught),
      recorded in the README.
    - A biased branch, local to HExpSpec (one user):
      `genNormalizeAmbiguityInput = frequency [(3, genReachable), (1,
      genDroppedFirstRepeat)]`; the gadget sits between three reachable
      parts at a third of the size, indices from `arbitrary`, the unit
      hole filled or plugged `""`. 2,019 of 20,000 catch the mutant.
    - New cover "a dropped first occurrence is ambiguous after
      normalize": minimum 6, measured 12.4%. The existing "no two empty
      holes adjacent" now measures 55.8% against its minimum 36 (was
      ~71%): kept, as the plan judged; flagged to you as under 2×.
    - Mutation: caught 3/3 (before 0/3), the first after 21 tests.
    - Metatheory: `lem:normalize-ambiguity`'s test record names the
      branch, the new cover and the caught mutant.
    Checks: stack 267/0 (76.4 s, run beside wasm), cabal 267/0 (66.9 s),
    wasm 267/0 PASS (162.9 s); `make metatheory` exit 0, 8 overfull
    boxes; fourmolu, naming, plan-reference hook and grep clean; Rocq
    and `make d` skipped (no `rocq/` or library change).
- [x] **P1.24 A cut filling ends where its delimiter starts, in Rocq.**
  Added 2026-12-23 (your call, through P1.17f T2's plan).
  `lem:cut-before-delimiter` is proved on paper only. For lists `g` and
  a non-empty `d`, let `f` be the part of `g ++ d` before the first
  occurrence of `d`. Then `f` is a prefix of `g`, and `d` first occurs
  in `f ++ d` at position `length f`. The proof goes beside
  `firstPrefixFold_lawful` in `Folds.v`, or in a module of its own. It
  needs lemmas about the first occurrence of a pattern in a list, which
  Stdlib 9.3.0 may lack. Then list it in `rocq/Assumptions.v`, and move
  the metatheory's entry and table row to "proved in Rocq".
  Independent of P1.17.
  - Done 2026-12-26 (reviewed). Plan:
    `~/.claude/plans/fluttering-bouncing-hickey.md`. Decisions:
    - No new list theory: the existing `breakOn_join`, `breakOn_from`,
      `breakOn_first`, `breakOn_extend` and `isPrefix_by_length` carry
      the proof; Stdlib 9.3.0's `app_inv_tail` closes it.
    - Widened, in place: `delimiterSplit_cut` (`Folds.v`) holds for every
      delimiter, the empty one included, in the split form
      `delimiterSplit d (f ++ d) = (f, d)`, which is the round trip's
      `endsAtDelimiter` hypothesis. The paper lemma drops `d ≠ ⟨⟩` the
      same way; the non-empty delimiter is needed only for the reading
      by positions, and that remark stays. The Haskell property already
      drew the empty delimiter.
    - `isPrefixOf_self` replaces two inline copies of its proof
      (`delimiterSplit_self`, `isPrefix_app_cases`).
    - `make rocq` 15.2 s, all 232 `Print Assumptions` closed;
      `make metatheory` clean, 16 overfull boxes. No Haskell suite: no
      `.hs` change.
    - Offered, not taken: a corollary discharging `endsAtDelimiter` in
      the round trip for cut fillings.
- [x] **P1.25 Folds by the text read, in Rocq.** Done 2026-12-26
  (reviewed). Approved plan `~/.claude/plans/graceful-wishing-hoare.md`.
  Notes and decisions:
  - New module `rocq/theories/TextReadFolds.v` (`HoleyExp.TextReadFolds`,
    one line in `rocq/_RocqProject`, approved with the plan), not
    Folds.v: the keeping and holding families will build on it.
  - `foldByTextRead_lawful`: a fold by its outputs as functions of the
    text read is lawful exactly when they keep laws 3 to 6
    (`LawfulByTextRead`); laws 1 and 2 come free. Part 1 is
    `lawfulFoldOf_lawful`, part 2 `lawfulFold_readOff` (after any
    pieces, every lawful fold; the hypothesis has a counterexample in its
    doc). All three listed in `rocq/Assumptions.v`; `make rocq` 11.5 s,
    235 closed.
  - The shortest stopping prefix is `shortestAccepted` over
    `isStoppingPrefix`, so the prefix fold's lemmas carry the case split.
    Folds.v: the step inside `shortestAccepted_self` became the shared
    `shortestAccepted_firstn`, used by it and the new
    `shortestAccepted_before`.
  - `fillingsOf` keeps each filling with its prefix's length (no
    unreachable "reading is a reason" branch); `positionIn` translates
    the spec's `length (takeWhile (/= target) ...)` (Stdlib 9.3.0 has no
    `takeWhile` or index-of). Positions are `Z`; `Int`'s `mod` by a
    positive count agrees (new reference `ghc-internal-real`, both
    `ghc-internal` versions, fetched by URL, prior logged).
  - Five worked examples, proved by `reflexivity` and checked against the
    tests in GHCi (`experiments/text-read-fold-examples`): all agree. The
    fifth, `stopOfFold` on the delimited fold, was added beyond the plan
    once GHCi could reach the spec's internals.
  - Metatheory: entry and table row "proved in Rocq", resting on
    `ax:text-sequences`; `fact:fold-translation` gains seven rows and four
    shape differences; the keeping and holding records no longer say
    folds by the text read are unmodelled. `make metatheory` exit 0, 16
    overfull boxes as before. No Haskell suite run: no `.hs` change.
  Added 2026-12-23
  (your call, through P1.17a3's split). `lem:text-read-folds` is proved
  on paper only: the fold of a whole reading and a stop, both functions
  of the text read, is lawful; and every lawful fold shows, after every
  text, what the one read off it shows. State it with `Lawful` in
  `HoleyExp.Folds`, list it in `rocq/Assumptions.v`, and move the
  metatheory's entry and table row to "proved in Rocq".
- [x] **P1.26 The views of a match, on paper and in Rocq.** Done
  2026-12-26 (reviewed). Approved plan
  `~/.claude/plans/stateless-whistling-flute.md`. Notes and decisions:
  - Your call: the plan rechecked for duplication before approval. The
    first draft's new "props filled from the start" relation was replaced
    by the existing `fillEmptyHoles` (`MatcherRoundTrip`), imported as
    `MatcherFedSuffixes` does, so no lemma moved.
  - New module `rocq/theories/MatchViews.v` (`HoleyExp.MatchViews`, one
    line in `rocq/_RocqProject`, approved with the plan). Part 1 is
    `matchIncrementalWith_schemaViewFilled` (with the tests'
    `filledByMatch` and their `foldM emptyAgain` as `emptyHolesAgain`),
    part 2 `matchIncrementalWith_viewsAgree`; both from `viewPair_kinds`
    over `kindInvariant_reachable`. No hypothesis on the schema, folds or
    input: kinds are compared by `holeKind`, so the claim holds on schemas
    that are not well formed (widened from `Reachable`; the tests' gap is
    recorded).
  - Beyond the plan: `SchemaPropsFilled` has a "the schema's own props"
    case, since `Filling` may have no value for a `fillingOf` at the
    start; `emptyHolesAgain` is a `Fixpoint` (Stdlib 9.3.0 has no option
    bind: only `RingMicromega.map_option`); `caseHole_emptyBranch` pulled
    out of `matcherView_wellFormed` (`MatcherInvariants`) and shared;
    `allHoles_isDefined` pulled out of `allHoles_holeIndices`
    (`HoleQueries`); `reachedKindsAgree_filledWith` lost a hypothesis
    with no counterexample.
  - Your call, after review: the sentence "on a public schema, part 1
    gives back the schema itself" proved in Rocq too, as
    `matchIncrementalWith_emptiedAgainIsSchema`, from
    `hPropsOk_kinds_equal` (consistent props with the same kinds are
    equal) and `emptyHolesAgain_reachable`.
  - Checks: `make rocq` 12.0 s, 242 closed under the global context;
    `make metatheory` exit 0, 16 overfull boxes as before;
    plan-reference hook clean; 80 columns. No Haskell suite run: no
    `.hs` change, so no nightly needed.
  - Metatheory: `conj:match-views` → `thm:match-views`, stated for any
    schema, proof on paper over two invariants, table row "proved in
    Rocq"; the experiment README `match-views-domain` cites the new label.
  Added
  2026-12-24 (your call, from P1.17b2). `conj:match-views` is a
  conjecture, tested over every reachable schema, every fold and any
  input in pieces. It should follow from `lem:matcher-function-views`
  (proved in Rocq as `matchIncrementalWith_views`) and
  `def:matcher-views`: every schema view is the schema with some empty
  holes made filled (`emptyHole2Filled`), and every prefix-view hole
  takes its kind from props that agree with the schema props. Write the
  proof on paper in the metatheory, then state both parts in
  `HoleyExp.MatcherFunctionViews` (or a module of its own), list them in
  `rocq/Assumptions.v`, and move the entry and its table row to "proved
  in Rocq".
- [x] **P1.27 The top-bit test, in Rocq.** Done 2026-12-25 (reviewed).
  Approved plan `~/.claude/plans/starry-wandering-iverson.md`. Notes and
  decisions:
  - `rocq/theories/TopBit.v`: `topBit_mod` (every integer, width ≥ 1),
    `topBit_unsigned` and `topBit_signed`, stated on Stdlib's
    `Z.testbit`, with no definitions (a `hasTopBitSet` definition would
    only rename it). Each hypothesis has a counterexample in its
    documentation and in the metatheory. Listed in `rocq/Assumptions.v`;
    `make rocq` passes, every lemma closed under the global context.
  - The claim is narrowed to base's fixed-width types (`Int`,
    `Int8`–`Int64`, `Word`, `Word8`–`Word64`): a user's `FiniteBits`
    instance may number its bits the other way round.
  - The step from `Z.testbit` to GHC's `testBit` is the new axiom
    `ax:twos-complement-bits`. `ghc-internal` 9.1003.0 and 9.1401.0
    (`GHC.Internal.Int`, `GHC.Internal.Word`) define every `testBit` as
    `testBitDefault` over primop `and`, and never state two's
    complement; the `ghc-internal-bits` reference is extended, not
    duplicated. No web search; pages fetched by URL.
  - `conj:top-bit-set` is now `lem:top-bit-set`, proved in Rocq, resting
    on the axiom, with a proof on paper; `make metatheory` clean, 16
    overfull boxes as before. No Haskell suite run: no `.hs` change.
  - Finding, not fixed: `hasTopBitSet`'s Haddock in
    `quickcheck/Test/QuickCheck/HExp.hs` claims it for any `FiniteBits`
    type; narrow it after P1.17f T4b+c step 2. Fixed by P1.28.
  Added 2026-12-25 (your call:
  yes to the open question from P1.17f T8). `conj:top-bit-set` is a
  conjecture, covered by the `hasTopBitSet` properties in
  `GeneratorsSpec`: for a fixed-width integral type of n bits,
  `hasTopBitSet v` (`testBit` at `finiteBitSize - 1`) holds exactly
  when `v mod 2^n ≥ 2^(n-1)`; so `v ≥ topBit` for an unsigned type and
  `v < 0` for a signed one.
  - A model in Rocq: the type's values as integers (`Z`) from its
    `minBound` to its `maxBound`, and the bit at offset `i` as
    `Z.testBit`. The proof should follow from Stdlib's `Z.testBit` and
    `Z.mod` lemmas for powers of two; check which Stdlib 9.3.0 has.
  - The step from the model to GHC, that `testBit` on a signed type
    reads its two's-complement bits, is not documented by `Data.Bits`
    (the reason the claim stayed a conjecture). The task decides how to
    carry it: an axiom in the metatheory, as `ax:word-keyed-maps` is,
    since `make rocq` allows no `Axiom` in `rocq/theories`. Check the
    claim against the `base` of both GHCs (9.10.3 and 9.14.1), and the
    wasm32 one, with verified references.
  - Then list the lemma in `rocq/Assumptions.v`, and move the entry and
    its table row to "proved in Rocq", resting on that axiom.
  - Starts at explain. Independent of P1.17.
- [x] **P1.28 Narrow `hasTopBitSet`'s Haddock to base's types.** Done
  2026-12-26 (reviewed). Approved plan
  `~/.claude/plans/glittery-singing-clover.md`. Notes and decisions:
  - `hasTopBitSet`'s Haddock now says what it computes (`testBit` at
    offset `finiteBitSize value - 1`), and that at base's fixed-width
    types (the list of `ax:twos-complement-bits`) it is "at least
    2^(n-1)" for an unsigned type and "negative" for a signed one; another
    `FiniteBits` instance may number its bits the other way round. It
    says 2^(n-1), not `topBit`, so it rests only on `lem:top-bit-set`.
    The CHANGELOG phrase now says "one of base's signed types".
  - Your call: `topBit`'s Haddock, which has the same over-claim, is
    left for P1.29, since its value isn't a metatheory claim yet.
  - Reuse check (your request): no code, types or names added; no
    second top-bit test exists (`Data.NatKey` flips the bit with `xor`,
    never tests it); a helper for the offset `finiteBitSize - 1` was
    considered and not taken (more code than it saves).
  - Fixed at your request, after the checks: the pre-existing haddock
    warning in
    `Test.QuickCheck.HExp` (`genHExp`'s Haddock linked the unexported
    `genIndexPool`) is fixed by describing the pool in words; exporting
    it would change the public API. `make d` now has no warnings.
  - Checks, all three suites at once: stack 352/0 (513.0 s), cabal
    352/0 (480.2 s, no warnings), on the tree before the `genIndexPool`
    comment fix; after it, `cabal build all` and `make d` clean. wasm
    352/0 PASS (2242.4 s, beside the other two for its first ~9 min), on
    the same tree as stack and cabal. fourmolu,
    80 columns, naming and plan-reference checks pass. Metatheory and
    Rocq skipped: no file under `docs/metatheory/` or `rocq/` changed.
- [x] **P1.29 `topBit`'s value, in the metatheory.** Done 2026-12-26
  (reviewed; nightly green). Approved plan
  `~/.claude/plans/woolly-stirring-parnas.md`. Notes and decisions:
  - Carried as a tested conjecture, `conj:top-bit-value`; its Rocq proof
    is P1.30. `lem:top-bit-set` now says "v ≥ 2^(n-1)", so it no longer
    rests on `topBit`'s value; the conjecture gives the corollary
    "hasTopBitSet v iff v ≥ topBit" at a Word type.
  - `topBit`'s Haddock says what it computes, and holds only at base's
    types (pointing to `hasTopBitSet`'s list); a reversed instance gives
    1. CHANGELOG: "`minBound` for one of base's signed types".
  - Reuse check (your request, a second pass): no new type, helper or
    generator. `onlyTopBitSet` moved out of `nearTopBit` to top level
    and is shared; the value check is one `it` in `widthChecks`, so the
    width list stays in one place. The `widthChecks` calls moved to an
    "At each width:" group; test names are unchanged. The four literal
    `topBit` unit tests are replaced by the ten value checks.
  - Widened (general-claims): `widthChecks` now runs at all ten of
    base's fixed-width types (added `Word64`, `Int16`, `Int32`,
    `Int64`); coverage at the new widths is well above every minimum
    (lowest 34.4% against 16%). No minimum changed.
  - Found: `nearTopBit` alone misses `topBit = maxBound` at a signed
    type (it wraps into both windows); its Haddock now says so, and the
    value check closes the gap.
  - Mutation check (value checks only, `-m "topBit at"`): `bit (n - 2)`
    caught 3/3 and `bit 0` caught 3/3, 10 of 10 failing each run; `+ 1`
    didn't compile (`FiniteBits` gives no `Num`), so it proves nothing.
  - Checks: `make t` 366/0 (522.8 s). `make metatheory` clean, no
    undefined references. fourmolu, 80 columns, naming and
    plan-reference checks pass. Skipped: `make rocq` (no `rocq/`
    change), `make wasm` (not wasm work; nightly runs it), `cabal build
    all` (nightly).
  - The task as added, 2026-12-26, from P1.28:
    `topBit` is `bit (finiteBitSize - 1)`; its Haddock claims
    it is `div maxBound 2 + 1` for an unsigned type and `minBound` for a
    signed one, for every `FiniteBits` type. That holds only at base's
    fixed-width types (a reversed instance makes it 1), and the
    metatheory doesn't state it, though `lem:top-bit-set` uses it in its
    "v ≥ topBit = 2^(n-1)" step; `ax:twos-complement-bits` covers
    `testBit`, not `bit`. Only 4 unit tests cover it (`Word8`, `Word16`,
    `Word32`, `Int8`); none at `HoleIndex` or `Int`.
    - Narrow `topBit`'s Haddock, pointing to the type list in
      `hasTopBitSet`'s Haddock rather than repeating it, and the CHANGELOG
      phrase "(`minBound` for a signed type)".
    - State the claim in the metatheory, and fix the lemma's step to rest
      on it. Decide how to carry it: a conjecture tested at all six widths
      by one more check in `GeneratorsSpec`'s `widthChecks`, reusing the
      oracle in `topBitSetAgrees` (`toInteger topBit mod 2^n` equals
      `halfCount`), with no new generator, and whether it replaces the 4
      unit tests; or proved in Rocq from `topBit_mod`
      (`rocq/theories/TopBit.v`) with the axiom extended to `bit`. My
      recommendation: the tested conjecture first, Rocq later.
    - Starts at explain.
- [x] **P1.30 `topBit`'s value, in Rocq.** Done 2026-12-26 (reviewed;
  nightly green). Approved plan
  `~/.claude/plans/atomic-meandering-stroustrup.md`. Notes and decisions:
  - `conj:top-bit-value` is now `lem:top-bit-value`, proved in Rocq,
    resting on `ax:twos-complement-bits` and `lem:top-bit-set`, with a
    proof on paper. The axiom gains a clause for `bit` (`testBit (bit i)
    j` iff `j = i`), which is `Data.Bits`'s documented meaning; all ten
    types define `bit = bitDefault` (`1 shiftL i`) at `ghc-internal`
    9.1003.0 and 9.1401.0. The six pages were fetched by URL, no web
    search; the guess and the disconfirming question are logged in the
    metatheory.
  - Rocq (`TopBit.v`): `sameLowBits` and `lowBits_mod`,
    `onlyTopBit_unsigned`, `onlyTopBit_signed`, `halfMaximum_succ`,
    `topBit_atLeastTopBit`. Only the code's offset, `width - 1`, is
    stated. `1 ≤ width` was dropped from the value lemmas (not needed).
  - Your call: the plan's reuse check was sent back (third time in a
    row). The recheck found Stdlib's `Z.smodulo` (`Z.smod_pow2_small`,
    `Z.smod_inj_mod`) and `Z.testbit_mod_pow2`, cutting 6 lemmas and a
    predicate to 5 and a definition, with no hand-written sign split.
    At your request, `~/.claude/rules/plans.md` step 4 now says to
    search the language's standard library by the shape of each step.
  - Your call (choice A): the "which is `div maxBound 2 + 1`" aside,
    arithmetic inside the type that nothing backs, is restated in
    integers in the metatheory (`div (toInteger maxBound) 2 + 1`, the
    oracle's form) and dropped from `topBit`'s Haddock.
  - Checks: `make rocq` 11.2 s, 231 closed (226 before). `make
    metatheory` clean, no undefined references, 16 overfull boxes as
    before. `make t` 366/0 (452.8 s, beside `make metatheory` for its
    first 2 s). `make d` no warnings. fourmolu, 80 columns, plan
    references clean. Skipped: `make wasm` (not wasm work), cabal
    (nightly), `/mutation-check` (no new property).
  - The task as added, 2026-12-26, from P1.29:
  Prove `conj:top-bit-value`: extend `ax:twos-complement-bits` to `bit`
  (with a fetched, verified reference for `bit`'s documented meaning),
  and prove in `rocq/theories/TopBit.v` that an integer in a type's
  range whose low n bits are exactly bit n-1 is 2^(n-1) for a Word type
  and -2^(n-1) for an Int type; add it to `Assumptions.v`. Starts at
  explain.
- [x] **P1.31 Folds by the text read that keep and hold their fillings,
  in Rocq.** Added 2026-12-26, your pick from the handoff's list.
  Proposed and approved (plan `~/.claude/plans/cheeky-marinating-squid.md`,
  approved after a reuse recheck you asked for). Starts at implement.
  - Goal: parts 1 and 2 of `lem:keeping-text-read-folds` and
    `lem:holding-text-read-folds` proved in `rocq/theories/TextReadFolds.v`.
    Part 3 of each (machines' folds) stays on paper: `foldFilling` is not
    modelled (P1.11). Their records go to "in part".
  - Decided:
    - `textReadOutputs` gains a family argument in place,
      `TextReadFamily` with `EveryLawfulFold` and
      `FillingsKept asReason`, as the tests' Haskell has. At the
      shortest stopping prefix, if its prefixes have a filling, the kept
      family ends at position -1, the longest filling, through the
      existing `pickedFilling`. A filling read past the end is shown as
      a reason.
    - `lawfulFoldOf`'s body becomes `textReadFoldOf`, and
      `lawfulFoldOf_lawful` becomes `textReadFoldOf_lawful`, for every
      family. `lawfulFoldOf` and `keepingFoldOf` are its two instances.
    - `heldReading`, with any `asFilling`, and
      `heldFoldOf = keepingFoldOf` over it, as the metatheory defines η.
    - New theorems: `keepingFoldOf_keepsFillings`,
      `keepingFold_readOff`, `heldFoldOf_holdsFillings` and
      `heldFold_readOff`. Each `readOff` doc gives a counterexample
      without its hypothesis.
    - Extensionality without the axiom: `shortestAccepted_ext` (in
      `Folds.v`; Stdlib 9.3.0 has no `find_ext`),
      `pickedFilling_some_iff` and `textReadOutputs_ext`.
    - Four new `reflexivity` examples, checked against the tests'
      `textReadOutputs FillingsKept` and `FillingsHeld` by a second run
      of `experiments/text-read-fold-examples`.
    - Ruled out: the paper's route for part 1 (a changed reading and
      stop), a third family constructor, a literal translation of the
      walk, and the functional-extensionality axiom.
  - Checks: `make rocq` (about 15 s), the experiment (about 1 min, a
    guess), `make metatheory`. No Haskell suite, since no `.hs` file
    changes.
  - Rechecked 2026-12-26 before implementing, twice (the second at
    your request, for duplication). Plan:
    `~/.claude/plans/radiant-swinging-hejlsberg.md`. It reused
    `find_ext_in` for `shortestAccepted_ext`, named the helper lemmas,
    and cut the examples to three with no new stop.
  - Done 2026-12-26 (ticked at your request). No Haskell changed, so
    nothing is pending on a nightly run.
    - Rocq, in `TextReadFolds.v`: `TextReadFamily`, `familyStop` (the
      planned `let stopThere`, named so proofs can case on it),
      `shownReading`, `textReadFoldOf`, `lawfulFoldOf` and
      `keepingFoldOf`, `heldReading` and `heldFoldOf`. Theorems:
      `textReadFoldOf_lawful` (renamed in place),
      `keepingFoldOf_keepsFillings`, `keepingFold_readOff`,
      `heldFoldOf_holdsFillings` and `heldFold_readOff`. Helpers:
      `pickedFilling_some_iff`, `familyStop_stops`, `shownReading_nil`,
      `fillingsOf_firstn` (not in the plan; used four times),
      `pickedFilling_longest`, `textReadOutputs_ext`,
      `keptOutputs_readOff`, `heldReading_stopsAlike` and
      `heldReading_readOff`. `shortestAccepted_ext` is in `Folds.v`.
      Examples: `kept_ends_instead_of_rejecting`, `kept_picks_longest`
      and `held_ends_at_held_filling`; the old four take
      `EveryLawfulFold`, their values unchanged. `Assumptions.v`: the
      rename, and the four new theorems.
    - Experiment, second run: all three new examples agree with the
      tests (the guess held), the old five unchanged; 3.4 s.
      `logs/second-run.txt` is force-added past the `logs/` ignore rule.
    - Metatheory: both lemmas' records ("in part"), the status table,
      `lem:text-read-folds`'s record, `fact:fold-translation` (rows,
      nine shape differences, `def:holds-fillings`, the three examples),
      the note on Stdlib lemmas, and a pointer to
      `heldReading_stopsAlike`.
    - Checks: `make rocq` 12.5 s, 246 assumptions all closed;
      `make metatheory` exit 0, 16 overfull boxes, no undefined
      references; documentation, names, 80 columns and plan references
      clean. Skipped `make t`, cabal and wasm (no `.hs` file changed).

## D1: the paper draft

### Context

The paper in `docs/draft` (`paper.tex`, the Ott spec `spec.ott`,
`spec-inc.tex`, built by its own `Makefile`) is at an early stage: an
introduction and one section. This list holds the work on it. The paper
stands on its own, like the other docs: no task ids or plan references
in its text.

### Tasks

- [x] **D1.1 An example of `normalize` and the ambiguity case.** Added
  2026-12-22, from P1.10e4c2b's review. Show in the paper:
  - the schema `"a" +> empty 1 +> "-" +> empty 2 +> empty 3`, which is
    `==` to `"a" +> empty 1 +> "-" +> empty 2`, since the normal form
    merges the adjacent empty holes 2 and 3;
  - that matching is structural: on `ax-zz` the first schema fails with
    "ambiguous hole 2" (`ambiguousHoles` gives `[2]`), while the merged
    one is done with 1 filled with `x` and 2 with `zz`;
  - why the matcher doesn't merge on its own: filling a hole breaks the
    merge, so no filled result of the first schema is `==` to the merged
    one's;
  - `normalize`, which merges the stretch so that the match reads `zz`
    into hole 2.

  Needed P1.20 (`normalize` must exist, with its name and behaviour
  settled); P1.20 is done, so this can start. Its own plan decides the
  section, and whether the example goes into the Ott spec or the prose
  only. Check: the draft builds with its `Makefile`.
  - Done together with P1.11, as its part 1 (your call, 2026-12-27);
    see P1.11 for the plan and the parts. Decided there: prose only, in
    a new section "Normal forms and matching" of `paper.tex` itself, so
    the draft's `Makefile` doesn't change.
  - Done 2026-12-27 (reviewed). The section shows the equality by the
    normal form, the two matches of `ax-zz`, why filling a hole breaks
    the merge (three filled holes against two: no `==`), and
    `normalize`. Each claim was checked on the library in GHCi (script in
    the session scratchpad only), and the closing sentence says what
    backs them: the unit tests check the two matches, and Rocq proves
    the general results. No unit test checks the example's `==` itself;
    the properties of `normalize` and its Rocq laws cover it in general.
    Checks: the draft's `Makefile`, two passes, no errors, overfull boxes
    or undefined references; plan references clean.

## Tooling

- [x] **Repair `/generator-stats`.** Done 2026-12-17 (`8f9f875`,
  reviewed).
  `Stats.hs` no longer compiled: its matcher-view sampler was a hand copy
  of `NormalFormSpec`'s `genWithViews` that drifted. `genWithViews` and
  its types (`ViewKind`, `FoldChoice`, `foldOf`, `MatchedView`,
  `ViewOrigin`) moved to `Test.Helpers` (not the public `quickcheck`
  sublibrary: no API change). `Stats.hs` rewritten to the house style
  (`Text`, names, documentation, import layout) and reuses
  `chunkTexts` and `genWithViews`. Finding, not acted on: `genWithViews`'
  matcher outcomes are 23% partial, 10% done, 67% failed.
- [x] **`genWithViews`: fewer wasted matcher views.** Done 2026-12-18
  (`d9d40ae`, reviewed). From the finding above (67% of matcher outcomes failed).
  - Finding: the failures were mostly not the folds. 35% of the matcher's
    schemas had an ambiguous first empty hole, so the match failed before
    reading anything: their schema views repeated the schema (89%) and
    half their prefix views held no hole. A cut-short input that ends,
    and the rejecting fold, fail usefully (rich views; the rejecting
    fold's prefix views give most views with an empty hole).
  - First change (your call, option B): three quarters of the schemas
    with no ambiguous hole at all. Side effect, measured: it also dropped
    the schemas whose ambiguous hole comes later, which build the new
    views with an empty run (59 → 15 per ~2000 matcher views). Replaced
    (your call) by the filter below.
  - Change: `matcherView` drops only schemas whose first empty hole, in
    structure order, is ambiguous (`firstEmptyAmbiguous`, new in
    `Test.Helpers`, using `occurrences`). Result: ambiguous failures
    30.6% → 5.2%; new views with an empty run 59 → 70, with 2+ empty
    holes 75 → 83; views with no hole 13.3% → 4.4%. Acceptance 67%.
  - Shared helpers in `Test.Helpers`: `firstEmptyAmbiguous`,
    `hasEmptyRun` (moved from `NormalFormSpec`, names renamed),
    `matchedViewOf` (replaces `NormalFormSpec`'s local copy).
  - Tests: `NormalFormSpec` cover "a matched schema with an ambiguous
    hole" at 4% (8.2–11.2% measured). `GeneratorsSpec`: property
    `genWithViews` (no matched schema has an ambiguous first empty hole;
    "from the matcher" at 25%, 46–50% measured) and five unit tests on
    `firstEmptyAmbiguous` built by hand, so a wrong predicate can't pass
    by agreeing with the generator.
  - Mutations (3 runs each, all caught 3/3): unfiltered share 0 (the
    interim change's cover); filter to every ambiguous schema (cover);
    filter removed (property); `firstEmptyAmbiguous` always False (2 unit
    tests); lowest index instead of structure order (the "structure
    order" unit test).
  - Not tested, your call: a drift back to few empty-run views would need
    a ~1.7% coverage minimum, which slows `checkCoverage`; left to
    `/generator-stats` and the experiment.
  - Evidence: `experiments/genwithviews-outcomes/` (`Breakdown.hs`,
    README, logs `before`, `filter-all`, `after`).
  - Checks: stack 251/0 ×3 (0.9–1.2 s), cabal 251/0 (no warnings), wasm
    251/0 (3.7 s), rocq (124 closed), metatheory, fourmolu, 80 columns,
    plan references clean.

- [x] **Deny list covers every generated path.** Done 2026-12-18
  (reviewed). `.claude/settings.json` denies `Edit` and `Write` on
  `dist-wasm/**`, `docs/metatheory/build/**` and the Rocq build products
  (`rocq/Makefile.rocq*`, `rocq/.assumptions.out`, `rocq/**/*.vo`,
  `*.vok`, `*.vos`, `*.glob`), so it matches the contract's generated
  list. Your call: no git denies (a deny would block a push or commit you
  ask for), and `settings.local.json` left as it is. A deny on the file
  tools doesn't stop the shell; the contract still governs.

- [x] **`make hackage` builds the docs from a clean folder.** Added and
  done 2026-12-18 (reviewed), from a P1.16 finding. Approved plan:
  `~/.claude/plans/robust-zooming-sunset.md`.
  - Bug: the target deleted old tarballs but not the HTML folder they are
    packed from, and Haddock leaves the pages of modules it no longer
    documents. A P1.16 probe's tarball held `Data-NatMap.html` and
    `Data-HoleyExp-Text-Helpers.html` from the 0.4.0.0 build (Dec 8).
  - Fix: the target starts with `cabal clean` (the two `rm -f` lines,
    now redundant, removed), with a comment saying why; the file's final
    newline added. Cost: the release build compiles from scratch, about
    17 s.
  - `CLAUDE.md` Releases: "the haddock must include the `quickcheck`
    sublibrary" corrected. The docs tarball holds the main library only,
    since cabal packs one library's docs per tarball (cabal #12364; its
    fix, PR #12366, is open and blocked on `tar` 0.7, last activity
    2026-12-07), and Hackage is reported to reject tarballs with several
    (hackage-server #1523, open). **At the next release, check whether
    PR #12366 has shipped.** My prior was that it was merged but not in
    3.18.2; it isn't merged at all.
  - Checks: `make hackage` exits 0; the docs are 100% for the six
    exposed modules, with no `HExpInternal` or `NatKey` page, and every
    file is from this run; the sdist holds `src/public`, `src/internal`,
    `quickcheck/` and all ten test files, and unpacked in the scratchpad
    it builds with no warnings and tests at 255/0. Plan references clean.

- [x] **One set of Hackage library versions across stack, cabal and
  wasm.** Added 2026-12-23 (your call, while planning P1.17f T1). Done
  2026-12-27 (reviewed); nightly green: `logs/nightly/2026-12-27-2045`
  (its first nightly failed on wasm: see "megaparsec 10" below).
  Approved plan:
  `~/.claude/plans/enchanted-forging-fern-of-09bd7d04-3813-4f23-9eb7-685993c0ee5b.md`. It
  needs its own plan, since it changes build config (`stack.yaml`
  `extra-deps`, a new `cabal.project` with `constraints:`, which
  `wasm32-wasi-cabal` reads too). It starts at "explain".
  - What can't be aligned: packages that ship with GHC follow the
    compiler. Stack uses GHC 9.10.3 (`base` 4.20.2.0) and cabal 9.14.1
    (`base` 4.22.0.0). Even cabal and wasm differ: wasm's 9.14.1 is a
    nightly build (9.14.1.20261206, `base` 4.22.1.0).
  - What can: 21 Hackage packages differ between stack and cabal (from
    `stack ls dependencies --test` and `dist-newstyle/cache/plan.json`,
    2026-12-23). Among them are QuickCheck 2.15.0.1/2.18.0.0,
    quickcheck-instances 0.3.33/0.4, hspec, hspec-core and
    hspec-discover 2.11.17/2.11.18, megaparsec 9.7.0/9.8.3, random
    1.2.1.3/1.3.1 and parser-combinators 1.3.1/1.4.0. Cabal and wasm
    differ in parser-combinators (1.4.0/1.3.1) and unordered-containers
    (0.2.21.1/0.2.21). `make wasm` takes stack's hspec-discover.
  - Untested: whether the newest versions build on GHC 9.10.
  - The trade-off to decide: today's mismatch tests both ends of the
    `.cabal` bounds (QuickCheck 2.15 up to 2.19, megaparsec 9.7 to
    9.8), which is the range Hackage users can get. Aligning everything
    loses that unless one build stays on the oldest versions on purpose
    (for example, cabal and wasm on one set, and stack on its
    snapshot).
  - Your calls (2026-12-27): two sets, on purpose. Cabal and wasm share
    one pinned newest set; stack stays on its snapshot, which holds the
    oldest version the bounds allow of each direct Hackage dependency.
    Ruled out: one set everywhere (about 16 `extra-deps`, and the lower
    bounds untested), and one set plus a nightly `--prefer-oldest` suite.
    Also: remove `type-natural` from `stack.yaml`, which nothing used.
  - Cause of the cabal/wasm difference: each keeps its own copy of the
    Hackage index, downloaded on different days. Native cabal at
    2026-11-26 resolved to exactly wasm's versions.
  - Change: a new `cabal.project` with `index-state:
    2026-12-07T13:50:29Z`, the native index's state then, in place of
    `constraints:` (one date covers indirect dependencies too).
    `stack.yaml` says why its snapshot stays. `CLAUDE.md` describes the
    two sets, and says to move the date forward before a release. The
    wasm index was updated once (`wasm32-wasi-cabal update`); an index
    older than the date makes cabal stop with an error.
  - Result: wasm moved to parser-combinators 1.4.0 and
    unordered-containers 0.2.21.1. Cabal and wasm now differ only in
    `terminal-size` and `unbounded-delays`, which depend on the platform.
    Stack's and native cabal's versions didn't change.
  - Checks, one run each, side by side: stack 376/0 (718 s), cabal 376/0
    (741 s), wasm 376/0 (2964 s). Plan references clean. Metatheory,
    rocq and the Haskell format checks skipped: nothing they check
    changed.
  - Still untested, and no longer needed: whether the newest versions
    build on GHC 9.10. They do resolve there.
  - Findings, not acted on: QuickCheck 2.19.0.0 is on Hackage, and the
    bounds exclude it (`< 2.19`). `make nightly` should now take over 3
    hours (an estimate from these times), against the "about 2½ hours"
    in `CLAUDE.md`.

- [x] **A faster test suite, with the same tests.** Added and done
  2026-12-24 (reviewed), from a P1.17a4d finding. Approved plan:
  `~/.claude/plans/encapsulated-tickling-conway.md`.
  - Measured: stack went from 136.0 s (281 tests) to 383.4 s (290), and
    wasm from 503.8 s to 1041.7 s. The nine fmap properties added in
    P1.17a4d take about 150 s alone (listFold 41 s, pairFold 31 s,
    part 1 26 s, orFold 25 s). Timings from `/verify` with the three
    suites running beside each other.
  - Never by shrinking a test: no smaller domain, no lower size, no
    fewer than the 1000-test floor, no weaker `cover` minimum
    (`general-claims.md`, `SpecHook`). What is allowed: cheaper
    generators, cheaper code under test or in helpers, and covers that
    `checkCoverage` settles sooner without losing what they guard.
  - First step: find where the time goes, one spec at a time, and why
    those properties are slow (generator cost, `checkCoverage` running
    past 1000 tests to settle a minimum, or the folds themselves).
    Report before changing anything.
  - Finding (profiled, five slow properties): QuickCheck's `Fun` was
    77–93% of the time and 85–96% of the allocation; the library's folds
    about 3%. Applying a `Fun` rebuilds a path through its table on each
    call (each byte of each character a scan of 256 entries), in
    QuickCheck 2.15.0.1 and 2.18.0.0 alike. RTS flags didn't help.
  - Benchmark, 1000 cases: `Fun String` 5.20 s / 77.8 GB, `Fun` by
    base-16 digits 1.94 s / 21.4 GB, a plain random function 0.40 s /
    1.47 GB. The plain function gives exactly the values under a `Fun`'s
    table (100,000 cases). Evidence in the session scratchpad only
    (`bench/RandomFunctionBench.hs`), not copied to `experiments/`.
  - Your calls: the plain random function (option A), for every `Fun` in
    the tests; failing cases show the functions' values at the arguments
    the case uses; shrinking a later task (below).
  - Change: `RandomFunction`, `applyRandom`, `randomTableOn`,
    `labelTables`, `showWithTables` in `Test.QuickCheckHelpers`; every
    `Fun` in `Test.Helpers`, `FillingFoldsSpec` and `HExpSpec` replaced.
    Tables of each kind of case (`randomFoldTables`,
    `randomChunksFoldTables`, `lawfulFoldTables`, `prefixTestTables`,
    `textsMayRead`, `chunksMayRead` in `Test.Helpers`; machine, source,
    map and hole tables in the specs), shown through `forAllShow`. Five
    metatheory mentions of `Fun` reworded; no claim changed.
  - Times (`/verify`, the three side by side): stack 383 → 52.7 s, cabal
    437 → 43.7 s, wasm 1042 → 192.8 s; whole `/verify` about 3.5 min.
    Coverage rates moved at most 6 points; every minimum passed.
  - Mutations (3 runs each, all restored): fmap ignores the chunk 9/9
    properties (was 8/9); reads each chunk twice 9/9; skips empty chunks
    6/9 (as recorded); listFold, pairFold, orFold and validateFold
    mutants each caught 3/3; constant random functions break 16
    properties in each run.
  - Findings, not acted on: keys could be `Text` (quickcheck-instances
    gives `CoArbitrary Text`; same values, no pack/unpack). Tables of an
    inner fold of `listFold` or `pairFold` are a superset ("may read");
    `HExpSpec`'s per-hole folds show only which hole got one; machine
    step tables may hold steps from rejected states. Left costs: low
    covers that run `checkCoverage` past 1000 tests (orFold laws 2.9%
    against 2.2; the random lawful fold 0.45% against 0.18); folds
    observed more than once; slowest now "an empty hole read in pieces",
    8.1 s.
  - Checks: stack, cabal, wasm 290/0 each, no GHC warnings; metatheory;
    rocq skipped (no `rocq/` change); fourmolu, 80 columns, import
    layout, names, plan references clean.
- [x] **Shrink the cases that carry random functions.** Added 2026-12-24
  (your call: put off until later), from the faster-test-suite task. Done
  2026-12-27 (`78d57a3`, reviewed); nightly green:
  `logs/nightly/2026-12-27-2045`. Approved plan
  `~/.claude/plans/purring-giggling-firefly-of-b54c97c5-9c1a-480c-b6e3-3ab522767cb0.md`.
  - Today no property with a random function shrinks: each runs through
    `forAll` or `forAllShow`, which never shrink, and a
    `RandomFunction` has no table to shrink. A failing case prints its
    functions' values at the arguments it used, but at full size.
  - Shrinking the texts, pieces and schemas would give smaller
    counterexamples; the functions themselves stay as drawn.
  - Same tests: no change of domain, size, covers or the 1000-test
    floor.
  - Also (added 2026-12-24, from the faster-test-suite task's open
    question): give `RandomFunction` `Text` keys where its arguments are
    texts. quickcheck-instances already gives `CoArbitrary Text` (no new
    dependency). The values are the same, without the `DT.pack` and
    `DT.unpack` on each call (as in `randomFoldOf`). Both changes rework
    `RandomFunction` in `Test.QuickCheckHelpers`, so they are done
    together.
  - Your calls: schemas shrink too, all in one task; no new type, and
    existing functions reused (`/recheckplan`).
  - Change: 53 runners use `forAllShrinkShow` or `forAllShrink`. Fold
    cases shrink their input with QuickCheck's `shrink`. `Test.Helpers`
    gains `expParts`, `shrinkSchema`, `shrinkMatchRun`, `shrinkWithViews`
    and `undelimitedHoles`; `HExpSpec` has one shrinker per case type.
    `rename` is now `renameIndices` on each part.
  - `Text` keys and results everywhere; `eitherByText` and `textByText`
    deleted.
  - Differs from the plan:
    - `shrinkingStaysInside` (`Test.QuickCheckHelpers`) checks every case
      on a walk of shrinking steps, in place of `genShrunk`, whose last
      case was too small to show planted mistakes;
    - `shrinkFilledSchema` takes its candidates in turn from the schema
      and each filling;
    - texts checked against `read` only drop characters, since a replaced
      one may become a space, which `read` accepts and the folds reject.
  - Five new properties, in the "shrinking" groups. Mutations of the
    shrinkers: six, each caught 3/3, in a scratch copy of the tree, since
    the contract rules out mutating the specs.
  - Evidence: `experiments/shrinking-random-cases`. Three planted library
    bugs: largest cases 1.4 to 15 times shorter; the longest run with
    shrinking 3.7 s, so there is no limit on shrinks.
  - Checks: stack 376/0 twice, 773 s alone; then one cover minimum
    corrected (2 to 1.6, set from too small a sample) and only the two
    properties that use it rerun. The existing tests take as long as
    before (522 s against 529 s). wasm, rocq and metatheory skipped:
    nothing they check changed.
  - Findings, not acted on: about 25 properties with no random functions
    don't shrink either; `shrinkSchema` would do it with a small change
    to each. "listFold keeps its fillings when its item fold holds them"
    had not ended after 80 s with a planted `listFold` bug; cause
    unknown.
- [x] **One test run while developing, three of each build overnight.**
  Done 2026-12-26 (reviewed). Approved plan
  `~/.claude/plans/glittery-singing-clover.md`. Your calls (asked
  2026-12-26): project only, plus one sentence in the global
  `haskell-testing.md`; `make nightly`; logs in `logs/nightly/`,
  gitignored; a `/nightly-report` skill.
  - During development: one `make t`, plus one `make wasm` when working
    on wasm (defined in CLAUDE.md). `/verify` steps 1 and 3 changed to
    match; cabal (step 2) is nightly only. A task is green when the
    nightly run on its tree passes; until then its Done notes say
    "nightly pending".
  - `scripts/nightly.sh`, run by `make nightly` (alias `n`), under
    `caffeinate -i`: stack ×3, `cabal build all`, cabal ×3, wasm ×3, one
    after another (clean times), each with `--times
    --print-slow-items=20`. `summary.txt` records the commit, a tree hash
    (diff and untracked files) and a PASS/FAIL line per run: a run fails
    on a non-zero exit or no `N examples` line. `NIGHTLY_RUNS` (default 3)
    sets the count. Expected about 2½ hours.
  - Makefile: `TEST_OPTIONS` for `make wasm` (empty: same commands as
    before, checked with `make -n`), so the script reuses the target.
  - CLAUDE.md: Toolchain, Layout (`scripts/`, `logs/`), Tests, project
    skills, Releases (a passing nightly run on the release commit), and
    the contract (Build, Test, Generated).
  - Checks: `sh -n`; `make nightly NIGHTLY_RUNS=0` wrote the summary
    header and the cabal build line; the PASS/FAIL logic was tried on
    stand-in commands (exit 0 with no count, exit 1, a broken build:
    all FAIL); stack and cabal split the hspec options (a `-m` inside
    them filtered). The late-cover extraction in `/nightly-report`,
    tried on today's cabal log: 25 properties past 1000 tests.
  - Your call (2026-12-26): the `wasm` target now passes
    `--test-show-details=direct`, as the native cabal run does, so that a
    run with nothing to rebuild still prints its example count. One
    `make wasm` run checks it (working on wasm); wasm runs 2–3 of the
    first nightly run check the no-rebuild case.
- **Findings from the nightly runs of 2026-12-27.**
  - megaparsec 10: `logs/nightly/2026-12-27-1548` (the changes that
    became `4a0cf23`, "Allow megaparsec 10") passed on stack and cabal.
    On wasm, runs 1 and 2 failed the same four properties, and run 3 was
    terminated before it ended, so the summary has no result line. The
    four:
    - "realFloatFold @Double" and "@Float", "agrees with its oracle"
      (`8358099043` read as `4.063131747e9`);
    - "an instance reads back what it prints, Double";
    - "Double fillings round-trip".

    Cause: megaparsec 10.0.0 collects digits in a `Word`, which overflows
    without an error where a `Word` has 32 bits. Its report is drafted in
    `.claude/megaparsec-bug-report.md`.
  - The fix, `56176ba` on top of `4a0cf23`: `holeyexp.cabal` keeps megaparsec
    below 10 on wasm32, with notes in `CLAUDE.md` and `CHANGELOG.md`.
  - `logs/nightly/2026-12-27-2045` tested that tree: green. Stack, cabal and
    wasm each 376/0 three times. Cabal built with megaparsec 10.0.0, wasm
    with 9.8.3. No warnings in the cabal build log.
  - It took 3 h 49 min, against the "about 2½ hours" in `CLAUDE.md`:
    stack 712–815 s a run, cabal 681–876 s, wasm 2996–3250 s. The runs of
    2026-12-26 (367 examples) took 531–569 s, 485–611 s and 1977–2612 s.
    Four properties new since then, from the shrinking task, are among
    the slowest items in every run, 172–254 s together on stack.
  - Slower than in the 15:48 run, in every cabal run: "a literal read in
    pieces", 46–87 s against 20–31 s. It drew 1600 to 3200 cases against
    1000, at about the same time per case, so its code isn't slower.
  - Covers that settled past 1000 tests in all nine runs, so each is near
    a minimum: "the tests' delimited fold" (3200–12800), "a cut filling
    ends where its delimiter starts" (3200–12800), "genReachable"
    (3200–12800), "the tests' prefix fold", "a fold that holds its
    fillings holds them, and is lawful", "listFold keeps its fillings when
    its item fold holds them", "validateFold agrees with its oracle", "a
    shrunk expression is another one, and no larger" and "early failure
    agrees with a whole-text parse" (each 1600–6400 or less). Candidates
    for a biased generator branch, never for a lower minimum.
