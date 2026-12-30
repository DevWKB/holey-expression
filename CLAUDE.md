# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working
with code in this repository.

`holeyexp` (0.4.0.0) adds holes (empty, filled or plugged) to any monoid,
and provides an incremental matcher that reads text against a holey
expression used as a schema.

## Task workflow

holeyexp's tasks, constraints and decisions are in `.claude/plan.md`.
Each task goes: explain → propose types → the user confirms → implement
→ the user reviews → close (tick the task and record the decisions in
`.claude/plan.md`). No code is written before the user confirms. A task
that grows is split first.

## Toolchain and commands

There are three builds, and all must pass in the nightly run. Stack uses
lts-24.55 (GHC 9.10.3) and `.stack-work`; cabal uses GHC 9.14.1 and
`dist-newstyle`. They don't share build products. The third is GHC's
wasm32-wasi backend: `make wasm` takes the toolchain from ghc-wasm-meta's
Nix flake, pinned in the Makefile (`wasm32-wasi-ghc` 9.14.1, its cabal,
wasmtime), builds into `dist-wasm`, and runs the suite under wasmtime. A
wasm build can't run the `hspec-discover` cabal builds for it, so the
target takes a native one from stack.

The builds test two sets of Hackage library versions, on purpose:

- **The oldest** that `holeyexp.cabal` allows: stack, from its snapshot. A
  newer snapshot means raising the lower bounds too.
- **The newest** it allowed when last pinned: cabal and wasm, from the
  Hackage index as of `index-state` in `cabal.project`. The one exception
  is megaparsec: wasm stays below 10, whose number parsers overflow a
  32-bit `Word` (see the bound in `holeyexp.cabal`). Move that date
  forward on purpose, never to get past a failure. When a build says its
  index is older than the date, run `cabal update`, or for wasm
  `wasm32-wasi-cabal update` inside `nix shell` with the Makefile's
  toolchain.

Libraries that ship with GHC (`base`, `text`, `containers`) follow each
build's compiler.

During development, a change gets one `make t` run, plus one `make wasm`
run when working on wasm. "Working on wasm" means the task is about
wasm32 support (32-bit `Word`/`Int` behaviour, the `wasm` target, the
ghc-wasm toolchain), or the change makes code depend on the word width.
The rest happens overnight: `make nightly` runs each of the three suites
three times.

- `make b` / `make t` / `make bt` / `make d`: stack build, test, build
  tests without running them, and haddock.
- `cabal build all` and `cabal test`.
- `make wasm` (alias `make w`): wasm32 build and test. `TEST_OPTIONS`
  passes options to the test binary (`make wasm TEST_OPTIONS=--times`).
- `make nightly` (alias `make n`): `scripts/nightly.sh` first pulls the
  branch from its upstream (`git pull --ff-only`, logged as `pull`; a
  failed pull fails the night, and the suites then test the local tree).
  Then it runs the stack suite, then a cabal build and the cabal suite,
  then the wasm suite, one after another, each suite `NIGHTLY_RUNS` times
  (3 by default), with hspec's `--times`. Each run writes a log to
  `logs/nightly/<date>-<time>/`. `summary.txt` there gives the tree
  tested (commit and tree hash) and a PASS or FAIL line per run. A run
  fails on a non-zero exit, or when it prints no `N examples` line. It
  takes about 4 hours, and `caffeinate` keeps the Mac awake. Leave the
  tree alone until it ends.
- One spec, by its `describe` text:
  `stack test --ta '-m "normal form"'` or
  `cabal test --test-options='-m "normal form"'`.
- `fourmolu -i <file>` (configured by `fourmolu.yaml`). Format only the
  files you touch.
- Experiments: `stack ghci holeyexp:test:holey-expression-test` loads the
  generators and the internals. Run `make bt` first, or ghci uses a stale
  build. Every loaded module starts in scope, the library's too, so names
  such as `empty` clash: start a script with `:module` and the modules it
  needs (`:module Data.HoleyExp.Text Test.Helpers`), then `import` the
  internals qualified.
- `make metatheory`: builds `docs/metatheory/metatheory.tex` into
  `docs/metatheory/build`; an error or an undefined reference fails it.
- `make rocq`: builds the Rocq proofs in `rocq/` (Rocq 9.3.0, Stdlib
  only), and fails on a proof error, an `Admitted` or `Axiom` in
  `rocq/theories`, or any assumption `Print Assumptions` finds behind the
  lemmas listed in `rocq/Assumptions.v`.
- `make hackage`: sdist and haddock for a release.

## Layout

- `lib:holeyexp` (`src/public` and `src/internal`):
  - `Data.HoleyExp.HExpInternal` (`src/internal`) holds everything. It is
    in `other-modules`, so users can't import it.
  - `Data.HoleyExp.HExp` is the public API.
  - `Data.HoleyExp.Text` re-exports it and adds the megaparsec parser for
    the `$i(f)` syntax.
  - `Data.NatMap`, `Data.NatSet` and `Data.HoleyExp.Text.Helpers`
    (`src/internal`) are exposed support modules; `Data.NatKey` is
    hidden.
  - `src/public` holds the modules users import, `src/internal` what
    they build on.
- `holeyexp:quickcheck` (`quickcheck/Test/QuickCheck/HExp.hs`): a public
  sublibrary with the generators and the `Arbitrary` instance.
- `test:holey-expression-test` (`test`, hspec-discover). Every module must
  be listed in `holeyexp.cabal` (`-Wmissing-home-modules`).
  - It doesn't depend on `holeyexp` or `holeyexp:quickcheck`: it compiles
    their sources (`src/public`, `src/internal`, `quickcheck`) itself, so
    that it can import `HExpInternal`. A module added to the library or
    the generators is listed in the test suite's `other-modules` too.
    A private sublibrary was tried instead; its Hackage docs lost every
    re-exported definition's documentation.
  - `Test.Helpers`: unit-test and HExp helpers shared by the specs.
  - `Test.QuickCheckHelpers`: general QuickCheck code (`Check`,
    `covering`, `nonTrivial`, `genBiasedTo`). Put shared QuickCheck code
    here, not in a spec.
  - `SpecHook` (`test/SpecHook.hs`): the hook hspec-discover wraps around
    every spec. It sets a floor of 1000 tests per property, which
    `--qc-max-success` can raise but not lower.
- `docs/draft`: the paper (`spec.ott`, `spec-inc.tex`).
- `docs/metatheory`: the metatheory, a LaTeX document of every claim
  about the code (needs TeX Live: `latexmk`, `pdflatex`). Its build
  folder is gitignored.
- `rocq/`: the Rocq model and proofs, logical path `HoleyExp`
  (`_RocqProject`, `theories/*.v`). `Assumptions.v` prints the
  assumptions of every proved lemma the metatheory cites. Not in the
  sdist.
- `megaparsec/`, `report.html`, `.stack-work`, `dist-newstyle` and
  `dist-wasm` are gitignored local artifacts. Don't edit them.
- `experiments/`: tracked experiments cited as evidence, each with a
  README; not in the sdist.
- `scripts/`: `nightly.sh`, which `make nightly` runs; not in the sdist.
- `logs/`: the logs of `make nightly`, gitignored. Don't edit them.

## Architecture

- **Structure.** `HExp text filling` is an `IHExp text` together with its
  `HoleProps`:
  - `IHExp text`: `IChunk c` or `ICompose prefix holes rest`, a chunk
    followed by a non-empty run of hole indices.
  - `HoleProps`: the empty indices, a `NatMap` of filled holes and a
    `NatMap` of plugged holes.
- **Invariants.** These are tested in `NormalFormSpec`:
  - Each index is exactly one kind. On `+>`, the right operand decides.
  - Runs are maximal: `>+>` joins a run whose prefix is empty into the
    previous run.
  - Every index in the structure is defined in the props, and every index
    in the props occurs in the structure.
- **Equality.** `==` is `==>`: equality of `normalForm`s, up to a
  one-to-one renaming of hole indices. `normalForm` merges consecutive
  empty holes within a run. The soundness theorem: no two empty holes are
  adjacent in a normal form.
- **Matcher.** `matchIncrementalWith` takes a `FillingFold` per hole.
  - The fold decides where its hole ends (`fillingEnded`), handing back
    the text it read past its end; the match goes on from there.
    `foldFilling` ends a fold at its longest complete reading.
  - At the end of input the filling ends there. An empty hole followed by
    another (no `delimiter`) is ambiguous and fails.
  - The results are `IncPartial` (needs more input; `finishIncremental`
    ends it), `IncDone` and `IncFail`. Failure messages name the hole.
- **Matching is structural.** It respects `==` on every schema with no
  ambiguous hole, repeated indices included: two such equal schemas differ
  only by a one-to-one renaming of their indices, and match alike, up to the
  hole a failure names, when each hole is read by the fold of the hole it
  pairs with. With an ambiguous hole, two equal schemas can match
  differently. `repeatedHoles` and `ambiguousHoles` report why a schema is
  not linear or not delimited.

## Tests

- Specs use the public API (`Data.HoleyExp.Text`). The exception is
  `NormalFormSpec`, whose subject is internal: it imports `HExpInternal`
  qualified as `I`.
- Generators, in `Test.QuickCheck.HExp`:
  - `genHExp`: empty and filled holes.
  - `genPluggedHExp` and `genSomePluggedHExp`: add plugged holes.
  - `genLinear` and `genLinearDelimited`: schemas.
  - `genReachable`: built by every public operation. Use it for "for every
    `e`" laws.
- `GeneratorsSpec` sets coverage minimums so that generators can't drift
  to trivial data. If a minimum fails, fix the generator, not the minimum.
- For a new property, run it first and read the coverage hspec prints,
  then set each `cover` minimum well below the measured rate (about
  half).
- A property with random functions runs through `forAllShrinkShow`, with a
  shrinker that stays inside its domain (`shrinkingStaysInside` checks it).
- Every property runs at least 1000 tests (`SpecHook`); one with
  `checkCoverage` runs on until its coverage is settled. Don't lower the
  floor to speed a run up.
- Properties use `checkCoverage`, so one green run isn't enough:
  - during development, a change gets one `make t` run, plus one
    `make wasm` run when working on wasm (see "Toolchain and commands");
  - the three runs of each build come from `make nightly`, overnight;
    each run draws its own random cases;
  - a task is green when the nightly run on its tree passes. Until then,
    its Done notes say "nightly pending";
  - at the start of a session, if `logs/nightly/` holds a run newer than
    the handoff, run `/nightly-report` first.
- Run a suite or build only when the change touches a file it builds or
  checks. A change only to `rocq/`, `docs/` or `.claude/` needs no
  Haskell run; a change only to Haskell needs no `make rocq` or
  `make metatheory`. `/verify` lists which of its steps each folder
  calls for, and says which it skipped, and why.
- Project skills:
  - `/verify`: the daytime check before closing a task.
  - `/nightly-report`: reads the latest `make nightly` logs (pass or
    fail, the tree tested, warnings, times, covers that settle late).
  - `/generator-stats`: what do the generators produce? Use it when
    `/mutation-check` misses a mutation because a generator is weak.
  - `/import-style`: the import block layout.
- Global skills (in `~/.claude/skills`), set up for this repo by the
  "Claude contract" below:
  - `/mutation-check`: does a property catch a bug?
  - `/naming-style`: descriptive names.
  - `/hackage-release`: the release checklist (see Releases).

## Style

- fourmolu, and no line over 80 columns.
- Imports go in three aligned columns, guarded from fourmolu; see
  `/import-style`.
- Explicit type signatures everywhere, including `where` and `let`
  bindings.
- Descriptive term-level names, never shorter than 2 characters, and a
  single-letter or opaque type name or type variable explained in the
  documentation of its definition, exported or not; see `/naming-style`.
- `Data.Text`, not `String`.
- Every definition is documented, as the global engineering rule
  "Everything is documented" says:
  - documentation says what a definition is or does: `-- |` on every
    top-level definition, constructor and instance, and `--` on every
    local binding, tests and experiments included;
  - inline comments inside a body are optional, and say only why.
- Total functions: failures return `Either` or `Maybe` with a reason.
- `Word` and `Int` are 32 bits on wasm32: nothing may assume 64 bits.
- Generality: the library stays general over `HExp text filling`. Nothing
  specific to one user goes here.
- No duplicated code. Before writing a function, search the project's own
  libraries and helpers for one that already does it:
  - `Data.HoleyExp.HExp`, `Data.NatMap` and `Data.HoleyExp.Text.Helpers`;
  - `Test.QuickCheck.HExp`;
  - `Test.Helpers` and `Test.QuickCheckHelpers`.

  Reuse it, or generalize it and move it where every user can import it.
  Duplicate only when it is truly unavoidable, and say why. A local
  instantiation, such as `genSeparator = genBiasedTo "abz"`, doesn't
  count, unless it is used across modules; then it belongs in a shared
  module too.

## Releases

- `CHANGELOG.md` follows Keep a Changelog. New entries go under
  `## Unreleased`.
- Versions follow the PVP.
- Each Hackage release gets an annotated `v<version>` tag (`v0.3.0.2`) on
  the exact commit that was uploaded. The cabal file's
  `source-repository this` names the tag of the version being released.
- The last Hackage release is 0.4.0.0 (commit `bf7d505`, tag `v0.4.0.0`).
- Before a release, move `index-state` in `cabal.project` forward, so that
  the newest library versions the bounds allow are the ones tested.
- `/hackage-release` (global) in this repo:
  - the sdist and docs come from `make hackage`;
  - the sdist must contain the `quickcheck` sources and every test
    module;
  - the docs tarball holds the main library only: cabal's Hackage mode
    packs one library's docs per tarball (cabal #12364), and Hackage is
    reported to reject tarballs with several (hackage-server #1523). The
    `quickcheck` sublibrary's docs aren't uploaded until that changes;
    check that its pages build (`make d`);
  - the release's task notes are the "Done" notes in `.claude/plan.md`;
  - `tested-with` covers both GHCs: stack's and cabal's;
  - `make wasm` passes, and `make nightly` passes on the release commit.

## Claude contract

<!-- Fields that global skills and hooks read from this project
     (~/.claude/rules/workflow.md). -->

- Plan file: `.claude/plan.md`
- Handoff file: `.claude/signoff.md` (written by `/signingoff`, read by
  `/signingon`)
- Notes file: none
- Build: `make b` (stack) while developing; `cabal build all` and
  `make wasm` (wasm32) in `make nightly`; all must pass there
- Test, full suite: `make t` (stack) once while developing, plus
  `make wasm` when working on wasm; `make nightly` overnight runs stack,
  cabal and wasm three times each (logs in `logs/nightly/`); the suite
  and its binary are `holey-expression-test`
- Test, one spec: `stack test --ta '-m "<text>"'` or
  `cabal test --test-options='-m "<text>"'`
- Format: `fourmolu -i <file>` (format only the files you touch)
- Dev shell: none
- Off limits (never read, list, search or write): every path outside
  this repo
- Confirmed outside paths:
  - `/nix/store`: read and run, only through `nix` (the wasm toolchain);
  - `~/.ghc-wasm/.cabal`: the wasm cabal store, written only by
    `wasm32-wasi-cabal`.
- Generated (never edit): `.stack-work/`, `dist-newstyle/`, `dist-wasm/`,
  `docs/metatheory/build/`, the Rocq build products (`rocq/Makefile.rocq*`,
  `rocq/.assumptions.out`, `*.vo`, `*.vok`, `*.vos`, `*.glob`),
  `megaparsec/`, `report.html`, `logs/`
- Never mutate (`/mutation-check`): everything outside `src/`,
  `quickcheck/` and `test/Test/Helpers.hs` (whose test folds may be
  changed, and mutated, when that makes tests better)
- Experiments folder: `experiments/`
- Metatheory file: `docs/metatheory/metatheory.tex`, built by
  `make metatheory`
- Proofs: `make rocq` (Rocq 9.3.0); no `Admitted`, and Print Assumptions
  lists only the metatheory's axioms
- Working branch: a topic branch, never `main`; confirmed with the user
  once per session, at sign-on (`/signingon`). Never write on `main`: no
  edits, no commits.
