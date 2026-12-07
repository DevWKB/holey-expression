# Changelog for `holeyexp`

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to the
[Haskell Package Versioning Policy](https://pvp.haskell.org/).

## Unreleased    

## [0.4.0.0] - 2026-12-07
### Added
    - `render` and `FilledAs`: the text of an expression whose holes are
      all plugged; `FilledAs` says whether a filled hole gives its filling.
    - `pluggedHoles` and `numberOfPluggedHoles` are now exported.
### Changed
    - `+>`: when both sides share a hole index, the right one decides its
      kind and filling. Each index is now exactly one of empty, filled or
      plugged.
    - `==`: the same chunks and hole runs, up to a one-to-one renaming of
      hole indices. Filled and plugged holes compare their fillings, and
      consecutive empty holes count as one. Before, hole positions were
      ignored.
    - The rest of an expression matched by `Compose` keeps only its own
      holes, so `Compose c h (Chunk s)` now matches.
    - `matchIncrementalWith`: a repeated hole index must match the same
      text each time.
### Removed
    - `match`, `matchPrefix` and `feed`; use `matchIncremental`.
    - The `attoparsec` and `bytestring` dependencies.

## [0.3.0.2] - 2026-09-10
### Changed
    - Exposed the hole pattern synonyms.
    - Fixed the show instance for `HExp` to parens for holes instead of brackets.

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

## [0.2.0.0] - 2026-08-28
### Added
    - New documentation and complete Haddock docs on all definitions.
    - New cabal package.
### Changed
    - Better naming of combinators. 
           - Data.HoleyExp.HExp.empty is now emptyExp
           - Data.HoleyExp.HExp.hole is now empty           
           - Data.HoleyExp.HExp.plugHole is now plug
           - Data.HoleyExp.HExp.fillHole is now update
           - Data.HoleyExp.HExp.placeInHole is now place
    - Moved template haskell and JSON out of this package and into their own packages.

## [0.1.0.0] - 2026-08-14
    - First complete implementation.