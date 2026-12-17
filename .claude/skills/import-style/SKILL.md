---
name: import-style
description: The house layout for Haskell import blocks - three aligned columns (import, module, qualified/import list) with vertically aligned import lists, guarded from fourmolu. Use whenever writing or editing imports in a .hs file.
---

# Import style

Imports are laid out in three aligned columns:

1. `import`;
2. the module name;
3. what is imported: `qualified as Q`, an import list, `hiding (…)`, or
   `qualified as Q (…)`. A bare import has nothing here.

Column 3 starts at the same position on every line: one space after the
longest module name in the block.

An import list puts its first item on the same line as `(`. Each further
item goes on its own line, aligned under the first item, and the commas
trail. `)` follows the last item. A list with one item stays on one line.
An item with its own sub-list (`Arbitrary (arbitrary)`, `HExp (..)`)
counts as one item.

fourmolu would undo this layout, so the whole import block goes between
`{- FOURMOLU_DISABLE -}` and `{- FOURMOLU_ENABLE -}`. fourmolu still
formats the rest of the file, and `fourmolu --mode check` passes.

```haskell
{- FOURMOLU_DISABLE -}
import Data.HoleyExp.Text
import Data.List             (nub)
import Data.Text             qualified as DT
import Test.Helpers          (chunkTexts,
                              occurrences)
import Test.Hspec
import Test.Hspec.QuickCheck (prop)
import Test.QuickCheck       (Gen,
                              Property,
                              checkCoverage)
{- FOURMOLU_ENABLE -}
```

(In this example the longest name is `Test.Hspec.QuickCheck`, so column 3
starts one space after it. The other lines are padded to match.)

## Rules

- When you add or change an import, lay out that file's whole import
  block this way, not only the line you touched. Leave files whose
  imports you don't touch alone.
- Keep the existing order of the imports.
- When a module name is added or removed, recompute the width of column 2
  and re-pad every line.
- The 80-column limit still applies. If one line of a list would pass 80
  columns, tell the user instead of breaking the alignment.
- After editing, run `fourmolu -i <file>`, and check that the import
  block is unchanged and the guards are in place.
