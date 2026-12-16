{- |
Module      : GeneratorsSpec
Description : The generators make non-trivial expressions
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

Coverage checks on each generator's own output, so that a generator that
drifts towards trivial data fails the test run.
-}
module Data.HoleyExp.GeneratorsSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.HoleyExp.Text
import Data.List              (nub)
import Data.Text              qualified as DT
import Test.Helpers           (chunkTexts,
                               occurrences)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Gen)
import Test.QuickCheck.HExp   (genHExp,
                               genLinear,
                               genLinearDelimited,
                               genPluggedHExp,
                               genReachable,
                               genSomePluggedHExp)
import Test.QuickCheckHelpers (Check,
                               atLeast,
                               nonTrivial)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = describe "QuickCheck properties:" $ describe "generators" $ do
    prop "genHExp" $
        nonTrivial
            (genHExp :: Gen (HExp Text Text))
            [ atLeast 50 "has an empty hole" (not . null . emptyHoles)
            , atLeast 50 "has a filled hole" (not . null . filledHoles)
            , holes 50 2
            , shortChunk 40
            , adjacent 40
            , largeIndex 33
            ]
    prop "genPluggedHExp" $
        nonTrivial
            (genPluggedHExp :: Gen (HExp Text Text))
            [ atLeast 50 "has a plugged hole" (not . null . pluggedHoles)
            , holes 50 2
            , shortChunk 40
            ]
    prop "genSomePluggedHExp" $
        nonTrivial
            (genSomePluggedHExp :: Gen (HExp Text Text))
            [ atLeast 20 "has an empty hole" (not . null . emptyHoles)
            , atLeast 20 "has a filled hole" (not . null . filledHoles)
            , atLeast 50 "has a plugged hole" (not . null . pluggedHoles)
            , allKinds 8
            , shortChunk 40
            ]
    prop "genLinear" $
        nonTrivial
            (genLinear :: Gen (HExp Text Text))
            [allKinds 40, holes 30 8, shortChunk 40, adjacent 40]
    prop "genLinearDelimited" $
        nonTrivial
            (genLinearDelimited :: Gen (HExp Text Text))
            [allKinds 40, holes 30 8, shortChunk 40, adjacent 40]
    prop "genReachable" $
        nonTrivial
            (genReachable :: Gen (HExp Text Text))
            [ allKinds 12
            , holes 30 4
            , atLeast 4 "8+ distinct indices" distinct8
            , shortChunk 20
            , adjacent 40
            , largeIndex 27
            ]

-- | An index of 2^63 or more beside a smaller one, where a key conversion
-- that wraps or drops bits makes indices collide.
largeIndex :: Double -> Check (HExp Text Text)
largeIndex minimumRate =
    (minimumRate, "an index >= 2^63 and a smaller one", both . occurrences)
  where
    both :: [HoleIndex] -> Bool
    both indices = any (>= middle) indices && any (< middle) indices

    middle :: HoleIndex
    middle = 2 ^ (63 :: Int)

distinct8 :: HExp Text Text -> Bool
distinct8 = (>= 8) . length . nub . occurrences

holes :: Double -> Int -> Check (HExp Text Text)
holes p n = (p, show n <> "+ holes", (>= n) . length . occurrences)

allKinds :: Double -> Check (HExp Text Text)
allKinds p = (p, "empty, filled and plugged holes", kinds)
  where
    kinds :: HExp Text Text -> Bool
    kinds e =
        not (null (emptyHoles e))
            && not (null (filledHoles e))
            && not (null (pluggedHoles e))

shortChunk :: Double -> Check (HExp Text Text)
shortChunk p = (p, "a chunk of 1-3 characters", any short . chunkTexts)
  where
    short :: Text -> Bool
    short c = DT.length c >= 1 && DT.length c <= 3

-- | Two holes next to each other, in one run.
adjacent :: Double -> Check (HExp Text Text)
adjacent p = (p, "adjacent holes", run)
  where
    run :: HExp Text Text -> Bool
    run (Compose _ hs t) = length hs >= 2 || run t
    run _ = False
