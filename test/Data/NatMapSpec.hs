{- |
Module      : NatMapSpec
Description : Testing spec for the list comparisons in Data.NatMap
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

`subset` and `diff`, checked against a model.
-}
module Data.NatMapSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.NatMap            (diff,
                               subset)
import Data.Set               qualified as Set
import Numeric.Natural        (Natural)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Gen,
                               Property,
                               forAll,
                               (===))
import Test.QuickCheckHelpers (atLeast,
                               covering,
                               genListPair)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec =
    describe "NatMap comparisons" $ do
        describe "QuickCheck properties:" $ do
            prop "subset agrees with Set.isSubsetOf" $
                forAll genNatPair prop_subsetModel
            prop "a list is a subset of any extension of it" $
                forAll genNatPair prop_subsetAppend
            prop "diff keeps the elements not in the second, in order" $
                forAll genNatPair prop_diffModel
        describe "Unit Tests:" $ do
            it "diff xs [] is xs" $
                diff [3, 1, 3] [] `shouldBe` ([3, 1, 3] :: [Natural])
            it "diff [] ys is []" $
                diff [] [1, 2] `shouldBe` ([] :: [Natural])
            it "[] is a subset of anything" $
                subset ([] :: [Natural]) [1, 2] `shouldBe` True
            it "nothing but [] is a subset of []" $
                subset [1 :: Natural] [] `shouldBe` False

-- | Two lists over a few values, so that their elements collide.
genNatPair :: Gen ([Natural], [Natural])
genNatPair = genListPair [0 .. 9]

prop_subsetModel :: ([Natural], [Natural]) -> Property
prop_subsetModel pair@(xs, ys) =
    covering
        [ atLeast 15 "a subset" (const model)
        , atLeast 25 "not a subset" (const (not model))
        ]
        pair
        (subset xs ys === model)
  where
    model :: Bool
    model = Set.fromList xs `Set.isSubsetOf` Set.fromList ys

prop_subsetAppend :: ([Natural], [Natural]) -> Property
prop_subsetAppend pair@(xs, ys) =
    covering
        [atLeast 15 "a strict extension" (\(a, b) -> not (subset (a <> b) a))]
        pair
        (subset xs (xs <> ys) === True)

prop_diffModel :: ([Natural], [Natural]) -> Property
prop_diffModel pair@(xs, ys) =
    covering
        [ atLeast 30 "removes an element" (const removes)
        , atLeast 25 "keeps two or more elements" (const keeps)
        , atLeast 25 "removes and keeps" (const (removes && keeps))
        ]
        pair
        (diff xs ys === model)
  where
    model :: [Natural]
    model = [x | x <- xs, x `notElem` ys]

    removes, keeps :: Bool
    removes = length model < length xs
    keeps = length model >= 2
