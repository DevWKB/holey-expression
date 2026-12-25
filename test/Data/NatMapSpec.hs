{- |
Module      : NatMapSpec
Description : Testing spec for Data.NatMap
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

The map checked against `Data.Map` as a model, and `subset` and `diff`
checked against a model.
-}
module Data.NatMapSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.Map               (Map)
import Data.Map               qualified as Map
import Data.NatMap            (NatMap,
                               diff,
                               subset)
import Data.NatMap            qualified as NatMap
import Data.Set               qualified as Set
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Arbitrary (arbitrary),
                               Gen,
                               Property,
                               forAll,
                               listOf,
                               oneof,
                               (===))
import Test.QuickCheck.HExp   (genHoleIndex,
                               topBitIndex)
import Test.QuickCheckHelpers (atLeast,
                               covering,
                               genListPair)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "NatMap" $ do
        describe "QuickCheck properties:" $ do
            prop "agrees with Data.Map" $
                forAll (listOf genStep) prop_model
        describe "Unit Tests:" $ do
            it "show lists the Word keys in ascending order" $
                show (NatMap.fromList [(maxBound, 2), (0, 1 :: Int)])
                    `shouldBe` "fromList [(0,1),("
                        <> show (maxBound :: Word)
                        <> ",2)]"
            it "show parenthesizes under an application" $
                show (Just (NatMap.singleton 0 (1 :: Int)))
                    `shouldBe` "Just (fromList [(0,1)])"
            it "maps built in different ways are equal" $
                NatMap.fromList [(0, 1), (topBitIndex, 2)]
                    `shouldBe` NatMap.insert
                        topBitIndex
                        2
                        (NatMap.singleton 0 one)
            it "maps with different values are not equal" $
                NatMap.singleton topBitIndex one
                    `shouldNotBe` NatMap.singleton topBitIndex 2
            it "fromList keeps a repeated key's last value" $
                NatMap.fromList [(5, 1), (3, 2), (5, 3)] NatMap.!? 5
                    `shouldBe` Just (3 :: Int)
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
                diff [3, 1, 3] [] `shouldBe` ([3, 1, 3] :: [Word])
            it "diff [] ys is []" $
                diff [] [1, 2] `shouldBe` ([] :: [Word])
            it "[] is a subset of anything" $
                subset ([] :: [Word]) [1, 2] `shouldBe` True
            it "nothing but [] is a subset of []" $
                subset [1 :: Word] [] `shouldBe` False
  where
    one :: Int
    one = 1

-- | One step on a map, applied to a t`NatMap` and to its model alike.
data MapStep
    = InsertStep Word Int
    | DeleteStep Word
    | UnionStep [(Word, Int)]
    | -- | Keep the keys up to the bound.
      FilterStep Word
    | -- | Add the number to every value.
      FmapStep Int
    deriving (Show)

genStep :: Gen MapStep
genStep =
    oneof
        [ InsertStep <$> genHoleIndex <*> arbitrary
        , DeleteStep <$> genHoleIndex
        , UnionStep <$> listOf ((,) <$> genHoleIndex <*> arbitrary)
        , FilterStep <$> genHoleIndex
        , FmapStep <$> arbitrary
        ]

stepMap :: NatMap Int -> MapStep -> NatMap Int
stepMap natMap = \case
    InsertStep key value -> NatMap.insert key value natMap
    DeleteStep key -> NatMap.delete key natMap
    UnionStep entries -> NatMap.union natMap (NatMap.fromList entries)
    FilterStep bound -> NatMap.filterKeys (<= bound) natMap
    FmapStep offset -> fmap (+ offset) natMap

stepModel :: Map Word Int -> MapStep -> Map Word Int
stepModel model = \case
    InsertStep key value -> Map.insert key value model
    DeleteStep key -> Map.delete key model
    UnionStep entries -> Map.union model (Map.fromList entries)
    FilterStep bound -> Map.filterWithKey (\key _ -> key <= bound) model
    FmapStep offset -> fmap (+ offset) model

-- | Every key a step names.
stepKeys :: MapStep -> [Word]
stepKeys = \case
    InsertStep key _ -> [key]
    DeleteStep key -> [key]
    UnionStep entries -> map fst entries
    FilterStep bound -> [bound]
    FmapStep _ -> []

prop_model :: [MapStep] -> Property
prop_model steps =
    covering
        [ atLeast
            24
            "a key with its top bit set"
            (any (>= topBitIndex) . Map.keys)
        , atLeast 35 "3+ entries" ((>= 3) . Map.size)
        ]
        model
        $ ( show natMap
          , NatMap.keys natMap
          , NatMap.size natMap
          , NatMap.null natMap
          , map (natMap NatMap.!?) probes
          , map (`NatMap.member` natMap) probes
          )
            === ( show model
                , Map.keys model
                , Map.size model
                , Map.null model
                , map (`Map.lookup` model) probes
                , map (`Map.member` model) probes
                )
  where
    natMap :: NatMap Int
    natMap = foldl stepMap NatMap.empty steps

    model :: Map Word Int
    model = foldl stepModel Map.empty steps

    probes :: [Word]
    probes = 0 : maxBound : concatMap stepKeys steps

-- | Two lists over a few values, so that their elements collide.
genNatPair :: Gen ([Word], [Word])
genNatPair = genListPair [0 .. 9]

prop_subsetModel :: ([Word], [Word]) -> Property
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

prop_subsetAppend :: ([Word], [Word]) -> Property
prop_subsetAppend pair@(xs, ys) =
    covering
        [atLeast 15 "a strict extension" (\(a, b) -> not (subset (a <> b) a))]
        pair
        (subset xs (xs <> ys) === True)

prop_diffModel :: ([Word], [Word]) -> Property
prop_diffModel pair@(xs, ys) =
    covering
        [ atLeast 30 "removes an element" (const removes)
        , atLeast 25 "keeps two or more elements" (const keeps)
        , atLeast 25 "removes and keeps" (const (removes && keeps))
        ]
        pair
        (diff xs ys === model)
  where
    model :: [Word]
    model = [x | x <- xs, x `notElem` ys]

    removes, keeps :: Bool
    removes = length model < length xs
    keeps = length model >= 2
