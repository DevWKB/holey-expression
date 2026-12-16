{- |
Module      : NatSetSpec
Description : Testing spec for Data.NatSet
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

`Data.NatSet` checked against `Data.Set` as a model.
-}
module Data.NatSetSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.NatSet            (NatSet)
import Data.NatSet            qualified as S
import Data.Set               (Set)
import Data.Set               qualified as Set
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Gen,
                               Property,
                               choose,
                               forAll,
                               frequency,
                               listOf,
                               oneof,
                               (===))
import Test.QuickCheck.HExp   (genLargeIndex)
import Test.QuickCheckHelpers (atLeast,
                               covering)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec =
    describe "NatSet" $ do
        describe "QuickCheck properties:" $ do
            prop "agrees with Data.Set" $
                forAll (listOf genStep) prop_model
        describe "Unit Tests:" $ do
            it "toAscList ascends past 2^63" $
                S.toAscList (S.fromList [maxBound, 0, 2 ^ (63 :: Int), 1])
                    `shouldBe` [0, 1, 2 ^ (63 :: Int), maxBound]

-- | One step on a set, applied to a t`NatSet` and to its model alike.
data SetStep
    = InsertStep Word
    | DeleteStep Word
    | UnionStep [Word]
    | -- | Keep the `Word`s up to the bound.
      FilterStep Word
    deriving (Show)

-- | A small index most of the time, so that steps meet, or a large one.
genIndex :: Gen Word
genIndex = frequency [(3, choose (0, 9)), (1, genLargeIndex)]

genStep :: Gen SetStep
genStep =
    oneof
        [ InsertStep <$> genIndex
        , DeleteStep <$> genIndex
        , UnionStep <$> listOf genIndex
        , FilterStep <$> genIndex
        ]

stepSet :: NatSet -> SetStep -> NatSet
stepSet natSet = \case
    InsertStep index -> S.insert index natSet
    DeleteStep index -> S.delete index natSet
    UnionStep indices -> S.union natSet (S.fromList indices)
    FilterStep bound -> S.filter (<= bound) natSet

stepModel :: Set Word -> SetStep -> Set Word
stepModel model = \case
    InsertStep index -> Set.insert index model
    DeleteStep index -> Set.delete index model
    UnionStep indices -> Set.union model (Set.fromList indices)
    FilterStep bound -> Set.filter (<= bound) model

-- | Every index a step names.
stepIndices :: SetStep -> [Word]
stepIndices = \case
    InsertStep index -> [index]
    DeleteStep index -> [index]
    UnionStep indices -> indices
    FilterStep bound -> [bound]

prop_model :: [SetStep] -> Property
prop_model steps =
    covering
        [ atLeast 25 "an index >= 2^63" (any (>= 2 ^ (63 :: Int)))
        , atLeast 35 "3+ elements" ((>= 3) . Set.size)
        ]
        model
        $ ( S.toAscList natSet
          , S.size natSet
          , S.null natSet
          , map (`S.member` natSet) probes
          )
            === ( Set.toAscList model
                , Set.size model
                , Set.null model
                , map (`Set.member` model) probes
                )
  where
    natSet :: NatSet
    natSet = foldl stepSet S.empty steps

    model :: Set Word
    model = foldl stepModel Set.empty steps

    probes :: [Word]
    probes = 0 : maxBound : concatMap stepIndices steps
