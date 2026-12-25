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
import Data.Int               (Int8)
import Data.List              (nub)
import Data.Maybe             (isJust)
import Data.Text              qualified as DT
import Data.Word              (Word16,
                               Word32,
                               Word8)
import Test.Helpers           (MatchRun (expRunSchema),
                               MatchedView (matchedRun),
                               chunkTexts,
                               firstEmptyAmbiguous,
                               genWithViews,
                               hasPluggedHole,
                               matchedViewOf,
                               occurrences)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Gen,
                               Property,
                               forAll)
import Test.QuickCheck.HExp   (genHExp,
                               genLargeIndex,
                               genLinear,
                               genLinearDelimited,
                               genNearTopBit,
                               genPluggedHExp,
                               genReachable,
                               genSomePluggedHExp,
                               topBit,
                               topBitIndex)
import Test.QuickCheckHelpers (Check,
                               atLeast,
                               covering,
                               nonTrivial)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = generators >> topBits >> firstEmptyAmbiguities

generators :: Spec
generators = describe "QuickCheck properties:" $ describe "generators" $ do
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
            [ atLeast 50 "has a plugged hole" hasPluggedHole
            , holes 50 2
            , shortChunk 40
            ]
    prop "genSomePluggedHExp" $
        nonTrivial
            (genSomePluggedHExp :: Gen (HExp Text Text))
            [ atLeast 20 "has an empty hole" (not . null . emptyHoles)
            , atLeast 20 "has a filled hole" (not . null . filledHoles)
            , atLeast 50 "has a plugged hole" hasPluggedHole
            , allKinds 8
            , shortChunk 40
            ]
    prop "genLinear" $
        nonTrivial
            (genLinear :: Gen (HExp Text Text))
            [ allKinds 40
            , holes 30 8
            , shortChunk 40
            , adjacent 40
            , largeIndex 34
            , indexZero 24
            , nonContiguous 41
            ]
    prop "genLinearDelimited" $
        nonTrivial
            (genLinearDelimited :: Gen (HExp Text Text))
            [ allKinds 40
            , holes 30 8
            , shortChunk 40
            , adjacent 40
            , largeIndex 34
            , indexZero 24
            , nonContiguous 41
            ]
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
    prop "genWithViews" $
        forAll genWithViews $ \originAndView ->
            covering
                [atLeast 25 "from the matcher" (isJust . matchedViewOf . fst)]
                originAndView
                ( not
                    (any startsAmbiguous (matchedViewOf (fst originAndView)))
                )

-- | Whether a match's schema has an ambiguous first empty hole, which
-- 'genWithViews' never gives.
startsAmbiguous :: MatchedView -> Bool
startsAmbiguous = firstEmptyAmbiguous . expRunSchema . matchedRun

-- | 'firstEmptyAmbiguous' on schemas built by hand, so that a wrong
-- predicate can't pass by agreeing with the generator that uses it.
firstEmptyAmbiguities :: Spec
firstEmptyAmbiguities =
    describe "firstEmptyAmbiguous" $ describe "Unit Tests:" $ do
        it "two empty holes first" $
            firstEmptyAmbiguous (empty 1 +> empty 2 +> chunk "a")
                `shouldBe` True
        it "an ambiguous hole after the first empty one" $
            firstEmptyAmbiguous
                (chunk "a" +> empty 1 +> chunk "b" +> empty 2 +> empty 3)
                `shouldBe` False
        it "a filled hole before two empty holes" $
            firstEmptyAmbiguous (filled 1 "x" +> empty 2 +> empty 3)
                `shouldBe` True
        it "first in the structure, not the lowest index" $
            firstEmptyAmbiguous (empty 5 +> chunk "a" +> empty 1 +> empty 2)
                `shouldBe` False
        it "no empty hole" $
            firstEmptyAmbiguous (chunk "a" +> filled 1 "x")
                `shouldBe` False

-- | An index with its top bit set beside a smaller one, where a key
-- conversion that wraps or drops bits makes indices collide.
largeIndex :: Double -> Check (HExp Text Text)
largeIndex minimumRate =
    ( minimumRate
    , "an index with its top bit set and a smaller one"
    , both . occurrences
    )
  where
    both :: [HoleIndex] -> Bool
    both indices =
        any (>= topBitIndex) indices && any (< topBitIndex) indices

-- | A hole at index 0, which the smallest key conversion maps to its
-- smallest key.
indexZero :: Double -> Check (HExp Text Text)
indexZero minimumRate = (minimumRate, "a hole at index 0", elem 0 . occurrences)

-- | Indices that aren't @1 .. n@ for the n distinct indices: a schema
-- numbered other than in order of counting.
nonContiguous :: Double -> Check (HExp Text Text)
nonContiguous minimumRate =
    (minimumRate, "indices other than 1 .. n", notCounted . nub . occurrences)
  where
    -- Whether the distinct indices are other than 1 up to their number.
    notCounted :: [HoleIndex] -> Bool
    notCounted indices =
        not (all (`elem` indices) [1 .. fromIntegral (length indices)])

-- | 'genNearTopBit' at each width, and 'topBit' at the fixed widths.
topBits :: Spec
topBits = describe "top bit" $ do
    describe "QuickCheck properties:" $ do
        prop "genNearTopBit at Word8" $
            nearTopBit (genNearTopBit :: Gen Word8)
        prop "genNearTopBit at Word16" $
            nearTopBit (genNearTopBit :: Gen Word16)
        prop "genNearTopBit at Word32" $
            nearTopBit (genNearTopBit :: Gen Word32)
        prop "genNearTopBit at HoleIndex" $
            nearTopBit (genNearTopBit :: Gen HoleIndex)
        prop "genNearTopBit at Int8" $
            nearTopBit (genNearTopBit :: Gen Int8)
        prop "genNearTopBit at Int" $
            nearTopBit (genNearTopBit :: Gen Int)
        prop "genLargeIndex" $ nonTrivial genLargeIndex largeIndexRegions
    describe "Unit Tests:" $ do
        it "topBit at Word8" $ topBit `shouldBe` (128 :: Word8)
        it "topBit at Word16" $ topBit `shouldBe` (32768 :: Word16)
        it "topBit at Word32" $ topBit `shouldBe` (2147483648 :: Word32)
        it "topBit at Int8 is minBound" $ topBit `shouldBe` (minBound :: Int8)

-- | The regions of the index range that 'genLargeIndex' must reach: near
-- either end of the indices with the top bit set, and the two gaps around
-- them, so that every magnitude of index is tested.
largeIndexRegions :: [Check HoleIndex]
largeIndexRegions =
    [ atLeast 25 "at most 2 from the top bit or maxBound" nearAnEnd
    , atLeast 17 "above 100 and below the top bit" inLowerGap
    , atLeast 7 "more than 2 from the top bit and maxBound" inUpperGap
    ]
  where
    -- At most 2 above the top bit, or at most 2 below @maxBound@.
    nearAnEnd :: HoleIndex -> Bool
    nearAnEnd index = index >= topBitIndex && not (inUpperGap index)

    -- Above 100, just past the largest size QuickCheck draws by default,
    -- so that only 'genLargeIndex' reaches it, and below the top bit.
    inLowerGap :: HoleIndex -> Bool
    inLowerGap index = index > 100 && index < topBitIndex

    -- Above the top bit by more than 2, and below @maxBound@ by more
    -- than 2.
    inUpperGap :: HoleIndex -> Bool
    inUpperGap index = index > topBitIndex + 2 && index < maxBound - 2

-- | Each value of a generator is at most 2 above the value whose only set
-- bit is the top bit, or at most 2 below @maxBound@, and both happen often.
-- That value is computed from @minBound@ and @maxBound@ here, not taken
-- from 'topBit', so a wrong 'topBit' fails. @word@ is the fixed-width
-- type, signed or unsigned.
nearTopBit
    :: forall word
     . (Bounded word, Integral word, Show word)
    => Gen word
    -> Property
nearTopBit generator =
    forAll generator $ \value ->
        covering
            [ atLeast 25 "at most 2 above the top bit" aboveTopBit
            , atLeast 25 "at most 2 below maxBound" belowMaxBound
            ]
            value
            (aboveTopBit value || belowMaxBound value)
  where
    smallest :: Integer
    smallest = toInteger (minBound :: word)

    largest :: Integer
    largest = toInteger (maxBound :: word)

    onlyTopBitSet :: Integer
    onlyTopBitSet
        | smallest < 0 = smallest
        | otherwise = largest `div` 2 + 1

    aboveTopBit :: word -> Bool
    aboveTopBit = withinTwoAbove onlyTopBitSet . toInteger

    belowMaxBound :: word -> Bool
    belowMaxBound = withinTwoAbove (largest - 2) . toInteger

    withinTwoAbove :: Integer -> Integer -> Bool
    withinTwoAbove lowest candidate =
        candidate >= lowest && candidate <= lowest + 2

distinct8 :: HExp Text Text -> Bool
distinct8 = (>= 8) . length . nub . occurrences

holes :: Double -> Int -> Check (HExp Text Text)
holes p n = (p, show n <> "+ holes", (>= n) . length . occurrences)

-- | An expression with holes of all three kinds, in at least the given
-- percentage of tests.
allKinds :: Double -> Check (HExp Text Text)
allKinds minimumRate =
    (minimumRate, "empty, filled and plugged holes", kinds)
  where
    -- Whether the expression has an empty, a filled and a plugged hole.
    kinds :: HExp Text Text -> Bool
    kinds expression =
        not (null (emptyHoles expression))
            && not (null (filledHoles expression))
            && hasPluggedHole expression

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
