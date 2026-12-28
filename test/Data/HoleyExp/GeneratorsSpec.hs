{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeApplications #-}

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
import Data.Bits              (FiniteBits)
import Data.HoleyExp.Text
import Data.Int               (Int16,
                               Int32,
                               Int64,
                               Int8)
import Data.List              (nub)
import Data.Maybe             (isJust)
import Data.Set               qualified as Set
import Data.Text              qualified as DT
import Data.Word              (Word16,
                               Word32,
                               Word64,
                               Word8)
import Test.Helpers           (MatchRun (expRunSchema),
                               MatchedView (matchedRun),
                               chunkTexts,
                               expParts,
                               firstEmptyAmbiguous,
                               genWithViews,
                               hasPluggedHole,
                               isEmptyPart,
                               matchedViewOf,
                               occurrences,
                               schemaPieces,
                               shrinkSchema)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Gen,
                               Property,
                               arbitraryBoundedIntegral,
                               choose,
                               counterexample,
                               forAll,
                               getSize,
                               oneof,
                               property,
                               sized,
                               (.&&.),
                               (===))
import Test.QuickCheck.HExp   (atRandomSize,
                               genHExp,
                               genIndexPool,
                               genLargeIndex,
                               genLinear,
                               genLinearDelimited,
                               genNearTopBit,
                               genPluggedHExp,
                               genReachable,
                               genSomePluggedHExp,
                               hasTopBitSet,
                               topBit,
                               topBitIndex)
import Test.QuickCheckHelpers (Check,
                               allNonEmptySplits,
                               allNonEmptySplitsCount,
                               allSplits,
                               allSplitsCount,
                               atLeast,
                               covering,
                               genAlphabetOrAnyText,
                               genAnyText,
                               genBiasedText,
                               genNonEmptySplits,
                               genSplits,
                               genTextOver,
                               mostSplitsChecked,
                               nonTrivial)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec =
    generators
        >> shrinking
        >> textGenerators
        >> topBits
        >> firstEmptyAmbiguities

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
    prop "atRandomSize" $
        forAll (sized (\size -> (,) size <$> atRandomSize getSize)) $
            \sizeAndDrawn@(size, drawnSize) ->
                covering
                    [ atLeast 24 "at most 3" ((<= 3) . snd)
                    , atLeast 11 "above half the size" $ \(fullSize, drawn) ->
                        drawn > fullSize `div` 2
                    , atLeast 15 "between 4 and half the size" $
                        \(fullSize, drawn) ->
                            drawn > 3 && drawn <= fullSize `div` 2
                    ]
                    sizeAndDrawn
                    (drawnSize >= 0 && drawnSize <= size)
    prop "genIndexPool" $
        forAll ((,) <$> getSize <*> genIndexPool) $
            \sizeAndPool@(size, indexPool) ->
                covering
                    [ atLeast 18 "a single index" ((== 1) . length . snd)
                    , atLeast 23 "4+ indices" ((>= 4) . length . snd)
                    , atLeast
                        24
                        "an index with its top bit set and a smaller one"
                        (mixesTopBit . snd)
                    ]
                    sizeAndPool
                    ( not (null indexPool)
                        && length indexPool <= max 1 size
                    )
    prop "genWithViews" $
        forAll genWithViews $ \originAndView ->
            covering
                [atLeast 25 "from the matcher" (isJust . matchedViewOf . fst)]
                originAndView
                ( not
                    (any startsAmbiguous (matchedViewOf (fst originAndView)))
                )

-- | The schema shrinker of 'Test.Helpers', on every expression the public
-- API builds. Every candidate is checked, and an expression has several for
-- each character, so that property draws each expression at a random size.
shrinking :: Spec
shrinking = describe "QuickCheck properties:" $ describe "shrinking" $ do
    prop "the parts of an expression compose to it" $
        forAll genReachable $ \expression ->
            covering
                shrinkingChecks
                expression
                (showAST (mconcat (expParts expression)) === showAST expression)
    prop "a shrunk expression is another one, and no larger" $
        forAll (atRandomSize genReachable) $ \expression ->
            let
                -- The expression as it shows, its parts and its text length.
                shownWhole :: Text
                shownWhole = showAST expression
                partsWhole, lengthWhole :: Int
                partsWhole = partCount expression
                lengthWhole = textLength expression

                -- Whether a candidate is the expression again, or larger.
                notSmaller :: HExp Text Text -> Bool
                notSmaller expShrunk =
                    showAST expShrunk == shownWhole
                        || partCount expShrunk > partsWhole
                        || textLength expShrunk > lengthWhole
             in
                covering shrinkingChecks expression $
                    map showAST (filter notSmaller (shrinkSchema expression))
                        === []
  where
    -- The cases where dropping or shortening one part could change nothing.
    shrinkingChecks :: [Check (HExp Text Text)]
    shrinkingChecks =
        [ atLeast 3.5 "a filled hole repeated" (repeatsOneOf filledHoles)
        , atLeast 1.6 "a plugged hole repeated" (repeatsOneOf pluggedHoles)
        , atLeast 40 "an empty chunk" (any DT.null . chunkTexts)
        ]

    -- Whether one of the holes chosen occurs more than once.
    repeatsOneOf
        :: (HExp Text Text -> [HoleIndex]) -> HExp Text Text -> Bool
    repeatsOneOf holesOf expression =
        any (`elem` repeatedHoles expression) (holesOf expression)

    -- How many parts an expression has, empty chunks left out: joining two
    -- chunks around a dropped hole can only remove one.
    partCount :: HExp Text Text -> Int
    partCount = length . filter (not . isEmptyPart) . expParts

    -- How long an expression's chunks and fillings are together, each
    -- filling counted at every occurrence of its hole.
    textLength :: HExp Text Text -> Int
    textLength expression =
        sum
            [ DT.length literalText
            | Right literalText <- schemaPieces expression
            ]

-- | The text generators of 'Test.QuickCheckHelpers', each on an alphabet
-- or pool of any characters ('genAnyText'), the empty one included.
textGenerators :: Spec
textGenerators =
    describe "QuickCheck properties:" $ describe "text generators" $ do
        prop "genTextOver" $
            forAll (withAlphabet genTextOver) $ \alphabetAndText ->
                covering
                    [ atLeast 40 "longer than 3 characters" (longerThan 3)
                    , atLeast 2.5 "the empty alphabet" (DT.null . fst)
                    , atLeast 1.4 "the empty text of a non-empty alphabet" $
                        \(alphabet, text) ->
                            not (DT.null alphabet) && DT.null text
                    ]
                    alphabetAndText
                    ( all
                        (`DT.elem` fst alphabetAndText)
                        (DT.unpack (snd alphabetAndText))
                    )
        prop "genAlphabetOrAnyText" $
            nonTrivial
                (withAlphabet genAlphabetOrAnyText)
                [ atLeast 40 "longer than 3 characters" (longerThan 3)
                , atLeast 22 "a non-empty text of the alphabet only" $
                    \(alphabet, text) ->
                        not (DT.null text) && DT.all (`DT.elem` alphabet) text
                , atLeast 23 "a character outside the alphabet" outsideAlphabet
                ]
        prop "genBiasedText" $
            nonTrivial
                (withAlphabet genBiasedText)
                [ atLeast 40 "longer than 3 characters" (longerThan 3)
                , atLeast 43 "a character of the pool" $ \(pool, text) ->
                    DT.any (`DT.elem` pool) text
                , atLeast 45 "a character outside the pool" outsideAlphabet
                ]
        prop "allSplits" $
            listingHolds
                allSplits
                allSplitsCount
                genSplits
                collapseEmptyRuns
        prop "allNonEmptySplits" $
            listingHolds
                allNonEmptySplits
                allNonEmptySplitsCount
                genNonEmptySplits
                (filter (not . DT.null))
  where
    -- A listing of the splits of a text, checked wherever it is used: on
    -- every text whose count of splits is within 'mostSplitsChecked', the
    -- listing has exactly that many splits, all distinct, each
    -- joining back to the text and kept as it is when put in the family's
    -- form, and it holds the random split of the text, put in that form.
    -- Beyond the bound the listing is never used ('forSplitsToCheck',
    -- 'forDrawnAndListedSplits'), and would take too long to build, so
    -- there the property holds with nothing checked. That hypothesis is
    -- the use's own, so the texts are any characters of any length, a
    -- third of them drawn at a random size so that most are within it. The
    -- listing, its count, the random split of the family's whole domain,
    -- and the family's form are given in that order.
    listingHolds
        :: (Text -> [[Text]])
        -> (Int -> Integer)
        -> (Text -> Gen [Text])
        -> ([Text] -> [Text])
        -> Property
    listingHolds listSplits countSplits genSplit intoFamily =
        forAll genTextAndSplit $ \textAndSplit@(text, drawnPieces) ->
            covering
                [ atLeast 26 "listed" (isListed . fst)
                , atLeast 20 "not listed" (not . isListed . fst)
                , atLeast 7 "the empty text" (DT.null . fst)
                , atLeast 3 "listed, 8+ characters" $ \(caseText, _) ->
                    isListed caseText && DT.length caseText >= 8
                ]
                textAndSplit
                ( if isListed text
                    then listingCorrect text drawnPieces
                    else property True
                )
      where
        -- Any text, a third of the time at a random size, and a random
        -- split of it.
        genTextAndSplit :: Gen (Text, [Text])
        genTextAndSplit = do
            text <- oneof [genAnyText, genAnyText, atRandomSize genAnyText]
            (,) text <$> genSplit text

        -- Whether a text has at most the bound's number of splits.
        isListed :: Text -> Bool
        isListed text =
            countSplits (DT.length text) <= toInteger mostSplitsChecked

        -- The listing of the text is what its count, the family and the
        -- random split say.
        listingCorrect :: Text -> [Text] -> Property
        listingCorrect text drawnPieces =
            counterexample
                "the count"
                (toInteger (length splits) === countSplits (DT.length text))
                .&&. counterexample
                    "distinct"
                    (Set.size splitSet === length splits)
                .&&. counterexample
                    "each joins back, in the family"
                    ( all
                        ( \split ->
                            DT.concat split == text && intoFamily split == split
                        )
                        splits
                    )
                .&&. counterexample
                    "holds the random split"
                    (Set.member (intoFamily drawnPieces) splitSet)
          where
            -- The splits listed.
            splits :: [[Text]]
            splits = listSplits text

            -- The same, as a set.
            splitSet :: Set.Set [Text]
            splitSet = Set.fromList splits

    -- The pieces with each run of empty pieces cut to one: the form of a
    -- split 'allSplits' lists.
    collapseEmptyRuns :: [Text] -> [Text]
    collapseEmptyRuns pieces = case pieces of
        (firstPiece : secondPiece : laterPieces)
            | DT.null firstPiece && DT.null secondPiece ->
                collapseEmptyRuns (secondPiece : laterPieces)
        (piece : laterPieces) -> piece : collapseEmptyRuns laterPieces
        [] -> []

    -- An alphabet of any characters, and a text drawn over it.
    withAlphabet :: (Text -> Gen Text) -> Gen (Text, Text)
    withAlphabet genText = do
        alphabet <- genAnyText
        (,) alphabet <$> genText alphabet

    -- Whether the text is longer than the given number of characters.
    longerThan :: Int -> (Text, Text) -> Bool
    longerThan count (_, text) = DT.length text > count

    -- Whether the text holds a character the alphabet doesn't.
    outsideAlphabet :: (Text, Text) -> Bool
    outsideAlphabet (alphabet, text) =
        DT.any (`notElem` DT.unpack alphabet) text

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
    , mixesTopBit . occurrences
    )

-- | Whether one index has its top bit set and another hasn't.
mixesTopBit :: [HoleIndex] -> Bool
mixesTopBit indices =
    any hasTopBitSet indices && not (all hasTopBitSet indices)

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

-- | 'genNearTopBit', 'hasTopBitSet' and 'topBit' at each of base's
-- fixed-width types, 'genLargeIndex', and 'hasTopBitSet' at a few values.
topBits :: Spec
topBits = describe "top bit" $ do
    describe "At each width:" $ do
        widthChecks "Word8" (genNearTopBit :: Gen Word8)
        widthChecks "Word16" (genNearTopBit :: Gen Word16)
        widthChecks "Word32" (genNearTopBit :: Gen Word32)
        widthChecks "Word64" (genNearTopBit :: Gen Word64)
        widthChecks "HoleIndex" (genNearTopBit :: Gen HoleIndex)
        widthChecks "Int8" (genNearTopBit :: Gen Int8)
        widthChecks "Int16" (genNearTopBit :: Gen Int16)
        widthChecks "Int32" (genNearTopBit :: Gen Int32)
        widthChecks "Int64" (genNearTopBit :: Gen Int64)
        widthChecks "Int" (genNearTopBit :: Gen Int)
    describe "QuickCheck properties:" $ do
        prop "genLargeIndex" $ nonTrivial genLargeIndex largeIndexRegions
    describe "Unit Tests:" $ do
        it "hasTopBitSet is false just below the top bit" $
            hasTopBitSet (topBitIndex - 1) `shouldBe` False
        it "hasTopBitSet is true at the top bit" $
            hasTopBitSet topBitIndex `shouldBe` True
        it "hasTopBitSet is true at Int8 -1" $
            hasTopBitSet (-1 :: Int8) `shouldBe` True
        it "hasTopBitSet is false at Int8 0" $
            hasTopBitSet (0 :: Int8) `shouldBe` False

-- | The checks at one width: 'genNearTopBit' stays near the top bit and
-- @maxBound@ ('nearTopBit'), 'hasTopBitSet' agrees with its oracle
-- ('topBitSetAgrees'), and 'topBit' is the value whose only set bit is
-- the top bit, computed without 'bit' ('onlyTopBitSet'). The name of the
-- width labels all three. @word@ is the fixed-width type, signed or
-- unsigned.
widthChecks
    :: forall word
     . (FiniteBits word, Bounded word, Integral word, Show word)
    => String
    -> Gen word
    -> Spec
widthChecks widthName nearGenerator = do
    prop ("genNearTopBit at " <> widthName) $ nearTopBit nearGenerator
    prop ("hasTopBitSet at " <> widthName) $ topBitSetAgrees nearGenerator
    it ("topBit at " <> widthName) $
        toInteger (topBit @word) `shouldBe` onlyTopBitSet @word

-- | The least and the greatest value of a fixed-width type, as integers.
-- @word@ is the fixed-width type, signed or unsigned.
integerBounds
    :: forall word. (Bounded word, Integral word) => (Integer, Integer)
integerBounds = (toInteger (minBound :: word), toInteger (maxBound :: word))

-- | The value whose only set bit is the top bit, as an integer, computed
-- from @minBound@ and @maxBound@ rather than from 'bit': the least value
-- of a signed type, and half the greatest, plus one, of an unsigned one.
-- @word@ is the fixed-width type, signed or unsigned.
onlyTopBitSet :: forall word. (Bounded word, Integral word) => Integer
onlyTopBitSet
    | smallest < 0 = smallest
    | otherwise = largest `div` 2 + 1
  where
    -- The least and the greatest value of the type, as integers.
    smallest :: Integer
    largest :: Integer
    (smallest, largest) = integerBounds @word

-- | 'hasTopBitSet' agrees with an oracle that uses neither 'testBit' nor
-- 'topBit': the type has 2^n values, a value's bit pattern is its
-- remainder modulo 2^n, and the top bit is set when that remainder is at
-- least 2^(n-1). The values are any of the type, near the top bit or
-- @maxBound@ (the given generator), or 1 or 2 below the top bit: the edge
-- where a test off by one fails, which a uniform draw reaches with chance
-- 2 / 2^n. @word@ is the fixed-width type, signed or unsigned.
topBitSetAgrees
    :: forall word
     . (FiniteBits word, Bounded word, Integral word, Show word)
    => Gen word
    -> Property
topBitSetAgrees nearGenerator =
    forAll genValue $ \value ->
        covering
            [ atLeast 16 "top bit set" hasTopBitSet
            , atLeast 24 "top bit clear" (not . hasTopBitSet)
            , atLeast 16 "1 or 2 below the top bit" justBelowTopBit
            ]
            value
            (hasTopBitSet value === remainderInTopHalf value)
  where
    -- Any value of the type, one near the top bit or maxBound, or one just
    -- below the top bit.
    genValue :: Gen word
    genValue =
        oneof
            [ arbitraryBoundedIntegral
            , nearGenerator
            , (topBit -) . fromIntegral <$> choose (1, 2 :: Int)
            ]

    -- The least and the greatest value of the type, as integers.
    smallest :: Integer
    largest :: Integer
    (smallest, largest) = integerBounds @word

    -- The number of values of the type: 2^n.
    valueCount :: Integer
    valueCount = largest - smallest + 1

    -- The value's bit pattern, as a natural number below 2^n.
    remainderOf :: word -> Integer
    remainderOf value = toInteger value `mod` valueCount

    -- Whether the value's bit pattern is in the upper half: the oracle.
    remainderInTopHalf :: word -> Bool
    remainderInTopHalf value = remainderOf value >= halfCount

    -- Whether the value's bit pattern is 1 or 2 below the upper half.
    justBelowTopBit :: word -> Bool
    justBelowTopBit value =
        remainderOf value `elem` [halfCount - 2, halfCount - 1]

    -- Half the number of values: the bit pattern of the top bit alone.
    halfCount :: Integer
    halfCount = valueCount `div` 2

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
    nearAnEnd index = hasTopBitSet index && not (inUpperGap index)

    -- Above 100, just past the largest size QuickCheck draws by default,
    -- so that only 'genLargeIndex' reaches it, and below the top bit.
    inLowerGap :: HoleIndex -> Bool
    inLowerGap index = index > 100 && not (hasTopBitSet index)

    -- Above the top bit by more than 2, and below @maxBound@ by more
    -- than 2.
    inUpperGap :: HoleIndex -> Bool
    inUpperGap index = index > topBitIndex + 2 && index < maxBound - 2

-- | Each value of a generator is at most 2 above the value whose only set
-- bit is the top bit, or at most 2 below @maxBound@, and both happen often.
-- That value is computed from @minBound@ and @maxBound@
-- ('onlyTopBitSet'), not taken from 'topBit', so that a wrong 'topBit'
-- fails here unless it wraps into both ends (@maxBound@ at a signed
-- type); 'widthChecks' checks 'topBit' itself. @word@ is the fixed-width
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
    -- The greatest value of the type, as an integer.
    largest :: Integer
    (_, largest) = integerBounds @word

    -- Whether the value is at most 2 above the top bit.
    aboveTopBit :: word -> Bool
    aboveTopBit = withinTwoAbove (onlyTopBitSet @word) . toInteger

    -- Whether the value is at most 2 below the greatest value.
    belowMaxBound :: word -> Bool
    belowMaxBound = withinTwoAbove (largest - 2) . toInteger

    -- Whether the candidate is the lowest value or at most 2 above it.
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
