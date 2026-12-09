{-# LANGUAGE TypeApplications #-}

{- |
Module      : FillingFoldsSpec
Description : Testing spec for the ready-made filling folds
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

Every fold obeys the fold laws, agrees with an oracle, and rejects a
filling as soon as no text can complete it. Every instance reads back
what it prints.
-}
module Data.HoleyExp.FillingFoldsSpec (spec) where

{- FOURMOLU_DISABLE -}
import Control.Monad          (guard)
import Data.Char              (isDigit)
import Data.Either            (isLeft)
import Data.Either.Extra      (eitherToMaybe)
import Data.HoleyExp.Text
import Data.Int               (Int8)
import Data.Maybe             (fromMaybe,
                               isJust,
                               isNothing)
import Data.Text              qualified as DT
import Data.Word              (Word8)
import Numeric.Natural        (Natural)
import Test.Helpers           (UnitTest (..),
                               observeFold,
                               rejectZFold,
                               test_case)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Arbitrary (arbitrary),
                               Gen,
                               Property,
                               arbitraryBoundedIntegral,
                               checkCoverage,
                               choose,
                               chooseInteger,
                               counterexample,
                               cover,
                               elements,
                               forAll,
                               frequency,
                               listOf,
                               vectorOf,
                               (.&&.),
                               (===))
import Test.QuickCheckHelpers (genExponentScale,
                               genSplits)
import Text.Read              (readMaybe)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        describe "the fold laws" $ do
            prop "Text" $ forAll genFoldInput (prop_foldLaws textFold)
            prop "a fold that rejects early" $
                forAll genFoldInput (prop_foldLaws rejectZFold)
        numberChecks "naturalFold" naturalFold $
            expectedIntegral False (>= 0)
        numberChecks "integerFold" integerFold $
            expectedIntegral True (const True)
        numberChecks "boundedFold @Int" (boundedFold @Int) expectedBounded
        numberChecks "boundedFold @Int8" (boundedFold @Int8) expectedBounded
        numberChecks "boundedFold @Word8" (boundedFold @Word8) expectedBounded
        numberChecks "boundedFold @Word" (boundedFold @Word) expectedBounded
        numberChecks "realFloatFold @Double" (realFloatFold @Double) $
            expectedFloat
        numberChecks "realFloatFold @Float" (realFloatFold @Float) $
            expectedFloat
        describe "an instance reads back what it prints" $ do
            prop "Int" $
                forAll arbitraryBoundedIntegral (prop_instanceRoundTrip @Int)
            prop "Word" $
                forAll arbitraryBoundedIntegral (prop_instanceRoundTrip @Word)
            prop "Natural" $
                forAll genWideInteger $ \integer ->
                    coversLongNumbers integer $
                        prop_instanceRoundTrip @Natural (naturalOf integer)
            prop "Integer" $
                forAll genWideInteger $ \integer ->
                    coversLongNumbers integer (prop_instanceRoundTrip integer)
            prop "Double" $ forAll genScaled (prop_instanceRoundTrip @Double)
            prop "Float" $ forAll genScaled (prop_instanceRoundTrip @Float)
    describe "Unit Tests:" $ do
        describe "Messages:" $ do
            test_case "Int" test_intMessages
            test_case "Double" test_doubleMessages
            test_case "Natural" test_naturalMessages
            test_case "Int8" test_int8Messages
            test_case "Word8" test_word8Messages
        describe "Long numbers:" $ do
            test_case "Integer, across blocks" test_integerBlocks
            test_case "Word8, after leading zeros" test_leadingZeros

-- | The properties of a number fold, against its oracle.
numberChecks
    :: (Eq number, Show number)
    => String
    -> FillingFold number
    -> (Text -> Maybe number)
    -> Spec
numberChecks name numberFold expected = describe name $ do
    prop "the fold laws" $ forAll genFoldInput (prop_foldLaws numberFold)
    prop "agrees with its oracle" $
        forAll genNumberText (prop_oracle numberFold expected)
    prop "rejects as soon as no text can complete it" $
        forAll genNumberText (prop_promptRejection numberFold expected)

-- | The instance's fold for a filling type.
instanceFold
    :: forall filling. (HoleFilling Text filling) => FillingFold filling
instanceFold =
    fromMaybe
        (wholeFold (const (Left "no fillingFold")))
        (fillingFold @Text @filling)

--------------------------------------------------------------------------------
-- Oracles

-- | What an integral fold reads: digits, after a @-@ if it is allowed, with
-- a value in range.
expectedIntegral
    :: (Num number) => Bool -> (Integer -> Bool) -> Text -> Maybe number
expectedIntegral allowsMinus inRange text = do
    let digits :: Text
        digits =
            if allowsMinus
                then fromMaybe text (DT.stripPrefix "-" text)
                else text
    guard (not (DT.null digits) && DT.all isDigit digits)
    value <- readMaybe @Integer (DT.unpack text)
    guard (inRange value)
    pure (fromInteger value)

-- | What 'boundedFold' reads.
expectedBounded
    :: forall number. (Integral number, Bounded number) => Text -> Maybe number
expectedBounded =
    expectedIntegral
        (smallest < 0)
        (\value -> smallest <= value && value <= largest)
  where
    smallest :: Integer
    smallest = toInteger (minBound :: number)

    largest :: Integer
    largest = toInteger (maxBound :: number)

-- | What 'realFloatFold' reads. 'genNumberText' leaves out what only 'read'
-- accepts, so 'readMaybe' is an oracle.
expectedFloat :: (Read number) => Text -> Maybe number
expectedFloat = readMaybe . DT.unpack

--------------------------------------------------------------------------------
-- Generators

-- | A text, the same text cut into pieces, and more text to read after it.
-- The characters make numbers, near misses and rejections.
genFoldInput :: Gen (Text, [Text], Text)
genFoldInput = do
    text <- genNumberText
    pieces <- genSplits text
    more <- genNumberText
    pure (text, pieces, more)

-- | Texts for the number folds: valid numbers, numbers at the edge of the
-- bounded types, long numbers, and texts over number characters. It leaves
-- out what 'read' alone accepts (spaces, parentheses, hex), so 'readMaybe' is
-- an oracle.
genNumberText :: Gen Text
genNumberText =
    frequency
        [ (3, DT.pack <$> listOf (elements "0189-.eE+az"))
        , (1, DT.show <$> (arbitrary :: Gen Int))
        , (1, DT.show <$> (genScaled :: Gen Double))
        , (1, DT.show <$> nearBounds)
        , (1, longDigits)
        ]
  where
    -- Within 3 of a bound of a type, on either side.
    nearBounds :: Gen Integer
    nearBounds = do
        bound <-
            elements
                [ toInteger (minBound :: Int)
                , toInteger (maxBound :: Int)
                , toInteger (minBound :: Int8)
                , toInteger (maxBound :: Int8)
                , toInteger (maxBound :: Word8)
                , toInteger (maxBound :: Word)
                , 0
                ]
        offset <- choose (-3, 3)
        pure (bound + offset)

    -- 15 to 45 digits, so a number fills more than one block, maybe after
    -- leading zeros.
    longDigits :: Gen Text
    longDigits = do
        sign <- elements ["", "-"]
        zeros <- elements ["", "000"]
        count <- choose (15, 45)
        digits <- vectorOf count (elements ['0' .. '9'])
        pure (sign <> zeros <> DT.pack digits)

-- | Integers of up to 46 digits, and small ones.
genWideInteger :: Gen Integer
genWideInteger =
    frequency
        [ (1, arbitrary)
        , (2, chooseInteger (negate (10 ^ (45 :: Int)), 10 ^ (45 :: Int)))
        ]

-- | The magnitude of an integer.
naturalOf :: Integer -> Natural
naturalOf = fromInteger . abs

-- | Numbers scaled so that 'show' prints both signs of exponent.
genScaled :: (Arbitrary number, Fractional number) => Gen number
genScaled = (*) <$> arbitrary <*> genExponentScale

--------------------------------------------------------------------------------
-- Properties

-- | The three fold laws: chunking doesn't matter, the empty text changes
-- nothing, and a rejection is final.
prop_foldLaws
    :: forall filling
     . (Eq filling, Show filling)
    => FillingFold filling
    -> (Text, [Text], Text)
    -> Property
prop_foldLaws holeFold (text, pieces, more) =
    checkCoverage
        . cover 45 (length pieces >= 2) "read in pieces"
        $ observeFold (foldl foldMore holeFold pieces) === observeFold afterText
            .&&. observeFold (foldMore afterText "") === observeFold afterText
            .&&. counterexample "a rejection is final" rejectionIsFinal
  where
    afterText :: FillingFold filling
    afterText = foldMore holeFold text

    rejectionIsFinal :: Bool
    rejectionIsFinal = case fillingRejected afterText of
        Nothing -> True
        Just _ ->
            isLeft (fillingSoFar afterText)
                && isJust (fillingRejected (foldMore afterText more))

-- | The fold reads what the oracle reads.
prop_oracle
    :: forall number
     . (Eq number, Show number)
    => FillingFold number
    -> (Text -> Maybe number)
    -> Text
    -> Property
prop_oracle numberFold expected text =
    checkCoverage
        . cover 6 (isJust expectedValue) "accepted"
        . cover 18 (isNothing expectedValue) "rejected"
        $ eitherToMaybe (runFold numberFold text) === expectedValue
  where
    expectedValue :: Maybe number
    expectedValue = expected text

-- | The fold rejects a text exactly when no text that follows can make it a
-- number. For the number folds, when any text can, a @0@ can.
prop_promptRejection
    :: FillingFold number -> (Text -> Maybe number) -> Text -> Property
prop_promptRejection numberFold expected text =
    checkCoverage
        . cover 6 isViable "can still make a number"
        . cover 18 (not isViable) "can't"
        $ isJust (fillingRejected (foldMore numberFold text)) === not isViable
  where
    isViable :: Bool
    isViable = isJust (expected text) || isJust (expected (text <> "0"))

-- | The property, with most numbers longer than one block of 19 digits.
coversLongNumbers :: Integer -> Property -> Property
coversLongNumbers integer =
    checkCoverage
        . cover 30 (abs integer >= 10 ^ (19 :: Int)) "more than 19 digits"

-- | Reading what 'fillingToText' prints gives the filling back.
prop_instanceRoundTrip
    :: forall filling
     . (HoleFilling Text filling, Show filling)
    => filling
    -> Property
prop_instanceRoundTrip filling =
    runFold (instanceFold @filling) (fillingToText @Text filling)
        === Right filling

--------------------------------------------------------------------------------
-- Unit tests

test_intMessages :: UnitTest [Either Text Int]
test_intMessages =
    UnitTest
        { test_output =
            map
                (runFold (instanceFold @Int))
                [ ""
                , "-"
                , "x"
                , "12x"
                , "99999999999999999999"
                , "-9223372036854775808"
                ]
        , test_result =
            [ Left "expecting '-' or a digit"
            , Left "expecting a digit"
            , Left "unexpected 'x', expecting '-' or a digit"
            , Left "unexpected 'x', expecting a digit"
            , Left "out of range for Int"
            , Right minBound
            ]
        }

test_doubleMessages :: UnitTest [Either Text Double]
test_doubleMessages =
    UnitTest
        { test_output =
            map
                (runFold (instanceFold @Double))
                ["1.", ".5", "1e", "--1", "1.5e-3", "1E+2"]
        , test_result =
            [ Left "expecting a digit"
            , Left "unexpected '.', expecting '-' or a digit"
            , Left "expecting '+', '-' or a digit"
            , Left "unexpected '-', expecting a digit"
            , Right 1.5e-3
            , Right 100
            ]
        }

test_naturalMessages :: UnitTest [Either Text Natural]
test_naturalMessages =
    UnitTest
        { test_output = map (runFold naturalFold) ["", "-", "-1", "1x", "007"]
        , test_result =
            [ Left "expecting a digit"
            , Left "unexpected '-', expecting a digit"
            , Left "unexpected '-', expecting a digit"
            , Left "unexpected 'x', expecting a digit"
            , Right 7
            ]
        }

test_int8Messages :: UnitTest [Either Text Int8]
test_int8Messages =
    UnitTest
        { test_output =
            map (runFold (boundedFold @Int8)) ["-128", "-129", "127", "128"]
        , test_result =
            [ Right minBound
            , Left "out of range for Int8"
            , Right maxBound
            , Left "out of range for Int8"
            ]
        }

test_word8Messages :: UnitTest [Either Text Word8]
test_word8Messages =
    UnitTest
        { test_output = map (runFold (boundedFold @Word8)) ["255", "256", "-0"]
        , test_result =
            [ Right maxBound
            , Left "out of range for Word8"
            , Left "unexpected '-', expecting a digit"
            ]
        }

-- | 19, 20, 38 and 39 digits: a full block, one digit past it, two full
-- blocks, and one digit past them.
test_integerBlocks :: UnitTest [Either Text Integer]
test_integerBlocks =
    UnitTest
        { test_output = map (runFold integerFold . DT.show) numbers
        , test_result = map Right numbers
        }
  where
    numbers :: [Integer]
    numbers =
        [ 10 ^ (19 :: Int) - 1
        , negate (10 ^ (19 :: Int))
        , 10 ^ (38 :: Int) - 1
        , 10 ^ (38 :: Int) + 12345
        ]

-- | Leading zeros fill a block, but the number stays in range.
test_leadingZeros :: UnitTest [Either Text Word8]
test_leadingZeros =
    UnitTest
        { test_output =
            map
                (runFold (boundedFold @Word8))
                [DT.replicate 40 "0" <> "255", DT.replicate 40 "0" <> "256"]
        , test_result = [Right maxBound, Left "out of range for Word8"]
        }
