{-# LANGUAGE TypeApplications #-}

{- |
Module      : TextSpec
Description : Testing spec for the @$i(f)@ syntax
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

The parser and 'show' agree on the @$i(f)@ syntax, its escapes and the
filling parsers.
-}
module Data.HoleyExp.TextSpec (spec) where

{- FOURMOLU_DISABLE -}
import Control.Monad          (guard)
import Data.Char              (isDigit)
import Data.Either            (isLeft)
import Data.Either.Extra      (eitherToMaybe)
import Data.HoleyExp.Text
import Data.Maybe             (fromMaybe,
                               isJust,
                               isNothing,
                               mapMaybe)
import Data.Text              qualified as DT
import Numeric.Natural        (Natural)
import Test.Helpers           (UnitTest (..),
                               observeFold,
                               parseTest,
                               rejectZFold,
                               test_case)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Arbitrary (arbitrary),
                               Gen,
                               Property,
                               checkCoverage,
                               choose,
                               counterexample,
                               cover,
                               elements,
                               forAll,
                               frequency,
                               listOf,
                               (.&&.),
                               (===))
import Test.QuickCheck.HExp   (genHExp)
import Test.QuickCheckHelpers (atLeast,
                               covering,
                               genSplits)
import Text.Read              (readMaybe)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        prop "parseHExp . show round-trips" $
            forAll genSyntaxParts prop_showRoundTrip
        prop "Int fillings round-trip" $
            forAll genHExp prop_intRoundTrip
        prop "Double fillings round-trip" $
            forAll genScaledDoubles prop_doubleRoundTrip
        describe "filling folds" $ do
            prop "Text: the fold laws" $
                forAll genFoldInput (prop_foldLaws textFold)
            prop "Int: the fold laws" $
                forAll genFoldInput (prop_foldLaws (instanceFold @Int))
            prop "Double: the fold laws" $
                forAll genFoldInput (prop_foldLaws (instanceFold @Double))
            prop "a fold that rejects early: the fold laws" $
                forAll genFoldInput (prop_foldLaws rejectZFold)
            prop "Int agrees with its oracle" $
                forAll genNumberText prop_intOracle
            prop "Double agrees with readMaybe" $
                forAll genNumberText prop_doubleOracle
    describe "Unit Tests:" $ do
        describe "Chunk escapes:" $ do
            test_case "\\$ is $" $ parses "a\\$b" (Just "a$b")
            test_case "\\\\ is \\" $ parses "a\\\\b" (Just "a\\b")
            test_case "\\( and \\) are ( and )" $
                parses "a\\(b\\)" (Just "a(b)")
            test_case "( and ) need no escape" $ parses "a(b)" (Just "a(b)")
            test_case "' is ordinary" $ parses "it's" (Just "it's")
        describe "Filling escapes:" $ do
            test_case "\\) is )" $ parses "$1(a\\)b)" (filledAs "a)b")
            test_case "\\( is (" $ parses "$1(a\\(b)" (filledAs "a(b")
            test_case "\\$ is $" $ parses "$1(a\\$b)" (filledAs "a$b")
            test_case "\\\\ is \\" $ parses "$1(a\\\\b)" (filledAs "a\\b")
            test_case "{ and } are ordinary" $
                parses "$1(a{b})" (filledAs "a{b}")
            test_case "' is ordinary" $ parses "$1(it's)" (filledAs "it's")
        describe "Bad escapes:" $ do
            test_case "\\' is not an escape" $ parses "a\\'b" Nothing
            test_case "\\{ is not an escape" $ parses "$1(\\{)" Nothing
            test_case "$ in a filling needs \\" $ parses "$1(a$b)" Nothing
        describe "show:" $ do
            test_case "escapes chunks and fillings" test_showEscapes
        describe "Int fillings:" $ do
            test_case "-3" $ parsesInt "$1(-3)" (filledAs (-3))
            test_case "maxBound" $
                parsesInt "$1(9223372036854775807)" (filledAs maxBound)
            test_case "12x is rejected" $ parsesInt "$1(12x)" Nothing
            test_case "abc is rejected" $ parsesInt "$1(abc)" Nothing
            test_case "+3 is rejected" $ parsesInt "$1(+3)" Nothing
            test_case "out of range is rejected" $
                parsesInt "$1(99999999999999999999)" Nothing
        describe "Double fillings:" $ do
            test_case "3" $ parsesDouble "$1(3)" (filledAs 3)
            test_case "-3.0" $ parsesDouble "$1(-3.0)" (filledAs (-3))
            test_case "1.0e-2" $ parsesDouble "$1(1.0e-2)" (filledAs 0.01)
            test_case "1.5e7" $ parsesDouble "$1(1.5e7)" (filledAs 1.5e7)
            test_case "1.5x is rejected" $ parsesDouble "$1(1.5x)" Nothing
            test_case ". is rejected" $ parsesDouble "$1(.)" Nothing
            test_case ".5 is rejected" $ parsesDouble "$1(.5)" Nothing
            test_case "5. is rejected" $ parsesDouble "$1(5.)" Nothing
            test_case "+3 is rejected" $ parsesDouble "$1(+3)" Nothing
            test_case "Infinity is rejected" $
                parsesDouble "$1(Infinity)" Nothing
        describe "Filling fold messages:" $ do
            test_case "Int" test_intMessages
            test_case "Double" test_doubleMessages

-- | Parse the input with 'hExpParser'.
parsesAs
    :: (HoleFilling Text f)
    => Text
    -> Maybe (HExp Text f)
    -> UnitTest (Maybe (HExp Text f))
parsesAs s r = UnitTest{test_output = parseTest hExpParser s, test_result = r}

parses :: Text -> Maybe (HExp Text Text) -> UnitTest (Maybe (HExp Text Text))
parses = parsesAs

parsesInt :: Text -> Maybe (HExp Text Int) -> UnitTest (Maybe (HExp Text Int))
parsesInt = parsesAs

parsesDouble
    :: Text
    -> Maybe (HExp Text Double)
    -> UnitTest (Maybe (HExp Text Double))
parsesDouble = parsesAs

-- | Hole 1, filled with the input.
filledAs :: f -> Maybe (HExp Text f)
filledAs = Just . filled 1

-- | 'show' parses back to the same expression.
roundTrips :: (HoleFilling Text f) => HExp Text f -> Property
roundTrips e = parseHExp (DT.pack (show e)) === Right e

-- | The fillings of the filled holes.
fillings :: HExp Text f -> [f]
fillings e = mapMaybe (fillingInHole e) (filledHoles e)

test_showEscapes :: UnitTest Text
test_showEscapes =
    UnitTest
        { test_output = DT.pack (show e)
        , test_result = "a\\$b\\\\c$1(x\\)y)"
        }
  where
    e :: HExp Text Text
    e = "a$b\\c" +> filled 1 "x)y"

-- | Text biased to the characters the syntax escapes.
genSyntaxText :: Gen Text
genSyntaxText =
    DT.pack <$> listOf (frequency [(1, elements "$()\\"), (2, arbitrary)])

-- | An expression, then a chunk and a filled hole made of 'genSyntaxText'.
genSyntaxParts :: Gen (HExp Text Text, Text, Natural, Text)
genSyntaxParts =
    (,,,) <$> genHExp <*> genSyntaxText <*> arbitrary <*> genSyntaxText

-- | A filled hole with an empty filling shows as @$i()@, an empty hole, and
-- 'genHExp' gives no plugged holes, so every expression here can round-trip.
prop_showRoundTrip :: (HExp Text Text, Text, Natural, Text) -> Property
prop_showRoundTrip parts@(e, s, i, f) =
    covering
        [ atLeast 35 "chunk has $ or \\" (\(_, s', _, _) -> has "$\\" s')
        , atLeast 30 "filling has ( or )" (\(_, _, _, f') -> has "()" f')
        , atLeast 35 "filling has $ or \\" (\(_, _, _, f') -> has "$\\" f')
        , atLeast 45 "2+ holes" (\(x, _, _, _) -> not (null (allHoles x)))
        ]
        parts
        (roundTrips e')
  where
    e' :: HExp Text Text
    e' = fmap nonEmpty (e +> chunk s +> filled i f)

    nonEmpty :: Text -> Text
    nonEmpty t = if DT.null t then "x" else t

    has :: String -> Text -> Bool
    has cs = DT.any (`elem` cs)

prop_intRoundTrip :: HExp Text Int -> Property
prop_intRoundTrip e =
    covering
        [ atLeast 45 "a filled hole" (not . null . filledHoles)
        , atLeast 35 "a negative filling" (any (< 0) . fillings)
        ]
        e
        (roundTrips e)

-- | Doubles, all scaled by one factor, so that 'show' prints both positive and
-- negative exponents.
genScaledDoubles :: Gen (HExp Text Double)
genScaledDoubles = do
    k <- elements [1, 1e-5, 1e9]
    fmap (* k) <$> genHExp

prop_doubleRoundTrip :: HExp Text Double -> Property
prop_doubleRoundTrip e =
    covering
        [ atLeast 30 "an exponent" (any (DT.elem 'e') . shown)
        , atLeast 15 "a negative exponent" (any (DT.isInfixOf "e-") . shown)
        , atLeast 35 "a negative filling" (any (< 0) . fillings)
        ]
        e
        (roundTrips e)
  where
    shown :: HExp Text Double -> [Text]
    shown = map DT.show . fillings

-- | The instance's fold for a filling type.
instanceFold
    :: forall filling. (HoleFilling Text filling) => FillingFold filling
instanceFold =
    fromMaybe
        (wholeFold (const (Left "no fillingFold")))
        (fillingFold @Text @filling)

-- | A text, the same text cut into pieces, and more text to read after it.
-- The characters make numbers, near misses and rejections.
genFoldInput :: Gen (Text, [Text], Text)
genFoldInput = do
    text <- genNumberText
    pieces <- genSplits text
    more <- genNumberText
    pure (text, pieces, more)

-- | Texts for the number folds: valid numbers, numbers at the edge of
-- 'Int', and texts over number characters. It leaves out what 'read' alone
-- accepts (spaces, parentheses, hex), so 'readMaybe' is an oracle.
genNumberText :: Gen Text
genNumberText =
    frequency
        [ (3, DT.pack <$> listOf (elements "0189-.eE+az"))
        , (1, DT.show <$> (arbitrary :: Gen Int))
        , (1, DT.show <$> (arbitrary :: Gen Double))
        , (1, DT.show <$> nearIntBounds)
        ]
  where
    -- Within 3 of 'minBound' or 'maxBound', on either side.
    nearIntBounds :: Gen Integer
    nearIntBounds = do
        bound <- elements (map toInteger [minBound :: Int, maxBound])
        offset <- choose (-3, 3)
        pure (bound + offset)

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

prop_intOracle :: Text -> Property
prop_intOracle text =
    checkCoverage
        . cover 15 (isJust expected) "accepted"
        . cover 35 (isNothing expected) "rejected"
        $ eitherToMaybe (runFold (instanceFold @Int) text) === expected
  where
    expected :: Maybe Int
    expected = do
        let digits :: Text
            digits = fromMaybe text (DT.stripPrefix "-" text)
        guard (not (DT.null digits) && DT.all isDigit digits)
        value <- readMaybe @Integer (DT.unpack text)
        guard (value >= toInteger (minBound :: Int))
        guard (value <= toInteger (maxBound :: Int))
        pure (fromInteger value)

prop_doubleOracle :: Text -> Property
prop_doubleOracle text =
    checkCoverage
        . cover 30 (isJust expected) "accepted"
        . cover 20 (isNothing expected) "rejected"
        $ eitherToMaybe (runFold (instanceFold @Double) text) === expected
  where
    expected :: Maybe Double
    expected = readMaybe (DT.unpack text)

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
