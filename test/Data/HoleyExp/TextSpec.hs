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
import Data.HoleyExp.Text
import Data.Maybe             (mapMaybe)
import Data.Text              qualified as DT
import Test.Helpers           (UnitTest (..),
                               parseTest,
                               test_case)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Arbitrary (arbitrary),
                               Gen,
                               Property,
                               elements,
                               forAll,
                               frequency,
                               listOf,
                               oneof,
                               (===))
import Test.QuickCheck.HExp   (genHExp)
import Test.QuickCheckHelpers (atLeast,
                               covering,
                               genFiniteFloat)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        prop "parseHExp . show round-trips" $
            forAll genSyntaxParts prop_showRoundTrip
        prop "Int fillings round-trip" $
            forAll genHExp prop_intRoundTrip
        prop "Double fillings round-trip" $
            forAll genAnyDoubles prop_doubleRoundTrip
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
            test_case "a run with every kind of hole" test_showRunKinds
        describe "Int fillings:" $ do
            test_case "-3" $ parsesInt "$1(-3)" (filledAs (-3))
            test_case "maxBound" $
                parsesInt
                    ("$1(" <> DT.pack (show (maxBound :: Int)) <> ")")
                    (filledAs maxBound)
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

-- | 'show' writes each kind of hole in a run, in order: empty and filled
-- holes in the syntax, a plugged hole as its escaped filling.
test_showRunKinds :: UnitTest Text
test_showRunKinds =
    UnitTest
        { test_output = DT.pack (show runOfEveryKind)
        , test_result = "a$1()$2(f)p\\$$4()b"
        }
  where
    -- One run holding an empty, a filled, a plugged and an empty hole.
    runOfEveryKind :: HExp Text Text
    runOfEveryKind =
        "a" +> empty 1 +> filled 2 "f" +> plugged 3 "p$" +> empty 4 +> "b"

-- | Text biased to the characters the syntax escapes.
genSyntaxText :: Gen Text
genSyntaxText =
    DT.pack <$> listOf (frequency [(1, elements "$()\\"), (2, arbitrary)])

-- | An expression, then a chunk and a filled hole made of 'genSyntaxText'.
genSyntaxParts :: Gen (HExp Text Text, Text, HoleIndex, Text)
genSyntaxParts =
    (,,,) <$> genHExp <*> genSyntaxText <*> arbitrary <*> genSyntaxText

-- | A filled hole with an empty filling shows as @$i()@, an empty hole, and
-- 'genHExp' gives no plugged holes, so every expression here can round-trip.
prop_showRoundTrip :: (HExp Text Text, Text, HoleIndex, Text) -> Property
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

-- | A double that is any finite one half the time ('genFiniteFloat'), so
-- that 'show' prints both positive and negative exponents and every
-- magnitude, and QuickCheck's own otherwise.
newtype AnyDouble = AnyDouble Double

-- | Draws half the time from 'genFiniteFloat', and otherwise from
-- QuickCheck's 'Double'.
instance Arbitrary AnyDouble where
    arbitrary = AnyDouble <$> oneof [genFiniteFloat, arbitrary]

-- | Expressions whose fillings are doubles of every magnitude
-- ('AnyDouble').
genAnyDoubles :: Gen (HExp Text Double)
genAnyDoubles = fmap (\(AnyDouble value) -> value) <$> genHExp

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
