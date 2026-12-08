{- |
Module      : TextSpec
Description : Testing spec for the @$i(f)@ syntax
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley.eades@gmail.com

The parser and 'show' agree on the @$i(f)@ syntax and its escapes.
-}
module Data.HoleyExp.TextSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.HoleyExp.Text
import Data.Text              qualified as DT
import Numeric.Natural        (Natural)
import Test.Helpers           (UnitTest (..),
                               parseTest,
                               testParseHExp,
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
                               (===))
import Test.QuickCheck.HExp   (genHExp)
import Test.QuickCheckHelpers (atLeast,
                               covering)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        prop "parseHExp . show round-trips" $
            forAll genSyntaxParts prop_showRoundTrip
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

-- | Parse the input with 'testParseHExp'.
parses
    :: Text
    -> Maybe (HExp Text Text)
    -> UnitTest (Maybe (HExp Text Text))
parses s r = UnitTest{test_output = parseTest testParseHExp s, test_result = r}

-- | Hole 1, filled with the input.
filledAs :: Text -> Maybe (HExp Text Text)
filledAs = Just . filled 1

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
        (parseHExp (DT.pack (show e')) === Right e')
  where
    e' :: HExp Text Text
    e' = fmap nonEmpty (e +> chunk s +> filled i f)

    nonEmpty :: Text -> Text
    nonEmpty t = if DT.null t then "x" else t

    has :: String -> Text -> Bool
    has cs = DT.any (`elem` cs)
