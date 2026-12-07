{- |
Module      : HExpInternalSpec
Description : Testing spec for the holey expressions API
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley.eades@gmail.com

Various properties of the holey-expressions API.
-}
module Data.HoleyExp.HExpInternalSpec (spec) where

import Data.HoleyExp.Text
import Data.Maybe (isJust, isNothing)
import Data.Text qualified as DT
import Test.QuickCheck.HExp (genPluggedHExp, genSomePluggedHExp)

import Test.Helpers (
    UnitTest (..),
    parseTest,
    test_case,
 )
import Test.Hspec
import Test.Hspec.QuickCheck (prop)
import Test.QuickCheck (
    Property,
    Testable (property),
    checkCoverage,
    cover,
    forAll,
    (.&&.),
    (===),
 )

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        describe "composition" $ do
            prop "associativity" $
                prop_associativeCompose
            prop "identity" $
                prop_identityCompose
        describe "render" $ do
            prop "agrees with show when every hole is plugged" $
                forAll genPluggedHExp prop_renderShow
            prop "FilledAsHole: Just iff no empty or filled holes" $
                forAll genSomePluggedHExp prop_renderFilledAsHole
            prop "FilledAsPlugged: Just iff no empty holes" $
                forAll genSomePluggedHExp prop_renderFilledAsPlugged
    describe "Unit Tests:" $ do
        describe "Parsing:" $ do
            describe "Holes:" $ do
                test_case "no index" test_parseFail1
                test_case "negative index" test_parseFail2
                test_case "no opening paren" test_parseFail3
                test_case "no closing paren" test_parseFail4
                test_case "non-escaped paren" test_parseFail5
                test_case "non-escaped backslash" test_parseFail6
                test_case "filling in unit hole" test_parseFail7

prop_associativeCompose
    :: HExp Text Text
    -> HExp Text Text
    -> HExp Text Text
    -> Property
prop_associativeCompose t1 t2 t3 =
    property $
        t1 +> (t2 +> t3) == (t1 +> t2) +> t3

prop_identityCompose
    :: HExp Text Text
    -> Property
prop_identityCompose t =
    property $
        (mempty +> t) == t && (t +> mempty) == t

prop_renderShow :: HExp Text Text -> Property
prop_renderShow e =
    agrees FilledAsHole .&&. agrees FilledAsPlugged
  where
    agrees :: FilledAs -> Property
    agrees m = (toText <$> render m e) === Just (DT.pack (show e))

-- | Checks that both outcomes of 'render' are exercised.
coverRender :: Maybe Text -> Bool -> Property
coverRender r p =
    checkCoverage
        . cover 5 (isJust r) "renders"
        . cover 5 (isNothing r) "does not render"
        $ isJust r === p

prop_renderFilledAsHole :: HExp Text Text -> Property
prop_renderFilledAsHole e =
    coverRender (render FilledAsHole e) $
        null (unfilledHoles e) && null (filledHoles e)

prop_renderFilledAsPlugged :: HExp Text Text -> Property
prop_renderFilledAsPlugged e =
    coverRender (render FilledAsPlugged e) $
        null (unfilledHoles e)

testParseHExp :: Parser (HExp Text Text)
testParseHExp = hExpParser

testParseUnitHExp :: Parser (HExp Text ())
testParseUnitHExp = hExpParser

test_parseFail1 :: UnitTest (Maybe (HExp Text Text))
test_parseFail1 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$(a)"
        , test_output = Nothing
        }

test_parseFail2 :: UnitTest (Maybe (HExp Text Text))
test_parseFail2 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$-1(a)"
        , test_output = Nothing
        }

test_parseFail3 :: UnitTest (Maybe (HExp Text Text))
test_parseFail3 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1a)bar"
        , test_output = Nothing
        }

test_parseFail4 :: UnitTest (Maybe (HExp Text Text))
test_parseFail4 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1(abar"
        , test_output = Nothing
        }

test_parseFail5 :: UnitTest (Maybe (HExp Text Text))
test_parseFail5 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1((a)bar"
        , test_output = Nothing
        }

test_parseFail6 :: UnitTest (Maybe (HExp Text Text))
test_parseFail6 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1(\\a)bar"
        , test_output = Nothing
        }

test_parseFail7 :: UnitTest (Maybe (HExp Text ()))
test_parseFail7 =
    UnitTest
        { test_result = parseTest testParseUnitHExp "foo$1(aa)bar"
        , test_output = Nothing
        }
