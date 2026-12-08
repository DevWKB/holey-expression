{- |
Module      : HExpInternalSpec
Description : Testing spec for the holey expressions API
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley.eades@gmail.com

Various properties of the holey-expressions API.
-}
module Data.HoleyExp.TextSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.HoleyExp.Text
import Test.Helpers       (UnitTest (..),
                           parseTest,
                           testParseHExp,
                           test_case)
import Test.Hspec
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "Unit Tests:" $ do
        test_case "example test case" test_example

test_example :: UnitTest (Maybe (HExp Text Text))
test_example =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1(aabar"
        , test_output = Nothing
        }
