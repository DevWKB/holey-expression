{- |
Module      : Helpers
Description : Useful helpers for unit testing
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com
-}
module Test.Helpers (
    UnitTest (..),
    test_case,
    testParser,
    testParseFile,
    parseTest,
    testParseHExp,
    occurrences,
    chunkTexts,
) where

{- FOURMOLU_DISABLE -}
import Data.Either.Extra  (eitherToMaybe)
import Data.Foldable      (toList)
import Data.HoleyExp.Text (HExp (Chunk, Compose),
                           Parser,
                           Text,
                           hExpParser)
import Data.Maybe         (isJust)
import Numeric.Natural    (Natural)
import Test.Hspec
import Text.Megaparsec    (ParseErrorBundle,
                           Parsec,
                           ParsecT,
                           parse)
{- FOURMOLU_ENABLE -}

-- | The type of a unit test corresponds to a pair of an output value and an
-- expected result.
data UnitTest a = UnitTest
    { test_output :: a
    -- ^ Output of a computation
    , test_result :: a
    -- ^ Expected result of the test
    }

parseTest :: Parsec e t a -> t -> Maybe a
parseTest p = eitherToMaybe . flip parse "" p

-- | The parser of expressions with t'Text' fillings.
testParseHExp :: Parser (HExp Text Text)
testParseHExp = hExpParser

testParser
    :: (ParsecT e t m a -> t -> Either (ParseErrorBundle t e) a)
    -> ParsecT e t m a
    -> t
    -> Maybe a
testParser runParser p = eitherToMaybe . runParser p

-- | Simply, did it parse?
testParseFile
    :: (ParsecT e t m a -> t -> Either (ParseErrorBundle t e) a)
    -> ParsecT e t m a
    -> t
    -> UnitTest Bool
testParseFile runParser p t =
    UnitTest
        { test_output = isJust $ testParser runParser p t
        , test_result = True
        }

test_case
    :: (Show a, Eq a)
    => String
    -> UnitTest a
    -> SpecWith ()
test_case label t = it label $ (test_output t) `shouldBe` (test_result t)

-- | Every hole index of an expression, in order.
occurrences :: HExp Text Text -> [Natural]
occurrences (Compose _ hs t) = toList hs <> occurrences t
occurrences _ = []

-- | Every chunk of an expression, in order, including empty ones.
chunkTexts :: HExp Text Text -> [Text]
chunkTexts (Compose c _ t) = c : chunkTexts t
chunkTexts (Chunk c) = [c]
