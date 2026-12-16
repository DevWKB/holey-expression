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

    -- * Filling folds
    observeFold,
    rejectZ,
    rejectZFold,
    zRejection,
    delimitedFold,
) where

{- FOURMOLU_DISABLE -}
import Data.Either.Extra          (eitherToMaybe)
import Data.Foldable              (toList)
import Data.HoleyExp.HExpInternal (FillingFold (..),
                                   endedFold,
                                   rejectedFold)
import Data.HoleyExp.Text         (HExp (Chunk, Compose),
                                   HoleIndex,
                                   Parser,
                                   Text,
                                   foldFilling,
                                   hExpParser)
import Data.List                  (find)
import Data.Maybe                 (fromMaybe,
                                   isJust)
import Data.Text                  qualified as DT
import Test.Hspec
import Text.Megaparsec            (ParseErrorBundle,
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
occurrences :: HExp Text Text -> [HoleIndex]
occurrences (Compose _ hs t) = toList hs <> occurrences t
occurrences _ = []

-- | Every chunk of an expression, in order, including empty ones.
chunkTexts :: HExp Text Text -> [Text]
chunkTexts (Compose c _ t) = c : chunkTexts t
chunkTexts (Chunk c) = [c]

-- | What a fold has made of the text it has read: its filling so far, why
-- it rejects the filling, if it does, and where it has ended, if it has.
observeFold
    :: FillingFold filling
    -> (Either Text filling, Maybe Text, Maybe (filling, Text))
observeFold holeFold =
    (fillingSoFar holeFold, fillingRejected holeFold, fillingEnded holeFold)

-- | A whole-text parser that accepts any text without a @z@.
rejectZ :: Text -> Either Text Text
rejectZ filling =
    if "z" `DT.isInfixOf` filling then Left "z" else Right filling

-- | The fold of 'rejectZ' that rejects the filling for good at its first
-- @z@. Its state is the chunks read so far in reverse, or 'Nothing' once
-- rejected.
rejectZFold :: FillingFold Text
rejectZFold = foldFilling readChunk result rejection (Just [])
  where
    readChunk :: Maybe [Text] -> Text -> Maybe [Text]
    readChunk chunks chunk
        | "z" `DT.isInfixOf` chunk = Nothing
        | otherwise = (chunk :) <$> chunks

    result :: Maybe [Text] -> Either Text Text
    result = maybe (Left "z") (Right . DT.concat . reverse)

    rejection :: Maybe [Text] -> Maybe Text
    rejection = maybe (Just "z") (const Nothing)

-- | 'rejectZ' as a rejection: why a filling with a @z@ is rejected.
zRejection :: Text -> Maybe Text
zRejection = either Just (const Nothing) . rejectZ

-- | Any text up to the first occurrence of the delimiter, where the fold
-- ends, handing back the delimiter and what follows it; with the empty
-- delimiter, any text. It rejects as soon as the text known to be filling
-- (not a possible start of the delimiter) has a rejection. A test fold for
-- schemas whose fillings stop at their delimiter.
delimitedFold :: (Text -> Maybe Text) -> Text -> FillingFold Text
delimitedFold rejection delimiterText = readFrom DT.empty
  where
    readFrom :: Text -> FillingFold Text
    readFrom textSoFar
        | Just reason <- rejection certain = rejectedFold reason
        | not (DT.null delimiterText)
        , not (DT.null fromDelimiter) =
            endedFold
                beforeDelimiter
                (Left "read past the delimiter")
                [fromDelimiter]
        | otherwise =
            FillingFold
                { fillingSoFar = Right textSoFar
                , fillingRejected = Nothing
                , fillingEnded = Nothing
                , foldMore = readFrom . (textSoFar <>)
                }
      where
        beforeDelimiter, fromDelimiter :: Text
        (beforeDelimiter, fromDelimiter)
            | DT.null delimiterText = (textSoFar, DT.empty)
            | otherwise = DT.breakOn delimiterText textSoFar

        -- The filling: the text before the delimiter, or the text read but
        -- its longest suffix that may start the delimiter.
        certain :: Text
        certain
            | not (DT.null fromDelimiter) = beforeDelimiter
            | otherwise = DT.dropEnd heldBack textSoFar

        heldBack :: Int
        heldBack =
            fromMaybe 0 $
                find
                    ( \suffixLength ->
                        DT.takeEnd suffixLength textSoFar
                            `DT.isPrefixOf` delimiterText
                    )
                    [longest, longest - 1 .. 1]

        longest :: Int
        longest = min (DT.length delimiterText - 1) (DT.length textSoFar)
