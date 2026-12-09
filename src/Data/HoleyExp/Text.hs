{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-orphans #-}

{- |
Module      : Text
Description : Holey Expressions in Text
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

This is the library for working with holey expressions in "Data.Text".

If you are new to this library, it is recommended to first read over the start
of the base module "Data.HoleyExp.HExp" for an introduction to how holey
expressions work.

Here we give a number of example holey-expressions.

A simple example:

>>> let pre = (chunk "Today's Temperature: ") +> (empty 1) :: HExp Text Double
>>> let t = pre +> (chunk " high/") +> (empty 2) +> (chunk " low")
>>> t
Today's Temperature: $1() high/$2() low

>>> let low i = if i == 2 then Just 87.0 else Nothing
>>> let temp i = if i == 1 then Just 91.2 else low i
>>> plugAll t (\_ -> temp) >>= render FilledAsHole
Just "Today's Temperature: 91.2 high/87.0 low"

The above is an example of an expression of type @HExp Text Double@ where
the first type is the type of constants which is what we are ultimately
constructing a value of when all holes are plugged, and the second type is the
type of the filling we place in the holes.

A second way we can write the same expression using @OverloadedStrings@ is:

>>> let pre'' = "Today's Temperature: " <> (empty 1) :: HExp Text Double
>>> let t'' = pre'' <> " high/" <> (empty 2) <> " low"
>>> t ==> t''
True

We can also add a filling to holes in an expression:

>>> let pre' = "Today's Temperature: " <> (filled 1 92.2) :: HExp Text Double
>>> pre' <> " high/" <> (filled 2 91.2) <> " low"
Today's Temperature: $1(92.2) high/$2(91.2) low

== The @$i(f)@ syntax

'show' prints an expression in the @$i(f)@ syntax, and 'parseHExp' reads it
back. A chunk is its text, an empty hole is @$i()@ and a filled hole is
@$i(f)@, where @f@ is the text of its filling. A plugged hole prints as the
text of its filling, so it reads back as a chunk.

In a chunk, @$@ and @\\@ are escaped with @\\@; in a filling, @$@, @(@,
@)@ and @\\@ are. No other character can follow @\\@.

>>> "a$b" +> filled 1 "x)y" :: HExp Text Text
a\$b$1(x\)y)
>>> parseHExp "a\\$b$1(x\\)y)" :: Either Text (HExp Text Text)
Right a\$b$1(x\)y)

A filling is unescaped, then read whole by 'parseFilling'. A t'Text' filling
is the text itself, an 'Int' is an optional @-@ and digits, and a 'Double' is
what 'show' prints for a finite value. @$i()@ is always an empty hole, so a
filled hole whose filling prints as empty reads back as empty.

>>> parseHExp "$1(-3)" :: Either Text (HExp Text Int)
Right $1(-3)
>>> parseHExp "$1(1.0e-2)" :: Either Text (HExp Text Double)
Right $1(1.0e-2)
-}
module Data.HoleyExp.Text (
    -- * Holey Expressions

    -- | This module reexports the holey-expression base.
    module Data.HoleyExp.HExp,

    -- * Text Combinators
    Data.Text.Text,
    bracketHExp,
    braceHExp,

    -- ** Parsing
    Parser,
    TParseError,
    hExpParser,
    parseHExp,
    varParser,

    -- *** Helpers
    maybeParser,
    doubleQuotedParser,
    runParsecT,
) where

{- FOURMOLU_DISABLE -}
import Data.HoleyExp.HExp
import Data.HoleyExp.HExpInternal (chunkSpecial,
                                   concatReversed,
                                   fillingSpecial)
import Data.Char                  (digitToInt,
                                   isAlphaNum,
                                   isAscii,
                                   isAsciiLower,
                                   isDigit)
import Data.List                  qualified as L
import Data.Maybe                 (fromMaybe,
                                   isNothing)
import Data.NatMap                (Natural)
import Data.String                (IsString (fromString))
import Data.Text                  (Text)
import Data.Text                  qualified as DT
import Data.Void                  (Void)
import Text.Megaparsec            (MonadParsec (..),
                                   ParseErrorBundle,
                                   Parsec,
                                   ParsecT,
                                   ShowErrorComponent (..),
                                   atEnd,
                                   choice,
                                   customFailure,
                                   errorBundlePretty,
                                   many,
                                   option,
                                   parse,
                                   runParserT,
                                   satisfy,
                                   skipCount,
                                   some,
                                   (<|>))
import Text.Megaparsec            qualified as MT
import Text.Megaparsec.Byte.Lexer (symbol)
import Text.Megaparsec.Char       (char,
                                   digitChar,
                                   space,
                                   string)
import Text.Megaparsec.Char.Lexer (decimal,
                                   float)
{- FOURMOLU_ENABLE -}

-- | Combinator for running a `Parsec` parser on all of a `Text` input stream,
-- with custom error messages.
runParsec :: (ShowErrorComponent e) => Parsec e Text b -> Text -> Either Text b
runParsec p s = case parse (p <* eof) "holey-expression" s of
    Left bundle -> Left . DT.pack $ errorBundlePretty bundle
    Right t -> Right t

-- | Combinator for running a `ParsecT` parser with a `Text` input stream and
-- custom error messages.
runParsecT
    :: (Monad m, ShowErrorComponent e)
    => ( m (Either (ParseErrorBundle Text e) a)
         -> (Either (ParseErrorBundle Text e) a)
       )
    -> ParsecT e Text m a
    -> Text
    -> Either Text a
runParsecT eval p s =
    case eval (runParserT p "" s) of
        Left bundle -> Left . DT.pack $ errorBundlePretty bundle
        Right t -> Right t

instance HoleFilling Text Text where
    fillingToText :: Text -> Text
    fillingToText = id

    fillingFold :: Maybe (FillingFold Text)
    fillingFold = Just textFold

-- | The message for a character a fold doesn't expect.
unexpectedCharacter :: Char -> Text -> Text
unexpectedCharacter character expected =
    "unexpected " <> DT.show character <> ", expecting " <> expected

-- | Where an 'Int' filling has got to.
data IntReading
    = IntStart
    | IntMinus
    | -- | Whether the number is negative, and its magnitude so far.
      IntDigits !Bool !Integer
    | IntRejected !Text

-- | A filling is an optional @-@ and decimal digits, within the range of
-- 'Int'. Each character costs O(1): the magnitude is checked against the
-- range as it grows, and a number out of range is rejected at once.
instance HoleFilling Text Int where
    fillingToText :: Int -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Int)
    fillingFold =
        Just $ foldFilling (DT.foldl' readCharacter) result rejection IntStart
      where
        readCharacter :: IntReading -> Char -> IntReading
        readCharacter IntStart '-' = IntMinus
        readCharacter IntStart character =
            digitAfter False 0 character "'-' or a digit"
        readCharacter IntMinus character =
            digitAfter True 0 character "a digit"
        readCharacter (IntDigits isNegative magnitude) character =
            digitAfter isNegative magnitude character "a digit"
        readCharacter rejected@IntRejected{} _ = rejected

        digitAfter :: Bool -> Integer -> Char -> Text -> IntReading
        digitAfter isNegative magnitude character expected
            | isDigit character =
                let grown :: Integer
                    grown = magnitude * 10 + toInteger (digitToInt character)
                 in if grown > limit isNegative
                        then IntRejected "out of range for Int"
                        else IntDigits isNegative grown
            | otherwise =
                IntRejected (unexpectedCharacter character expected)

        -- The largest magnitude 'Int' holds with this sign.
        limit :: Bool -> Integer
        limit True = negate (toInteger (minBound :: Int))
        limit False = toInteger (maxBound :: Int)

        result :: IntReading -> Either Text Int
        result IntStart = Left "expecting '-' or a digit"
        result IntMinus = Left "expecting a digit"
        result (IntDigits isNegative magnitude) =
            Right . fromInteger $
                if isNegative then negate magnitude else magnitude
        result (IntRejected reason) = Left reason

        rejection :: IntReading -> Maybe Text
        rejection (IntRejected reason) = Just reason
        rejection _ = Nothing

-- | Where a 'Double' filling has got to, in the grammar of what 'show'
-- prints for a finite 'Double'.
data DoubleState
    = DoubleStart
    | DoubleMinus
    | DoubleWhole
    | DoubleDot
    | DoubleFraction
    | DoubleExponentMark
    | DoubleExponentSign
    | DoubleExponent
    | DoubleRejected !Text

-- | The state of a 'Double' filling, and its text so far in reverse.
data DoubleReading = DoubleReading !DoubleState [Text]

-- | An optional @-@, as the function to apply to the number that follows.
negative :: (Num a) => Parsec Void Text (a -> a)
negative = option id (negate <$ char '-')

-- | A filling is what 'show' prints for a finite 'Double': an optional @-@,
-- decimal digits, an optional fraction and an optional exponent. Each
-- character is checked in O(1), and a bad one is rejected at once. The value
-- is converted only when it is looked at: O(digits), because a correctly
-- rounded conversion reads every digit.
instance HoleFilling Text Double where
    fillingToText :: Double -> Text
    fillingToText = toText

    fillingFold :: Maybe (FillingFold Double)
    fillingFold =
        Just $
            foldFilling
                readChunk
                result
                rejection
                (DoubleReading DoubleStart [])
      where
        readChunk :: DoubleReading -> Text -> DoubleReading
        readChunk (DoubleReading state chunks) chunk =
            DoubleReading (DT.foldl' readCharacter state chunk) (chunk : chunks)

        readCharacter :: DoubleState -> Char -> DoubleState
        readCharacter rejected@DoubleRejected{} _ = rejected
        readCharacter state character =
            fromMaybe rejected (advance state character)
          where
            rejected :: DoubleState
            rejected =
                DoubleRejected (unexpectedCharacter character (expecting state))

        advance :: DoubleState -> Char -> Maybe DoubleState
        advance state character = case state of
            DoubleStart
                | character == '-' -> Just DoubleMinus
                | otherwise -> digitTo DoubleWhole
            DoubleMinus -> digitTo DoubleWhole
            DoubleWhole
                | character == '.' -> Just DoubleDot
                | isExponentMark -> Just DoubleExponentMark
                | otherwise -> digitTo DoubleWhole
            DoubleDot -> digitTo DoubleFraction
            DoubleFraction
                | isExponentMark -> Just DoubleExponentMark
                | otherwise -> digitTo DoubleFraction
            DoubleExponentMark
                | character == '+' || character == '-' ->
                    Just DoubleExponentSign
                | otherwise -> digitTo DoubleExponent
            DoubleExponentSign -> digitTo DoubleExponent
            DoubleExponent -> digitTo DoubleExponent
            DoubleRejected _ -> Nothing
          where
            digitTo :: DoubleState -> Maybe DoubleState
            digitTo next = if isDigit character then Just next else Nothing

            isExponentMark :: Bool
            isExponentMark = character == 'e' || character == 'E'

        -- What may come next in a state.
        expecting :: DoubleState -> Text
        expecting state = case state of
            DoubleStart -> "'-' or a digit"
            DoubleWhole -> "a digit, '.' or 'e'"
            DoubleFraction -> "a digit or 'e'"
            DoubleExponentMark -> "'+', '-' or a digit"
            _ -> "a digit"

        result :: DoubleReading -> Either Text Double
        result (DoubleReading state chunks) = case state of
            DoubleRejected reason -> Left reason
            DoubleWhole -> convert chunks
            DoubleFraction -> convert chunks
            DoubleExponent -> convert chunks
            _ -> Left ("expecting " <> expecting state)

        -- The text is valid by now, so the parse can't fail.
        convert :: [Text] -> Either Text Double
        convert = runParsec (negative <*> unsigned) . concatReversed

        unsigned :: Parsec Void Text Double
        unsigned = try float <|> fromInteger <$> decimal

        rejection :: DoubleReading -> Maybe Text
        rejection (DoubleReading (DoubleRejected reason) _) = Just reason
        rejection _ = Nothing

-- | Parses a variable as a string. Variables must begin with a lower-case ascii
-- letter, and then contain ascii alpha-numeric characters.
varParser :: Parser String
varParser = do
    -- Make sure we start with a lower-case ascii letter.
    c <- maybeParser . lookAhead $ takeWhile1P Nothing isAsciiLower
    if isNothing c
        then
            customFailure $
                HFExpParseError "variables must begin with a lower-case letter"
        else DT.unpack <$> takeWhile1P Nothing (\c -> isAlphaNum c && isAscii c)

-- | Add brackets `[]` around the input expressions.
bracketHExp :: (ToHExp Text filling a) => a -> HExp Text filling
bracketHExp = betweenHExp (chunk "[") (chunk "]")

-- | Add braces `{}` around the input expressions.
braceHExp :: (ToHExp Text filling a) => a -> HExp Text filling
braceHExp = betweenHExp (chunk "{") (chunk "}")

-- | Parse a holey expression in t`Text`, in the @$i(f)@ syntax that 'show'
-- prints. In a chunk, @$@ and @\\@ are escaped with @\\@; in a filling,
-- @$@, @(@, @)@ and @\\@ are. A filling is unescaped before 'parseFilling'
-- reads it. @$i()@ is an empty hole, so a filled hole whose filling shows as
-- empty parses back as empty.
parseHExp
    :: (HoleFilling Text filling)
    => Text
    -> Either Text (HExp Text filling)
parseHExp s =
    case parse hExpParser "holey-expression" s of
        Left bundle -> Left . DT.pack $ errorBundlePretty bundle
        Right t -> Right t

-- | Parse errors
data TParseError
    = HFExpParseError Text
    deriving (Eq, Ord, Show)

instance ShowErrorComponent TParseError where
    showErrorComponent :: TParseError -> String
    showErrorComponent err =
        "holy-expression-parser: " <> showErrorComponent' err
      where
        showErrorComponent' :: TParseError -> String
        showErrorComponent' (HFExpParseError err) = DT.unpack err

-- | Type of the parsers that operate on a stream of t`Text`.
type Parser = Parsec TParseError Text

-- | Parse a hole index (`Natural`).
holeIndexParser :: Parser Natural
holeIndexParser = do
    ds <- some digitChar
    pure . read $ ds

-- | Parser combinator that attempts to parse using the input parser, and if it
-- fails, returns @Nothing@.
maybeParser :: (MonadParsec e s f) => f a -> f (Maybe a)
maybeParser p = try (Just <$> p) <|> pure Nothing

-- | Parse a hole's filling which must be escaped properly.
holeFillingParser
    :: forall filling. (HoleFilling Text filling) => Parser (Maybe filling)
holeFillingParser = maybe n p (parseFilling @Text)
  where
    -- If there is no filling, then skip the braces.
    n :: Parser (Maybe filling)
    n = (skip $ string "()") >> pure Nothing

    p :: (Text -> Either Text filling) -> Parser (Maybe filling)
    p expParser = do
        f <- MT.between (char '(') (char ')') $ many $ hExpCharParser True
        if L.null f
            then pure Nothing
            else do
                let e :: Either Text filling
                    e = expParser . DT.pack $ f
                case e of
                    Left err -> customFailure $ HFExpParseError err
                    Right f' -> pure . Just $ f'

-- | Parse a `Data.HExp.Hole`. That is, a pair of a hole index and a filling.
holeParser :: (HoleFilling Text filling) => Parser (Natural, Maybe filling)
holeParser = do
    skip (string "$")
    i <- holeIndexParser
    f <- holeFillingParser
    pure $ (i, f)

-- | Parse a `Chunk`.
chunkParser :: (IsString text) => Parser text
chunkParser = fromString <$> many (hExpCharParser False)

-- | Parse an expression either as a 'chunk' or a '(+>)'.
hExpParser :: (HoleFilling Text filling) => Parser (HExp Text filling)
hExpParser = do
    mc <- chunkParser
    isEnd <- atEnd
    if isEnd
        then pure . chunk $ mc
        else do
            (h, filling_) <- holeParser
            t <- hExpParser
            pure $ (chunk mc) +> (maybe (empty h) (filled h) filling_) +> t

-- | Parse a character of a filling ('True') or a chunk ('False'). In a
-- filling, @$@, @(@, @)@ and @\\@ must be escaped; in a chunk, @$@ and @\\@.
hExpCharParser :: Bool -> Parser Char
hExpCharParser filling =
    choice
        [ satisfy (not . special)
        , escapedHExpCharParser
        ]
  where
    special :: Char -> Bool
    special = if filling then fillingSpecial else chunkSpecial

-- | Parse an escaped character: one of @\\$@, @\\(@, @\\)@ and @\\\\@.
escapedHExpCharParser :: Parser Char
escapedHExpCharParser = char '\\' *> satisfy fillingSpecial

-- * Helper parsers

-- | Parse a double-quoted output of the input parser.
doubleQuotedParser :: (Ord e) => Parsec e Text a -> Parsec e Text a
doubleQuotedParser = MT.between (string "\"") (tok "\"")

-- * Textens

-- | Parse a Texten (unicode character)
-- Consumes whitespace *after* the parsed Texten.
tok :: (Ord e) => Text -> Parsec e Text Text
tok = symbol space

-- | Parse and throw away the symbol parsed by the input Texten
skip :: Parsec e Text Text -> Parsec e Text ()
skip = skipCount 1
