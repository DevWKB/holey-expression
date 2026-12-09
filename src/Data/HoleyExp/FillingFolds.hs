{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-orphans #-}

{- |
Module      : FillingFolds
Description : Ready-made filling folds
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

Ready-made t'FillingFold's for common fillings. A fold reads a hole's
filling a chunk at a time: it checks each character as it arrives, and
rejects the filling at the first character that can't belong to it.

Folds read t'Text', whatever the text type of the schema is.

>>> runFold naturalFold "42"
Right 42
>>> runFold (boundedFold @Int) "-7"
Right (-7)
>>> runFold (boundedFold @Word8) "256"
Left "out of range for Word8"
>>> runFold (realFloatFold @Double) "1.5e-3"
Right 1.5e-3

>>> runFold (keywordFold [("day", 1), ("week", 7)]) "week"
Right 7

Combinators join folds, for a filling of several parts or of several kinds:

>>> let units = keywordFold [("day", 1), ("week", 7)]
>>> runFold (pairFold ' ' naturalFold units) "4 week"
Right (4,7)

This module also defines the @HoleFilling Text@ instances of the number
types and of 'Bool'. Each one reads back what its 'fillingToText' prints.
-}
module Data.HoleyExp.FillingFolds (
    -- * Numbers
    naturalFold,
    integerFold,
    boundedFold,
    realFloatFold,

    -- * Words
    keywordFold,
    enumFold,

    -- * Text
    charFold,
    nonEmptyFold,
    spanFold,

    -- * Combinators
    orFold,
    eitherFold,
    validateFold,
    pairFold,
    listFold,
) where

{- FOURMOLU_DISABLE -}
import Data.Bifunctor             (first)
import Data.Char                  (digitToInt,
                                   isDigit)
import Data.HoleyExp.HExpInternal (FillingFold (..),
                                   HoleFilling (..),
                                   concatReversed,
                                   foldFilling)
import Data.Map.Strict            (Map)
import Data.Map.Strict            qualified as Map
import Data.Maybe                 (fromMaybe,
                                   isJust)
import Data.Text                  (Text)
import Data.Text                  qualified as DT
import Data.Void                  (Void)
import Numeric.Natural            (Natural)
import Text.Megaparsec            (Parsec,
                                   eof,
                                   errorBundlePretty,
                                   option,
                                   parse,
                                   try,
                                   (<|>))
import Text.Megaparsec.Char       (char)
import Text.Megaparsec.Char.Lexer (decimal,
                                   float)
import Type.Reflection            (Typeable,
                                   typeRep)
{- FOURMOLU_ENABLE -}

--------------------------------------------------------------------------------
-- Integral numbers

-- | The digits of a natural number: no sign.
--
-- >>> runFold naturalFold "-1"
-- Left "unexpected '-', expecting a digit"
naturalFold :: FillingFold Natural
naturalFold = digitsFold False Nothing

-- | An optional @-@ and digits, of any size.
--
-- >>> runFold integerFold "-123456789012345678901234567890"
-- Right (-123456789012345678901234567890)
integerFold :: FillingFold Integer
integerFold = digitsFold True Nothing

-- | A number of a bounded integral type, such as 'Int' or 'Word8': digits,
-- after an optional @-@ when the type has negative numbers. The number is
-- checked against the bounds on each digit, and is rejected at once when it
-- leaves them.
--
-- >>> runFold (boundedFold @Word) "-1"
-- Left "unexpected '-', expecting a digit"
boundedFold
    :: forall number
     . (Integral number, Bounded number, Typeable number)
    => FillingFold number
boundedFold =
    digitsFold
        (smallest < 0)
        (Just (Limits (negate smallest) largest outOfRange))
  where
    smallest :: Integer
    smallest = toInteger (minBound :: number)

    largest :: Integer
    largest = toInteger (maxBound :: number)

    outOfRange :: Text
    outOfRange = "out of range for " <> DT.show (typeRep @number)

-- | The largest magnitude of a negative and of a positive number, and the
-- message for a number beyond them.
data Limits = Limits !Integer !Integer !Text

-- | Where an integral filling has got to.
data DigitsReading
    = DigitsStart
    | DigitsMinus
    | -- | Whether the number is negative; the magnitude of the digits before
      -- the block; the block, the last digits read, in a machine word; and
      -- how many digits the block holds.
      DigitsRead !Bool !Integer !Word !Int
    | DigitsRejected !Text

-- | The most digits a block holds. Any 19 digits fit in a 64-bit 'Word'.
blockDigits :: Int
blockDigits = 19

-- | The value of a full block's place: 10 to the power 'blockDigits'.
blockBase :: Integer
blockBase = 10 ^ blockDigits

-- | The magnitude of the digits read: those before the block, then the
-- block.
magnitudeOf :: Integer -> Word -> Int -> Integer
magnitudeOf 0 block _ = toInteger block
magnitudeOf high block blockLength =
    high * 10 ^ blockLength + toInteger block

-- | An optional @-@, when it is allowed, and decimal digits, within the
-- limits if there are any.
--
-- Digits build up in a 'Word' block, which joins the 'Integer' magnitude
-- once every 'blockDigits' digits. So each character costs O(1), except
-- that a big number costs O(n) 'Integer' work every 19 digits. With limits,
-- the number is checked on each digit, in O(1) while it has at most 19
-- digits.
digitsFold
    :: forall number. (Num number) => Bool -> Maybe Limits -> FillingFold number
digitsFold allowsMinus limits =
    foldFilling @DigitsReading
        (DT.foldl' readCharacter)
        result
        rejection
        DigitsStart
  where
    readCharacter :: DigitsReading -> Char -> DigitsReading
    readCharacter DigitsStart '-'
        | allowsMinus = DigitsMinus
    readCharacter DigitsStart character =
        readDigit False 0 0 0 character startExpecting
    readCharacter DigitsMinus character =
        readDigit True 0 0 0 character "a digit"
    readCharacter (DigitsRead isNegative high block blockLength) character =
        readDigit isNegative high block blockLength character "a digit"
    readCharacter rejected@DigitsRejected{} _ = rejected

    readDigit
        :: Bool -> Integer -> Word -> Int -> Char -> Text -> DigitsReading
    readDigit isNegative high block blockLength character expected
        | not (isDigit character) =
            DigitsRejected (unexpectedCharacter character expected)
        | blockLength < blockDigits =
            checked isNegative high (block * 10 + digit) (blockLength + 1)
        | otherwise =
            checked isNegative (high * blockBase + toInteger block) digit 1
      where
        digit :: Word
        digit = fromIntegral (digitToInt character)

    checked :: Bool -> Integer -> Word -> Int -> DigitsReading
    checked isNegative high block blockLength = case limits of
        Just (Limits negativeLimit positiveLimit outOfRange)
            | magnitudeOf high block blockLength
                > (if isNegative then negativeLimit else positiveLimit) ->
                DigitsRejected outOfRange
        _ -> DigitsRead isNegative high block blockLength

    startExpecting :: Text
    startExpecting = if allowsMinus then "'-' or a digit" else "a digit"

    result :: DigitsReading -> Either Text number
    result DigitsStart = Left ("expecting " <> startExpecting)
    result DigitsMinus = Left "expecting a digit"
    result (DigitsRead isNegative high block blockLength) =
        Right . fromInteger $
            if isNegative then negate magnitude else magnitude
      where
        magnitude :: Integer
        magnitude = magnitudeOf high block blockLength
    result (DigitsRejected reason) = Left reason

    rejection :: DigitsReading -> Maybe Text
    rejection (DigitsRejected reason) = Just reason
    rejection _ = Nothing

--------------------------------------------------------------------------------
-- Floating-point numbers

-- | Where a floating-point filling has got to, in the grammar of what 'show'
-- prints for a finite number.
data FloatState
    = FloatStart
    | FloatMinus
    | FloatWhole
    | FloatDot
    | FloatFraction
    | FloatExponentMark
    | FloatExponentSign
    | FloatExponent
    | FloatRejected !Text

-- | The state of a floating-point filling, and its text so far in reverse.
data FloatReading = FloatReading !FloatState [Text]

-- | What 'show' prints for a finite number, such as a 'Double' or a 'Float':
-- an optional @-@, decimal digits, an optional fraction and an optional
-- exponent. It rejects @.5@, @5.@, @+3@, @Infinity@ and @NaN@. Each
-- character is checked in O(1), and a bad one is rejected at once. The value
-- is converted only when it is looked at: O(digits), because a correctly
-- rounded conversion reads every digit.
--
-- >>> runFold (realFloatFold @Double) "5."
-- Left "expecting a digit"
realFloatFold :: forall number. (RealFloat number) => FillingFold number
realFloatFold =
    foldFilling @FloatReading
        readChunk
        result
        rejection
        (FloatReading FloatStart [])
  where
    readChunk :: FloatReading -> Text -> FloatReading
    readChunk (FloatReading state chunks) chunk =
        FloatReading (DT.foldl' readCharacter state chunk) (chunk : chunks)

    readCharacter :: FloatState -> Char -> FloatState
    readCharacter rejected@FloatRejected{} _ = rejected
    readCharacter state character =
        fromMaybe rejected (advance state character)
      where
        rejected :: FloatState
        rejected =
            FloatRejected (unexpectedCharacter character (expecting state))

    advance :: FloatState -> Char -> Maybe FloatState
    advance state character = case state of
        FloatStart
            | character == '-' -> Just FloatMinus
            | otherwise -> digitTo FloatWhole
        FloatMinus -> digitTo FloatWhole
        FloatWhole
            | character == '.' -> Just FloatDot
            | isExponentMark -> Just FloatExponentMark
            | otherwise -> digitTo FloatWhole
        FloatDot -> digitTo FloatFraction
        FloatFraction
            | isExponentMark -> Just FloatExponentMark
            | otherwise -> digitTo FloatFraction
        FloatExponentMark
            | character == '+' || character == '-' ->
                Just FloatExponentSign
            | otherwise -> digitTo FloatExponent
        FloatExponentSign -> digitTo FloatExponent
        FloatExponent -> digitTo FloatExponent
        FloatRejected _ -> Nothing
      where
        digitTo :: FloatState -> Maybe FloatState
        digitTo next = if isDigit character then Just next else Nothing

        isExponentMark :: Bool
        isExponentMark = character == 'e' || character == 'E'

    -- What may come next in a state.
    expecting :: FloatState -> Text
    expecting state = case state of
        FloatStart -> "'-' or a digit"
        FloatWhole -> "a digit, '.' or 'e'"
        FloatFraction -> "a digit or 'e'"
        FloatExponentMark -> "'+', '-' or a digit"
        _ -> "a digit"

    result :: FloatReading -> Either Text number
    result (FloatReading state chunks) = case state of
        FloatRejected reason -> Left reason
        FloatWhole -> convert chunks
        FloatFraction -> convert chunks
        FloatExponent -> convert chunks
        _ -> Left ("expecting " <> expecting state)

    -- The text is valid by now, so the parse can't fail.
    convert :: [Text] -> Either Text number
    convert = runParsec (negative <*> unsigned) . concatReversed

    unsigned :: Parsec Void Text number
    unsigned = try float <|> fromInteger <$> decimal

    rejection :: FloatReading -> Maybe Text
    rejection (FloatReading (FloatRejected reason) _) = Just reason
    rejection _ = Nothing

--------------------------------------------------------------------------------
-- Words

-- | The words still possible after the text read so far: the value of the
-- word that ends here, if one does, and the words that go on, by their next
-- character.
data KeywordTrie value
    = KeywordTrie !(Maybe value) !(Map Char (KeywordTrie value))

-- | Where a keyword filling has got to: the words still possible, or why
-- none is.
data KeywordReading value
    = KeywordAt !(KeywordTrie value)
    | KeywordRejected !Text

-- | Exactly one of the words, as its value. When a word occurs twice, the
-- first one counts. The filling is rejected as soon as no word starts with
-- the text read so far.
--
-- The words are put in a trie when the fold is made, so bind the fold once
-- and use it for every hole. Each character costs O(log σ), where σ is the
-- number of characters that can come next.
--
-- >>> runFold (keywordFold [("day", 1), ("week", 7)]) "wk"
-- Left "unexpected 'k', expecting 'e'"
-- >>> runFold (keywordFold [("day", 1), ("days", 2)]) "da"
-- Left "expecting 'y'"
keywordFold :: forall value. [(Text, value)] -> FillingFold value
keywordFold keywords =
    foldFilling @(KeywordReading value)
        (DT.foldl' readCharacter)
        result
        rejection
        start
  where
    trie :: KeywordTrie value
    trie = foldr (uncurry insertKeyword) emptyTrie keywords

    start :: KeywordReading value
    start = case trie of
        KeywordTrie Nothing children
            | Map.null children -> KeywordRejected "no words to read"
        _ -> KeywordAt trie

    readCharacter :: KeywordReading value -> Char -> KeywordReading value
    readCharacter (KeywordAt possible@(KeywordTrie _ children)) character =
        case Map.lookup character children of
            Just next -> KeywordAt next
            Nothing ->
                KeywordRejected
                    (unexpectedCharacter character (expectedAfter possible))
    readCharacter rejected@KeywordRejected{} _ = rejected

    result :: KeywordReading value -> Either Text value
    result (KeywordAt (KeywordTrie (Just value) _)) = Right value
    result (KeywordAt possible) = Left ("expecting " <> expectedAfter possible)
    result (KeywordRejected reason) = Left reason

    rejection :: KeywordReading value -> Maybe Text
    rejection (KeywordRejected reason) = Just reason
    rejection _ = Nothing

-- | A trie of no words.
emptyTrie :: KeywordTrie value
emptyTrie = KeywordTrie Nothing Map.empty

-- | Add a word to a trie. A word already there gets the new value.
insertKeyword
    :: forall value. Text -> value -> KeywordTrie value -> KeywordTrie value
insertKeyword word value (KeywordTrie ending children) =
    case DT.uncons word of
        Nothing -> KeywordTrie (Just value) children
        Just (character, rest) ->
            KeywordTrie ending (Map.alter insertRest character children)
          where
            insertRest :: Maybe (KeywordTrie value) -> Maybe (KeywordTrie value)
            insertRest = Just . insertKeyword rest value . fromMaybe emptyTrie

-- | What may come next in a trie: its next characters, and the end if a
-- word ends there.
expectedAfter :: KeywordTrie value -> Text
expectedAfter (KeywordTrie ending children) =
    alternatives $
        map DT.show (Map.keys children) <> ["the end" | isJust ending]

-- | A word for each value of an enumeration: what 'show' prints for it. For
-- types whose 'show' prints a plain name, such as 'Bool' or a type of units.
--
-- >>> runFold (enumFold @Bool) "True"
-- Right True
enumFold
    :: forall value
     . (Bounded value, Enum value, Show value)
    => FillingFold value
enumFold =
    keywordFold [(DT.show value, value) | value <- [minBound .. maxBound]]

--------------------------------------------------------------------------------
-- Text

-- | Where a one-character filling has got to.
data CharReading
    = CharNone
    | CharRead !Char
    | CharRejected !Text

-- | Exactly one character.
--
-- >>> runFold charFold "ab"
-- Left "unexpected 'b', expecting the end"
charFold :: FillingFold Char
charFold =
    foldFilling @CharReading (DT.foldl' readCharacter) result rejection CharNone
  where
    readCharacter :: CharReading -> Char -> CharReading
    readCharacter CharNone character = CharRead character
    readCharacter (CharRead _) character =
        CharRejected (unexpectedCharacter character "the end")
    readCharacter rejected@CharRejected{} _ = rejected

    result :: CharReading -> Either Text Char
    result CharNone = Left "expecting a character"
    result (CharRead character) = Right character
    result (CharRejected reason) = Left reason

    rejection :: CharReading -> Maybe Text
    rejection (CharRejected reason) = Just reason
    rejection _ = Nothing

-- | Any text but the empty one.
nonEmptyFold :: FillingFold Text
nonEmptyFold = spanFold "a character" (const True)

-- | Where a span filling has got to: its non-empty chunks so far in reverse,
-- or why it is rejected.
data SpanReading
    = SpanRead [Text]
    | SpanRejected !Text

-- | A non-empty text whose every character passes the test. The first
-- argument names the characters for messages. Each character is checked in
-- O(1), and the first one that fails is rejected at once. The text is built
-- only when it is looked at, which is O(n).
--
-- >>> runFold (spanFold "a letter" isAlpha) "ab1"
-- Left "unexpected '1', expecting a letter"
spanFold :: Text -> (Char -> Bool) -> FillingFold Text
spanFold description accepts =
    foldFilling @SpanReading readChunk result rejection (SpanRead [])
  where
    readChunk :: SpanReading -> Text -> SpanReading
    readChunk (SpanRead chunks) chunk
        | DT.null chunk = SpanRead chunks
        | otherwise = case DT.find (not . accepts) chunk of
            Nothing -> SpanRead (chunk : chunks)
            Just character ->
                SpanRejected (unexpectedCharacter character description)
    readChunk rejected@SpanRejected{} _ = rejected

    result :: SpanReading -> Either Text Text
    result (SpanRead []) = Left ("expecting " <> description)
    result (SpanRead chunks) = Right (concatReversed chunks)
    result (SpanRejected reason) = Left reason

    rejection :: SpanReading -> Maybe Text
    rejection (SpanRejected reason) = Just reason
    rejection _ = Nothing

--------------------------------------------------------------------------------
-- Combinators

-- | Either fold: both read every chunk, until one of them rejects the
-- filling; from then on, only the other one reads. When both accept, the
-- left one's filling counts. The filling is rejected when both reject it,
-- with both reasons.
--
-- >>> runFold (orFold naturalFold (keywordFold [("none", 0)])) "none"
-- Right 0
-- >>> runFold (orFold naturalFold (keywordFold [("none", 0)])) "x"
-- Left "unexpected 'x', expecting a digit; unexpected 'x', expecting 'n'"
orFold
    :: forall filling
     . FillingFold filling
    -> FillingFold filling
    -> FillingFold filling
orFold leftFold rightFold =
    case (fillingRejected leftFold, fillingRejected rightFold) of
        (Just leftReason, Just rightReason) ->
            rejectedFold (bothReasons leftReason rightReason)
        (Just leftReason, Nothing) ->
            mapReasons (bothReasons leftReason) rightFold
        (Nothing, Just rightReason) ->
            mapReasons (`bothReasons` rightReason) leftFold
        (Nothing, Nothing) -> FillingFold soFar Nothing more
  where
    soFar :: Either Text filling
    soFar = case fillingSoFar leftFold of
        Right filling -> Right filling
        Left leftReason ->
            first (bothReasons leftReason) (fillingSoFar rightFold)

    more :: Text -> FillingFold filling
    more chunk = orFold (foldMore leftFold chunk) (foldMore rightFold chunk)

-- | 'orFold' for folds of different fillings.
--
-- >>> runFold (eitherFold naturalFold (keywordFold [("none", ())])) "12"
-- Right (Left 12)
eitherFold
    :: FillingFold left -> FillingFold right -> FillingFold (Either left right)
eitherFold leftFold rightFold = orFold (Left <$> leftFold) (Right <$> rightFold)

-- | A check on the filling, such as a range. It runs when the filling is
-- looked at, so a filling that fails it is not rejected early.
--
-- >>> let percent value = if value > 100 then Left "above 100" else Right value
-- >>> runFold (validateFold percent naturalFold) "250"
-- Left "above 100"
validateFold
    :: (filling -> Either Text checked)
    -> FillingFold filling
    -> FillingFold checked
validateFold check holeFold =
    FillingFold
        { fillingSoFar = fillingSoFar holeFold >>= check
        , fillingRejected = fillingRejected holeFold
        , foldMore = validateFold check . foldMore holeFold
        }

-- | Two parts, split at the first separator: the first fold reads the text
-- before it, and the second fold the rest. The first part is rejected as
-- soon as the separator arrives if it isn't a filling by then. The first
-- part can't hold the separator; the second can.
--
-- A hole's filling ends at the hole's delimiter, so the separator must not
-- be where the delimiter starts.
--
-- >>> runFold (pairFold ' ' naturalFold naturalFold) "4"
-- Left "expecting ' '"
pairFold
    :: forall firstPart secondPart
     . Char
    -> FillingFold firstPart
    -> FillingFold secondPart
    -> FillingFold (firstPart, secondPart)
pairFold separator firstFold secondFold =
    FillingFold
        { -- The first part's reason, or else that the separator is missing.
          fillingSoFar =
            fillingSoFar firstFold >> Left ("expecting " <> DT.show separator)
        , fillingRejected = fillingRejected firstFold
        , foldMore = more
        }
  where
    more :: Text -> FillingFold (firstPart, secondPart)
    more chunk = case DT.break (== separator) chunk of
        (beforeSeparator, rest)
            | DT.null rest ->
                pairFold
                    separator
                    (foldMore firstFold beforeSeparator)
                    secondFold
            | otherwise ->
                case fillingSoFar (foldMore firstFold beforeSeparator) of
                    Left reason -> rejectedFold reason
                    Right firstValue ->
                        (,) firstValue
                            <$> foldMore secondFold (DT.drop 1 rest)

-- | One or more items, separated by the separator, each read by the fold.
-- An item is rejected as soon as the separator after it arrives if it
-- isn't a filling by then. Items can't hold the separator.
--
-- >>> runFold (listFold ',' naturalFold) "1,2,3"
-- Right [1,2,3]
-- >>> runFold (listFold ',' naturalFold) "1,,3"
-- Left "expecting a digit"
listFold :: forall item. Char -> FillingFold item -> FillingFold [item]
listFold separator itemFold = afterItems [] itemFold
  where
    -- The items read so far in reverse, and the fold of the current item.
    afterItems :: [item] -> FillingFold item -> FillingFold [item]
    afterItems itemsSoFar currentFold =
        FillingFold
            { fillingSoFar =
                (\lastItem -> reverse (lastItem : itemsSoFar))
                    <$> fillingSoFar currentFold
            , fillingRejected = fillingRejected currentFold
            , foldMore = more itemsSoFar currentFold
            }

    more :: [item] -> FillingFold item -> Text -> FillingFold [item]
    more itemsSoFar currentFold chunk =
        case DT.break (== separator) chunk of
            (beforeSeparator, rest)
                | DT.null rest ->
                    afterItems itemsSoFar (foldMore currentFold beforeSeparator)
                | otherwise ->
                    case fillingSoFar (foldMore currentFold beforeSeparator) of
                        Left reason -> rejectedFold reason
                        Right finished ->
                            foldMore
                                (afterItems (finished : itemsSoFar) itemFold)
                                (DT.drop 1 rest)

-- | A fold that has rejected its filling for good.
rejectedFold :: Text -> FillingFold filling
rejectedFold reason =
    FillingFold
        { fillingSoFar = Left reason
        , fillingRejected = Just reason
        , foldMore = const (rejectedFold reason)
        }

-- | A fold whose reasons are changed by the function.
mapReasons :: (Text -> Text) -> FillingFold filling -> FillingFold filling
mapReasons change holeFold =
    FillingFold
        { fillingSoFar = first change (fillingSoFar holeFold)
        , fillingRejected = change <$> fillingRejected holeFold
        , foldMore = mapReasons change . foldMore holeFold
        }

-- | The reasons of two alternatives that both fail.
bothReasons :: Text -> Text -> Text
bothReasons leftReason rightReason = leftReason <> "; " <> rightReason

--------------------------------------------------------------------------------
-- Helpers

-- | The message for a character a fold doesn't expect.
unexpectedCharacter :: Char -> Text -> Text
unexpectedCharacter character expected =
    "unexpected " <> DT.show character <> ", expecting " <> expected

-- | Alternatives for a message: @'a', 'b' or 'c'@.
alternatives :: [Text] -> Text
alternatives items = case reverse items of
    [] -> "nothing"
    [only] -> only
    lastItem : earlier ->
        DT.intercalate ", " (reverse earlier) <> " or " <> lastItem

-- | An optional @-@, as the function to apply to the number that follows.
negative :: (Num number) => Parsec Void Text (number -> number)
negative = option id (negate <$ char '-')

-- | Run a parser on all of a text.
runParsec :: Parsec Void Text result -> Text -> Either Text result
runParsec parser =
    first (DT.pack . errorBundlePretty) . parse (parser <* eof) "filling"

--------------------------------------------------------------------------------
-- Instances

-- | An optional @-@ and decimal digits, within the range of 'Int'.
instance HoleFilling Text Int where
    fillingToText :: Int -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Int)
    fillingFold = Just boundedFold

-- | Decimal digits, within the range of 'Word'.
instance HoleFilling Text Word where
    fillingToText :: Word -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Word)
    fillingFold = Just boundedFold

-- | Decimal digits.
instance HoleFilling Text Natural where
    fillingToText :: Natural -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Natural)
    fillingFold = Just naturalFold

-- | An optional @-@ and decimal digits.
instance HoleFilling Text Integer where
    fillingToText :: Integer -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Integer)
    fillingFold = Just integerFold

-- | What 'show' prints for a finite 'Double'.
instance HoleFilling Text Double where
    fillingToText :: Double -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Double)
    fillingFold = Just realFloatFold

-- | What 'show' prints for a finite 'Float'.
instance HoleFilling Text Float where
    fillingToText :: Float -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Float)
    fillingFold = Just realFloatFold

-- | @True@ or @False@, as 'show' prints them.
instance HoleFilling Text Bool where
    fillingToText :: Bool -> Text
    fillingToText = DT.show

    fillingFold :: Maybe (FillingFold Bool)
    fillingFold = Just enumFold
