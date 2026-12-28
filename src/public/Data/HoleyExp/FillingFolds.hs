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
filling a chunk at a time: it checks each character as it arrives. At the
first character that can't belong to the filling, it ends at the longest
text read that makes a filling, handing back the rest, or rejects the
filling when no text read makes one.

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
    decimalFold,

    -- * Durations
    clockFold,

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
import Data.Either                (fromRight)
import Data.HoleyExp.HExpInternal (FillingFold (..),
                                   HoleFilling (..),
                                   concatReversed,
                                   endedFold,
                                   fillingStopped,
                                   foldChunks,
                                   foldFilling,
                                   rejectedFold,
                                   runFold)
import Data.Map.Strict            (Map)
import Data.Map.Strict            qualified as Map
import Data.Maybe                 (fromMaybe,
                                   isJust)
import Data.Ratio                 ((%))
import Data.Text                  (Text)
import Data.Text                  qualified as DT
import Data.Void                  (Void)
import Data.Word                  (Word64)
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

-- | A number of a bounded integral type, such as 'Int' or
-- t'Data.Word.Word8': digits, after an optional @-@ when the type has
-- negative numbers. The number is checked against the bounds on each digit,
-- and is rejected at once when it leaves them.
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
    | -- | Whether the number is negative, and its digits so far.
      DigitsRead !Bool !Magnitude
    | DigitsRejected !Text

-- | The value of decimal digits read one at a time: the value of the digits
-- before the block; the block, the last digits read, in a 'Word64' (the
-- same width on every target, so that a block never wraps); and how many
-- digits the block holds. Each digit costs O(1), except that a big number
-- costs O(n) 'Integer' work once every 'blockDigits' digits.
data Magnitude = Magnitude !Integer !Word64 !Int

-- | No digits.
noDigits :: Magnitude
noDigits = Magnitude 0 0 0

-- | The most digits a block holds. Any 19 digits fit in a 'Word64'.
blockDigits :: Int
blockDigits = 19

-- | The value of a full block's place: 10 to the power 'blockDigits'.
blockBase :: Integer
blockBase = 10 ^ blockDigits

-- | Read one more digit, given as its value.
pushDigit :: Magnitude -> Word64 -> Magnitude
pushDigit (Magnitude high block blockLength) digit
    | blockLength < blockDigits =
        Magnitude high (block * 10 + digit) (blockLength + 1)
    | otherwise = Magnitude (high * blockBase + toInteger block) digit 1

-- | The value of the digits read. O(1) while there are at most 19
-- significant digits.
magnitudeValue :: Magnitude -> Integer
magnitudeValue (Magnitude 0 block _) = toInteger block
magnitudeValue (Magnitude high block blockLength) =
    high * 10 ^ blockLength + toInteger block

-- | The value of a decimal digit character.
digitValue :: Char -> Word64
digitValue = fromIntegral . digitToInt

-- | An optional @-@, when it is allowed, and decimal digits, within the
-- limits if there are any.
--
-- Digits build up in a t'Magnitude'. With limits, the number is checked on
-- each digit, in O(1) while it has at most 19 significant digits.
digitsFold
    :: forall number. (Num number) => Bool -> Maybe Limits -> FillingFold number
digitsFold allowsMinus limits =
    foldFilling @DigitsReading
        readCharacter
        result
        rejection
        DigitsStart
  where
    readCharacter :: DigitsReading -> Char -> DigitsReading
    readCharacter DigitsStart '-'
        | allowsMinus = DigitsMinus
    readCharacter DigitsStart character =
        readDigit False noDigits character startExpecting
    readCharacter DigitsMinus character =
        readDigit True noDigits character "a digit"
    readCharacter (DigitsRead isNegative digits) character =
        readDigit isNegative digits character "a digit"
    readCharacter rejected@DigitsRejected{} _ = rejected

    readDigit :: Bool -> Magnitude -> Char -> Text -> DigitsReading
    readDigit isNegative digits character expected
        | isDigit character =
            checked isNegative (pushDigit digits (digitValue character))
        | otherwise = DigitsRejected (unexpectedCharacter character expected)

    checked :: Bool -> Magnitude -> DigitsReading
    checked isNegative digits = case limits of
        Just (Limits negativeLimit positiveLimit outOfRange)
            | magnitudeValue digits
                > (if isNegative then negativeLimit else positiveLimit) ->
                DigitsRejected outOfRange
        _ -> DigitsRead isNegative digits

    startExpecting :: Text
    startExpecting = if allowsMinus then "'-' or a digit" else "a digit"

    result :: DigitsReading -> Either Text number
    result DigitsStart = Left ("expecting " <> startExpecting)
    result DigitsMinus = Left "expecting a digit"
    result (DigitsRead isNegative digits) =
        Right . fromInteger $ withSign isNegative (magnitudeValue digits)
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
-- rounded conversion reads every digit. Whether a text is a number is found
-- by converting it, so finding where the fold ends costs O(digits) for each
-- character of the chunk that stops it, once.
--
-- >>> runFold (realFloatFold @Double) "5."
-- Left "expecting a digit"
realFloatFold :: forall number. (RealFloat number) => FillingFold number
realFloatFold =
    foldChunks @FloatReading
        readChunk
        result
        rejection
        (FloatReading FloatStart [])
  where
    readChunk :: FloatReading -> Text -> FloatReading
    readChunk (FloatReading state chunks) chunk =
        FloatReading (DT.foldl' readCharacter state chunk) (chunk : chunks)

    -- The state after one more character.
    readCharacter :: FloatState -> Char -> FloatState
    readCharacter =
        advanceOrReject advance stateRejection FloatRejected expecting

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

    -- Why a filling is rejected, if it is.
    rejection :: FloatReading -> Maybe Text
    rejection (FloatReading state _) = stateRejection state

    -- Why a state is rejected, if it is.
    stateRejection :: FloatState -> Maybe Text
    stateRejection (FloatRejected reason) = Just reason
    stateRejection _ = Nothing

--------------------------------------------------------------------------------
-- Exact decimals

-- | Where a decimal filling has got to. Each state past the sign holds
-- whether the number is negative and all its digits so far; a fraction
-- also holds how many of them come after the point.
data DecimalReading
    = DecimalStart
    | DecimalMinus
    | DecimalWhole !Bool !Magnitude
    | DecimalPoint !Bool !Magnitude
    | DecimalFraction !Bool !Magnitude !Int
    | DecimalRejected !Text

-- | An exact decimal: an optional @-@, digits, and an optional @.@ and
-- digits. It rejects @.5@, @5.@, @+3@ and exponents. Each character costs
-- O(1), as in 'integerFold'; the fraction is built only when it is looked
-- at.
--
-- >>> runFold decimalFold "102.5"
-- Right (205 % 2)
-- >>> runFold decimalFold "1e3"
-- Left "unexpected 'e', expecting a digit or '.'"
decimalFold :: FillingFold Rational
decimalFold =
    foldFilling @DecimalReading
        (advanceOrReject advance rejection DecimalRejected expecting)
        result
        rejection
        DecimalStart
  where
    advance :: DecimalReading -> Char -> Maybe DecimalReading
    advance state character = case state of
        DecimalStart
            | character == '-' -> Just DecimalMinus
            | otherwise -> digitTo (DecimalWhole False noDigits)
        DecimalMinus -> digitTo (DecimalWhole True noDigits)
        DecimalWhole isNegative digits
            | character == '.' -> Just (DecimalPoint isNegative digits)
            | otherwise -> digitTo state
        DecimalPoint isNegative digits ->
            digitTo (DecimalFraction isNegative digits 0)
        DecimalFraction{} -> digitTo state
        DecimalRejected _ -> Nothing
      where
        -- The state after the digit, if the character is one.
        digitTo :: DecimalReading -> Maybe DecimalReading
        digitTo next
            | isDigit character = Just (pushTo next)
            | otherwise = Nothing

        pushTo :: DecimalReading -> DecimalReading
        pushTo next = case next of
            DecimalWhole isNegative digits ->
                DecimalWhole isNegative (pushDigit digits digit)
            DecimalFraction isNegative digits fractionLength ->
                DecimalFraction
                    isNegative
                    (pushDigit digits digit)
                    (fractionLength + 1)
            _ -> next

        digit :: Word64
        digit = digitValue character

    -- What may come next in a state.
    expecting :: DecimalReading -> Text
    expecting state = case state of
        DecimalStart -> "'-' or a digit"
        DecimalWhole{} -> "a digit or '.'"
        _ -> "a digit"

    result :: DecimalReading -> Either Text Rational
    result state = case state of
        DecimalWhole isNegative digits ->
            Right (decimalValue isNegative digits 0)
        DecimalFraction isNegative digits fractionLength ->
            Right (decimalValue isNegative digits fractionLength)
        DecimalRejected reason -> Left reason
        _ -> Left ("expecting " <> expecting state)

    -- The value of a decimal: whether it is negative, its digits, and how
    -- many of them follow the point.
    decimalValue :: Bool -> Magnitude -> Int -> Rational
    decimalValue isNegative digits fractionLength =
        withSign isNegative (magnitudeValue digits) % (10 ^ fractionLength)

    rejection :: DecimalReading -> Maybe Text
    rejection (DecimalRejected reason) = Just reason
    rejection _ = Nothing

--------------------------------------------------------------------------------
-- Durations

-- | Where a clock filling has got to.
data ClockReading
    = ClockStart
    | -- | The digits of the first field.
      ClockFirst !Magnitude
    | -- | The value of the fields before this one, in this field's unit; how
      -- many fields after the first there are, this one included; and how
      -- many digits this field has, and their value.
      ClockLater !Integer !Int !Int !Word64
    | ClockRejected !Text

-- | A duration on a clock, as seconds: @ss@, @m:ss@ or @h:mm:ss@. The first
-- field has any number of digits; each later field has two digits and is
-- below 60. Each character costs O(1), as in 'naturalFold'.
--
-- >>> runFold clockFold "1:30:05"
-- Right 5405
-- >>> runFold clockFold "1:60"
-- Left "unexpected '6', expecting a digit from 0 to 5"
clockFold :: FillingFold Natural
clockFold =
    foldFilling @ClockReading
        (advanceOrReject advance rejection ClockRejected expecting)
        result
        rejection
        ClockStart
  where
    advance :: ClockReading -> Char -> Maybe ClockReading
    advance state character = case state of
        ClockStart
            | isDigit character -> Just (ClockFirst (pushDigit noDigits digit))
        ClockFirst digits
            | isDigit character -> Just (ClockFirst (pushDigit digits digit))
            | character == ':' ->
                Just (ClockLater (magnitudeValue digits) 1 0 0)
        ClockLater before fields 0 _
            | isDigit character && digit <= 5 ->
                Just (ClockLater before fields 1 digit)
        ClockLater before fields 1 tens
            | isDigit character ->
                Just (ClockLater before fields 2 (tens * 10 + digit))
        ClockLater before fields 2 value
            | character == ':' && fields < 2 ->
                Just (ClockLater (withField before value) (fields + 1) 0 0)
        _ -> Nothing
      where
        digit :: Word64
        digit = digitValue character

    -- What may come next in a state.
    expecting :: ClockReading -> Text
    expecting state = case state of
        ClockFirst _ -> "a digit or ':'"
        ClockLater _ _ 0 _ -> "a digit from 0 to 5"
        ClockLater _ fields 2 _
            | fields < 2 -> "':' or the end"
            | otherwise -> "the end"
        _ -> "a digit"

    result :: ClockReading -> Either Text Natural
    result state = case state of
        ClockFirst digits -> Right (fromInteger (magnitudeValue digits))
        ClockLater before _ 2 value ->
            Right (fromInteger (withField before value))
        ClockRejected reason -> Left reason
        _ -> Left ("expecting " <> expecting state)

    -- The value of the fields before a field, joined with the field's own
    -- value, in the field's unit.
    withField :: Integer -> Word64 -> Integer
    withField before value = before * 60 + toInteger value

    rejection :: ClockReading -> Maybe Text
    rejection (ClockRejected reason) = Just reason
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
        readCharacter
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
    foldFilling @CharReading readCharacter result rejection CharNone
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

-- | A non-empty text whose every character passes the test. The first argument
-- is the error message when a character fails the test. Each character is
-- checked in O(1), and the first one that fails is rejected at once. The text
-- is built only when it is looked at, which is O(n).
--
-- >>> runFold (spanFold "a letter" isAlpha) "ab1"
-- Left "unexpected '1', expecting a letter"
spanFold :: Text -> (Char -> Bool) -> FillingFold Text
spanFold description accepts =
    foldChunks @SpanReading readChunk result rejection (SpanRead [])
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

-- | Either fold: both read every chunk. When both accept, the left one's
-- filling counts. The filling is rejected when both reject it, with both
-- reasons as they are now. It ends once neither still reads and one has
-- ended: at the longer reading, or the left one's when they are as long.
-- When the end is the right fold's, its value is the left fold's filling
-- at the text before that end, if the left fold shows one there: the left
-- one counts when both read the same text. It keeps the fold laws
-- whenever both folds do.
--
-- Reading a rejected fold on costs one more step per chunk, O(1) for the
-- ready-made folds. Until the right fold ends or rejects, the either fold
-- also keeps the chunks read, shared rather than copied. When the right
-- fold ends, the left fold reads the text before that end once more, when
-- the end's value is looked at: O(that text), plus what the left fold
-- costs over it.
--
-- >>> runFold (orFold naturalFold (keywordFold [("none", 0)])) "none"
-- Right 0
-- >>> runFold (orFold naturalFold (keywordFold [("none", 0)])) "x"
-- Left "unexpected 'x', expecting a digit; unexpected 'x', expecting 'n'"
-- >>> let percent value = if value > 100 then Left "above 100" else Right value
-- >>> let small = boundedFold @Int8
-- >>> let percentOrSmall = eitherFold (validateFold percent naturalFold) small
-- >>> fillingEnded (foldMore percentOrSmall "1000,")
-- Just (Left 100,"0,")
orFold
    :: forall filling
     . FillingFold filling
    -> FillingFold filling
    -> FillingFold filling
orFold leftFold = alternativesWith (LeftSince leftFold []) leftFold

-- | What the either fold keeps of its left fold's past, so that the right
-- fold's end can take the left fold's filling at the same text.
data LeftPast filling
    = -- | The right fold reads on: the left fold before any text, and the
      -- chunks read since, in reverse.
      LeftSince (FillingFold filling) [Text]
    | -- | The right fold has ended, with its value settled, or has
      -- rejected, so it never ends: nothing is kept.
      LeftForgotten

-- | The either fold of two folds that have read the same text, given what
-- it keeps of the left fold's past. Once the right fold has ended, the
-- value of its end is settled ('settledRightValue') and the past is
-- dropped; once it has rejected, the past is dropped too.
alternativesWith
    :: forall filling
     . LeftPast filling
    -> FillingFold filling
    -> FillingFold filling
    -> FillingFold filling
alternativesWith leftPast leftFold rightFold =
    FillingFold
        { fillingSoFar = soFar
        , fillingRejected = bothReasons <$> leftRejected <*> rightRejected
        , fillingEnded = ended
        , foldMore = more
        }
  where
    -- What is kept of the left fold's past from here on, and the right
    -- fold, with the value of its end settled once it has ended. The
    -- rejection is looked at first: a lawful fold is never both rejected
    -- and ended, and a rejected one never ends.
    pastKept :: LeftPast filling
    settledRight :: FillingFold filling
    (pastKept, settledRight) = case leftPast of
        LeftSince leftStart chunksRead
            | isJust (fillingRejected rightFold) -> (LeftForgotten, rightFold)
            | Just (rightValue, handedBack) <- fillingEnded rightFold ->
                ( LeftForgotten
                , withEndValue
                    ( settledRightValue
                        leftStart
                        chunksRead
                        rightValue
                        handedBack
                    )
                    rightFold
                )
        _ -> (leftPast, rightFold)

    -- Why each side has rejected, if it has. A rejected side is still
    -- read: a lawful fold's reason may change after it rejects, and a
    -- reason kept from the rejection would depend on where the input
    -- was cut.
    leftRejected, rightRejected :: Maybe Text
    leftRejected = fillingRejected leftFold
    rightRejected = fillingRejected rightFold

    -- The whole reading: the left filling, or else the right one; a
    -- rejected side gives its reason as it is now.
    soFar :: Either Text filling
    soFar = case (leftRejected, rightRejected) of
        (Just leftReason, Just rightReason) ->
            Left (bothReasons leftReason rightReason)
        (Just leftReason, Nothing) ->
            first (bothReasons leftReason) (fillingSoFar rightFold)
        (Nothing, Just rightReason) ->
            first (`bothReasons` rightReason) (fillingSoFar leftFold)
        (Nothing, Nothing) -> case fillingSoFar leftFold of
            Right filling -> Right filling
            Left leftReason ->
                first (bothReasons leftReason) (fillingSoFar rightFold)

    -- The end: the other side's once one has rejected, and otherwise the
    -- longer reading once both have ended. Both have read the same text,
    -- so the shorter text handed back is the longer reading.
    ended :: Maybe (filling, Text)
    ended = case (leftRejected, rightRejected) of
        (Just _, Just _) -> Nothing
        (Just _, Nothing) -> fillingEnded settledRight
        (Nothing, Just _) -> fillingEnded leftFold
        (Nothing, Nothing) ->
            case (fillingEnded leftFold, fillingEnded settledRight) of
                (Just leftEnd@(_, leftBack), Just rightEnd@(_, rightBack))
                    | DT.length rightBack < DT.length leftBack ->
                        Just rightEnd
                    | otherwise -> Just leftEnd
                _ -> Nothing

    -- Both sides read every chunk, and the past kept grows by it.
    more :: Text -> FillingFold filling
    more chunk =
        alternativesWith
            (pastAfter chunk)
            (foldMore leftFold chunk)
            (foldMore settledRight chunk)

    -- The past kept, after reading a chunk.
    pastAfter :: Text -> LeftPast filling
    pastAfter chunk = case pastKept of
        LeftSince leftStart chunksRead ->
            LeftSince leftStart (chunk : chunksRead)
        LeftForgotten -> LeftForgotten

-- | The value of the right fold's end, from the left fold before any text,
-- the chunks read in reverse, and the right fold's end: the left fold's
-- filling at the text before that end if it shows one, since the left one
-- counts when both read the same text, and otherwise the right fold's
-- value. O(text read), plus what the left fold costs over the text before
-- the end, once, when the value is looked at.
settledRightValue
    :: forall filling
     . FillingFold filling
    -> [Text]
    -> filling
    -> Text
    -> filling
settledRightValue leftStart chunksRead rightValue handedBack =
    fromRight rightValue (runFold leftStart textBeforeEnd)
  where
    -- The text read before the right fold's end. A lawful fold hands back
    -- a suffix of the text it has read.
    textBeforeEnd :: Text
    textBeforeEnd =
        DT.dropEnd (DT.length handedBack) (concatReversed chunksRead)

-- | A fold with the value of its end replaced, reading on as the fold
-- does.
withEndValue :: filling -> FillingFold filling -> FillingFold filling
withEndValue endValue sideFold =
    sideFold
        { fillingEnded = first (const endValue) <$> fillingEnded sideFold
        , foldMore = withEndValue endValue . foldMore sideFold
        }

-- | 'orFold' for folds of different fillings. It keeps the fold laws
-- whenever both folds do, as 'orFold' does.
--
-- >>> runFold (eitherFold naturalFold (keywordFold [("none", ())])) "12"
-- Right (Left 12)
eitherFold
    :: FillingFold left -> FillingFold right -> FillingFold (Either left right)
eitherFold leftFold rightFold = orFold (Left <$> leftFold) (Right <$> rightFold)

-- | A check on the filling, such as a range. It runs when the filling is
-- looked at, so a filling that fails it is not rejected early. When the fold
-- ends, the check runs on its filling, and a filling that fails it is
-- rejected. Then the check's reason is also what the whole text read makes
-- ('fillingSoFar'), whatever text follows the end. A filling that passes
-- stays the fold's value as more text is read, and what the whole text read
-- makes is the inner fold's whole reading through the check.
--
-- >>> let percent value = if value > 100 then Left "above 100" else Right value
-- >>> runFold (validateFold percent naturalFold) "250"
-- Left "above 100"
-- >>> runFold (validateFold percent naturalFold) "250x"
-- Left "above 100"
validateFold
    :: forall filling checked
     . (filling -> Either Text checked)
    -> FillingFold filling
    -> FillingFold checked
validateFold check holeFold =
    case fillingEnded holeFold of
        Just (value, _) -> case check value of
            -- Not the inner whole reading through the check: it may be a
            -- filling the check accepts, though the check rejected the
            -- value, and a rejected fold's whole reading must be a reason.
            Left reason -> rejectedFold reason
            Right checked -> checkedEnd checked holeFold
        Nothing ->
            FillingFold
                { fillingSoFar = checkedSoFar
                , fillingRejected = fillingRejected holeFold
                , fillingEnded = Nothing
                , foldMore = validateFold check . foldMore holeFold
                }
  where
    -- What the whole text read makes, through the check.
    checkedSoFar :: Either Text checked
    checkedSoFar = fillingSoFar holeFold >>= check

    -- The fold once the inner fold has ended with a value the check
    -- accepted: ended with the checked value and the text the inner fold
    -- hands back, with the inner fold's whole reading through the check.
    -- It keeps reading through the inner fold, since a lawful fold's whole
    -- reading may change after its end; a reading kept from the end would
    -- depend on where the input was cut. The check runs once on the value.
    checkedEnd :: checked -> FillingFold filling -> FillingFold checked
    checkedEnd checked innerFold =
        FillingFold
            { fillingSoFar = fillingSoFar innerFold >>= check
            , fillingRejected = Nothing
            , fillingEnded =
                (\(_, handedBack) -> (checked, handedBack))
                    <$> fillingEnded innerFold
            , foldMore = checkedEnd checked . foldMore innerFold
            }

-- | Two parts, split at the first separator: the first fold reads the text
-- before it, and the second fold the rest. The first part is rejected as
-- soon as the separator arrives if it isn't a filling by then, or as soon as
-- it ends before the separator. The first part can't hold the separator;
-- the second can. The pair ends when the second part ends. Once the first
-- part has ended before the separator, the first part's fold reads every
-- later text, and the pair's reason is its reason as it reads on.
--
-- >>> runFold (pairFold ' ' naturalFold naturalFold) "4"
-- Left "expecting ' '"
pairFold
    :: forall firstPart secondPart
     . Char
    -> FillingFold firstPart
    -> FillingFold secondPart
    -> FillingFold (firstPart, secondPart)
pairFold separator firstFold secondFold
    | endsEarly firstFold = endedEarly firstFold
    | otherwise =
        FillingFold
            { fillingSoFar = soFar
            , fillingRejected = fillingRejected firstFold
            , fillingEnded = Nothing
            , foldMore = more
            }
  where
    -- The first part's reason, or else that the separator is missing.
    soFar :: Either Text (firstPart, secondPart)
    soFar = fillingSoFar firstFold >> Left expecting

    -- The reason when the separator is missing.
    expecting :: Text
    expecting = "expecting " <> DT.show separator

    -- The pair after reading a chunk.
    more :: Text -> FillingFold (firstPart, secondPart)
    more chunk = case DT.break (== separator) chunk of
        (beforeSeparator, rest)
            | DT.null rest -> pairFold separator firstBefore secondFold
            -- An early end inside the chunk reads on as one seen at a
            -- chunk's end does, so that where the input was cut doesn't
            -- matter.
            | endsEarly firstBefore -> foldMore (endedEarly firstBefore) rest
            | otherwise ->
                case readingAt firstBefore of
                    Left reason -> rejectedFold reason
                    Right firstValue ->
                        (,) firstValue
                            <$> foldMore secondFold (DT.drop 1 rest)
          where
            -- The first part, having read the chunk up to the separator.
            firstBefore :: FillingFold firstPart
            firstBefore = foldMore firstFold beforeSeparator

    -- The pair once its first part has ended before the separator:
    -- rejected, with the first part's reason, or else that the separator
    -- is missing. It keeps reading every later text, separators included,
    -- through the first part's fold, since a lawful fold's whole reading
    -- may change after its end; a reason kept from the end would depend on
    -- where the input was cut.
    endedEarly :: FillingFold firstPart -> FillingFold (firstPart, secondPart)
    endedEarly firstPartFold =
        FillingFold
            { fillingSoFar = Left reason
            , fillingRejected = Just reason
            , fillingEnded = Nothing
            , foldMore = endedEarly . foldMore firstPartFold
            }
      where
        -- The first part's reason, or else that the separator is missing.
        reason :: Text
        reason = either id (const expecting) (fillingSoFar firstPartFold)

-- | One or more items, separated by the separator, each read by the fold.
-- An item is rejected as soon as the separator after it arrives if it
-- isn't a filling by then. Items can't hold the separator. The list ends
-- when an item ends, or at the items before a separator when the item
-- after it is rejected. Once the list has stopped, the current item's fold
-- reads every later text, and what the whole text read makes is its whole
-- reading as it reads on, after the items before it.
--
-- >>> runFold (listFold ',' naturalFold) "1,2,3"
-- Right [1,2,3]
-- >>> runFold (listFold ',' naturalFold) "1,,3"
-- Left "expecting a digit"
listFold :: forall item. Char -> FillingFold item -> FillingFold [item]
listFold separator itemFold = afterItems [] [] itemFold
  where
    -- The items read so far in reverse, the text read since the last
    -- separator (included) in reverse, and the fold of the current item.
    afterItems :: [item] -> [Text] -> FillingFold item -> FillingFold [item]
    afterItems itemsSoFar sinceSeparator currentFold
        -- Once stopped, the list keeps reading through the item's fold,
        -- since a lawful fold's whole reading may change after its end,
        -- and its reason after it rejects; a reading kept from the stop
        -- would depend on where the input was cut.
        | Just (_, handedBack) <- fillingEnded currentFold
        , not (DT.null handedBack) =
            withItems <$> currentFold
        | isJust (fillingRejected currentFold) =
            if null itemsSoFar
                then withItems <$> currentFold
                else
                    endedAtItems
                        (reverse itemsSoFar)
                        sinceSeparator
                        currentFold
        | otherwise =
            FillingFold
                { fillingSoFar = soFar
                , fillingRejected = Nothing
                , fillingEnded = Nothing
                , foldMore = more itemsSoFar sinceSeparator currentFold
                }
      where
        -- What the whole text read makes.
        soFar :: Either Text [item]
        soFar = withItems <$> fillingSoFar currentFold

        -- The items read so far, followed by the current one.
        withItems :: item -> [item]
        withItems lastItem = reverse (lastItem : itemsSoFar)

    -- The list once the item after a separator is rejected: ended at the
    -- items before it, handing back the text since that separator, in
    -- reverse. It keeps reading through the rejected item's fold.
    endedAtItems :: [item] -> [Text] -> FillingFold item -> FillingFold [item]
    endedAtItems items handedBack rejectedItemFold =
        FillingFold
            { -- A rejected fold's whole reading is a reason, so the append
              -- never runs.
              fillingSoFar =
                (\lastItem -> items <> [lastItem])
                    <$> fillingSoFar rejectedItemFold
            , fillingRejected = Nothing
            , fillingEnded = Just (items, concatReversed handedBack)
            , foldMore = \newText ->
                endedAtItems
                    items
                    (newText : handedBack)
                    (foldMore rejectedItemFold newText)
            }

    -- The list after reading a chunk, with the items read so far in
    -- reverse, the text read since the last separator in reverse, and the
    -- fold of the current item.
    more :: [item] -> [Text] -> FillingFold item -> Text -> FillingFold [item]
    more itemsSoFar sinceSeparator currentFold chunk =
        case DT.break (== separator) chunk of
            (beforeSeparator, rest)
                | DT.null rest -> readBefore
                | fillingStopped readBefore -> foldMore readBefore rest
                | otherwise ->
                    case readingAt (foldMore currentFold beforeSeparator) of
                        Right finished ->
                            foldMore
                                ( afterItems
                                    (finished : itemsSoFar)
                                    [DT.take 1 rest]
                                    itemFold
                                )
                                (DT.drop 1 rest)
                        Left reason
                            | null itemsSoFar -> rejectedFold reason
                            | otherwise ->
                                endedFold
                                    (reverse itemsSoFar)
                                    (Left reason)
                                    (rest : beforeSeparator : sinceSeparator)
              where
                -- The list, having read the text before the separator.
                readBefore :: FillingFold [item]
                readBefore =
                    afterItems
                        itemsSoFar
                        (beforeSeparator : sinceSeparator)
                        (foldMore currentFold beforeSeparator)

-- | What a part makes when the text after it is a separator: its filling,
-- or its value if it has ended there, handing nothing back.
readingAt :: FillingFold part -> Either Text part
readingAt partFold = case fillingEnded partFold of
    Just (value, handedBack) | DT.null handedBack -> Right value
    _ -> fillingSoFar partFold

-- | A part has ended before a separator could follow it.
endsEarly :: FillingFold part -> Bool
endsEarly partFold = case fillingEnded partFold of
    Just (_, handedBack) -> not (DT.null handedBack)
    Nothing -> False

-- | The reasons of two alternatives that both fail.
bothReasons :: Text -> Text -> Text
bothReasons leftReason rightReason = leftReason <> "; " <> rightReason

--------------------------------------------------------------------------------
-- Helpers

-- | The step of a machine that advances on a character or rejects at it: a
-- rejected state stays as it is; any other goes where the character takes
-- it, or, if the character can't come next, is rejected with a message that
-- says what can. The arguments are where a character takes a state, why a
-- state is rejected, the rejected state for a reason, and what may come next
-- in a state. @state@ is the type of the machine's states.
advanceOrReject
    :: forall state
     . (state -> Char -> Maybe state)
    -> (state -> Maybe Text)
    -> (Text -> state)
    -> (state -> Text)
    -> state
    -> Char
    -> state
advanceOrReject advance rejection rejected expecting state character
    | isJust (rejection state) = state
    | otherwise =
        fromMaybe
            (rejected (unexpectedCharacter character (expecting state)))
            (advance state character)

-- | The message for a character a fold doesn't expect.
unexpectedCharacter :: Char -> Text -> Text
unexpectedCharacter character expected =
    "unexpected " <> DT.show character <> ", expecting " <> expected

-- | Alternatives for a message: @\'a\', \'b\' or \'c\'@.
alternatives :: [Text] -> Text
alternatives items = case reverse items of
    [] -> "nothing"
    [only] -> only
    lastItem : earlier ->
        DT.intercalate ", " (reverse earlier) <> " or " <> lastItem

-- | A magnitude with its sign.
withSign :: (Num number) => Bool -> number -> number
withSign isNegative magnitude =
    if isNegative then negate magnitude else magnitude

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
