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

This module also defines the @HoleFilling Text@ instances of the number
types. Each one reads back what its 'fillingToText' prints.
-}
module Data.HoleyExp.FillingFolds (
    -- * Numbers
    naturalFold,
    integerFold,
    boundedFold,
    realFloatFold,
) where

{- FOURMOLU_DISABLE -}
import Data.Bifunctor             (first)
import Data.Char                  (digitToInt,
                                   isDigit)
import Data.HoleyExp.HExpInternal (FillingFold,
                                   HoleFilling (..),
                                   concatReversed,
                                   foldFilling)
import Data.Maybe                 (fromMaybe)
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
-- Helpers

-- | The message for a character a fold doesn't expect.
unexpectedCharacter :: Char -> Text -> Text
unexpectedCharacter character expected =
    "unexpected " <> DT.show character <> ", expecting " <> expected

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
