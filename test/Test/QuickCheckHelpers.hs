{- |
Module      : QuickCheckHelpers
Description : General QuickCheck helpers for the specs
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

QuickCheck code that is not about holey expressions: coverage checks and
general generators.
-}
module Test.QuickCheckHelpers (
    -- * Coverage
    Check,
    atLeast,
    covering,
    nonTrivial,

    -- * Lists
    genListPair,

    -- * Texts
    genSplits,
    genNonEmptySplits,
    allNonEmptySplits,
    genShortText,
    genTextCharacter,
    genAnyText,
    genBiasedTo,

    -- * Numbers
    genExponentScale,
    genWordKey,
) where

{- FOURMOLU_DISABLE -}
import Data.List            (sort)
import Data.Text            (Text)
import Data.Text            qualified as DT
import Test.QuickCheck      (Arbitrary (arbitrary),
                             Gen,
                             Property,
                             Testable (property),
                             checkCoverage,
                             choose,
                             cover,
                             elements,
                             forAll,
                             frequency,
                             listOf,
                             sublistOf,
                             suchThat,
                             vectorOf)
import Test.QuickCheck.HExp (genLargeIndex)
{- FOURMOLU_ENABLE -}

-- | A minimum percentage, a label, and the case it measures.
type Check a = (Double, String, a -> Bool)

-- | A check that the case holds in at least the given percentage of tests.
atLeast :: Double -> String -> (a -> Bool) -> Check a
atLeast p l f = (p, l, f)

-- | The property, with each case of the input required to reach its
-- minimum.
covering :: (Testable prop) => [Check a] -> a -> prop -> Property
covering cs x p =
    checkCoverage $ foldr (\(n, l, f) q -> cover n (f x) l q) (property p) cs

-- | Runs a generator and checks each minimum. The property itself always
-- holds, so only the coverage can fail.
nonTrivial :: (Show a) => Gen a -> [Check a] -> Property
nonTrivial g cs = forAll g $ \x -> covering cs x True

-- | A pair @(xs, ys)@ of lists over the given values. @ys@ draws, in any
-- order and with repeats, from a random part of them, so at every size
-- some values of @xs@ are in @ys@ and some are not. One time in three,
-- @xs@ is a sublist of @ys@.
genListPair :: [a] -> Gen ([a], [a])
genListPair values = do
    part <- sublistOf values
    ys <- from part
    xs <- frequency [(1, sublistOf ys), (2, from values)]
    pure (xs, ys)
  where
    from :: [a] -> Gen [a]
    from vs = if null vs then pure [] else listOf (elements vs)

-- | A text cut at random points into pieces, some of them empty. The pieces
-- join back to the text.
genSplits :: Text -> Gen [Text]
genSplits text = do
    cuts <- sort <$> listOf (choose (0, DT.length text))
    pure (pieces 0 cuts)
  where
    pieces :: Int -> [Int] -> [Text]
    pieces from [] = [DT.drop from text]
    pieces from (cut : laterCuts) =
        DT.take (cut - from) (DT.drop from text) : pieces cut laterCuts

-- | A text cut at random points into non-empty pieces, for a matcher's
-- input: feeding the empty text ends the input. The pieces join back to the
-- text.
genNonEmptySplits :: Text -> Gen [Text]
genNonEmptySplits text = filter (not . DT.null) <$> genSplits text

-- | Every split of a text into non-empty pieces: @2^(n-1)@ of them for a
-- text of @n > 0@ characters, and the one with no pieces for the empty
-- text. The pieces of each join back to the text.
allNonEmptySplits :: Text -> [[Text]]
allNonEmptySplits text
    | DT.null text = [[]]
    | otherwise =
        [ DT.take pieceLength text : laterPieces
        | pieceLength <- [1 .. DT.length text]
        , laterPieces <- allNonEmptySplits (DT.drop pieceLength text)
        ]

-- | Up to 3 characters of the alphabet.
genShortText :: String -> Gen Text
genShortText alphabet = do
    count <- choose (0, 3)
    DT.pack <$> vectorOf count (elements alphabet)

-- | Any character that 'Text' keeps as it is: a Unicode scalar value. A
-- surrogate code point is left out: 'DT.pack' would replace it with
-- U+FFFD, and so make two distinct characters equal.
genTextCharacter :: Gen Char
genTextCharacter = arbitrary `suchThat` (not . isSurrogate)
  where
    -- Whether a character is a surrogate code point.
    isSurrogate :: Char -> Bool
    isSurrogate character = character >= '\xD800' && character <= '\xDFFF'

-- | A text of any characters ('genTextCharacter'), as long as the size
-- allows.
genAnyText :: Gen Text
genAnyText = DT.pack <$> listOf genTextCharacter

-- | A character of the pool half the time, when there is one; otherwise
-- any character ('genTextCharacter').
genBiasedTo :: String -> Gen Char
genBiasedTo pool
    | null pool = genTextCharacter
    | otherwise = frequency [(1, elements pool), (1, genTextCharacter)]

-- | A factor for floating-point numbers, so that 'show' prints them with no
-- exponent, a negative exponent or a positive one.
genExponentScale :: (Fractional number) => Gen number
genExponentScale = elements [1, 1e-5, 1e9]

-- | A key for a map or set of `Word`s: a small one most of the time, so that
-- the steps of a test meet on the same keys, or one just at or above the top
-- bit or just below @maxBound@.
genWordKey :: Gen Word
genWordKey = frequency [(3, choose (0, 9)), (1, genLargeIndex)]
