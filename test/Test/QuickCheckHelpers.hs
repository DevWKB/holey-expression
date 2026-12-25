{- |
Module      : QuickCheckHelpers
Description : General QuickCheck helpers for the specs
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

QuickCheck code that is not about holey expressions: coverage checks,
general generators and random functions.
-}
module Test.QuickCheckHelpers (
    -- * Coverage
    Check,
    atLeast,
    covering,
    nonTrivial,

    -- * Texts
    genSplits,
    genNonEmptySplits,
    unequalPieces,
    allNonEmptySplits,
    forSplitsToCheck,
    everySplitChecked,
    inThreeOrMorePieces,
    inUnequalPieces,
    genTextOver,
    genAlphabetOrAnyText,
    genBiasedText,
    genTextCharacter,
    isSurrogate,
    genAnyText,
    genBiasedTo,

    -- * Numbers
    genFiniteFloat,

    -- * Random functions
    RandomFunction,
    applyRandom,
    randomTableOn,
    labelTables,
    showWithTables,
) where

{- FOURMOLU_DISABLE -}
import Data.List       (intercalate,
                        nub,
                        sort)
import Data.Text       (Text)
import Data.Text       qualified as DT
import Test.QuickCheck (Arbitrary (arbitrary),
                        CoArbitrary,
                        Gen,
                        Property,
                        Testable (property),
                        checkCoverage,
                        choose,
                        conjoin,
                        counterexample,
                        cover,
                        elements,
                        forAll,
                        forAllBlind,
                        frequency,
                        listOf,
                        oneof,
                        suchThat)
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

-- | Whether a piece before the last differs in length from the first: a
-- split that equal pieces never make.
unequalPieces :: [Text] -> Bool
unequalPieces (firstPiece : laterPieces) =
    any
        ((/= DT.length firstPiece) . DT.length)
        (take (length laterPieces - 1) laterPieces)
unequalPieces [] = False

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

-- | A claim about reading a text in pieces, checked on the splits of the
-- text: every split into non-empty pieces when the text has at most the
-- given number of characters ('allNonEmptySplits'), one random split
-- ('genNonEmptySplits') when it is longer. Each check over the splits
-- must reach its minimum ('covering'). The splits are drawn blind, and a
-- failure shows only the split it fails on: a text of 18 characters has
-- 131,072 splits. Checking stops at the first split that fails. A
-- non-empty text no longer than the bound costs one check for each of its
-- splits, 2 to the power of its length less one.
forSplitsToCheck
    :: (Testable claim)
    => Int
    -> Text
    -> [Check [[Text]]]
    -> ([Text] -> claim)
    -> Property
forSplitsToCheck longestChecked text splitChecks claimOnSplit =
    forAllBlind genSplitsToCheck $ \splitsToCheck ->
        covering splitChecks splitsToCheck $
            conjoin
                [ counterexample
                    ("pieces: " <> show pieces)
                    (claimOnSplit pieces)
                | pieces <- splitsToCheck
                ]
  where
    -- Every split of a text no longer than the bound, or one random split
    -- of a longer one.
    genSplitsToCheck :: Gen [[Text]]
    genSplitsToCheck
        | DT.length text <= longestChecked = pure (allNonEmptySplits text)
        | otherwise = (: []) <$> genNonEmptySplits text

-- | A check that every split of a text of 3 or more characters was
-- checked ('forSplitsToCheck'): only such a text gives 4 or more splits,
-- and a random split is one.
everySplitChecked :: Double -> Check [[Text]]
everySplitChecked minimumPercent =
    atLeast minimumPercent "every split checked" ((>= 4) . length)

-- | A check that some split checked has 3 or more pieces.
inThreeOrMorePieces :: Double -> Check [[Text]]
inThreeOrMorePieces minimumPercent =
    atLeast minimumPercent "3+ pieces" (any ((>= 3) . length))

-- | A check that some split checked has unequal pieces ('unequalPieces').
inUnequalPieces :: Double -> Check [[Text]]
inUnequalPieces minimumPercent =
    atLeast minimumPercent "unequal pieces" (any unequalPieces)

-- | A text of the alphabet's characters, as long as the size allows. With
-- an empty alphabet only the empty text can be drawn, since 'elements'
-- needs a non-empty list. The alphabet is a 'Text', so it holds no
-- surrogate that 'DT.pack' would turn into U+FFFD.
genTextOver :: Text -> Gen Text
genTextOver alphabet
    | DT.null alphabet = pure ""
    | otherwise = DT.pack <$> listOf (elements (DT.unpack alphabet))

-- | A text over the alphabet ('genTextOver') half the time, so that its
-- characters often meet, and otherwise any text ('genAnyText'). Both
-- grow with the size.
genAlphabetOrAnyText :: Text -> Gen Text
genAlphabetOrAnyText alphabet = oneof [genTextOver alphabet, genAnyText]

-- | A text of any characters, as long as the size allows, each drawn from
-- the pool half the time ('genBiasedTo'), so that the pool's characters
-- often meet.
genBiasedText :: Text -> Gen Text
genBiasedText pool = DT.pack <$> listOf (genBiasedTo (DT.unpack pool))

-- | Any character that 'Text' keeps as it is: a Unicode scalar value. A
-- surrogate code point is left out: 'DT.pack' would replace it with
-- U+FFFD, and so make two distinct characters equal.
genTextCharacter :: Gen Char
genTextCharacter = arbitrary `suchThat` (not . isSurrogate)

-- | Whether a character is a surrogate code point, which is no Unicode
-- scalar value: 'DT.pack' replaces it with U+FFFD.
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

-- | Any finite value of a floating-point type: a mantissa of any value the
-- type's precision holds, and an exponent of any value its range allows,
-- so that every magnitude is reached, subnormal numbers and the largest
-- finite values included, and 'show' prints them with no exponent, a
-- negative one or a positive one. It never gives an infinity or a NaN:
-- the mantissa is below 2^d for d binary digits of precision, and the
-- exponent at most the greatest one less d. @number@ is the floating-point
-- type.
genFiniteFloat :: forall number. (RealFloat number) => Gen number
genFiniteFloat = do
    mantissa <- choose (negate largestMantissa, largestMantissa)
    exponentValue <-
        choose (lowestExponent - digitCount, highestExponent - digitCount)
    pure (encodeFloat mantissa exponentValue)
  where
    -- The number of binary digits of the type's mantissa.
    digitCount :: Int
    digitCount = floatDigits (0 :: number)

    -- The least and the greatest exponent of the type.
    lowestExponent :: Int
    highestExponent :: Int
    (lowestExponent, highestExponent) = floatRange (0 :: number)

    -- The greatest mantissa: one less than 2^d.
    largestMantissa :: Integer
    largestMantissa = 2 ^ digitCount - 1

-- | A random function, drawn as QuickCheck draws the function under a
-- 'Test.QuickCheck.Fun' (each argument moves the generator by
-- 'Test.QuickCheck.coarbitrary', and the result is drawn at the size the
-- function was drawn at), but kept without its table. Applying it costs
-- one pass of 'Test.QuickCheck.coarbitrary' over the argument and one draw
-- of the result, where applying a 'Test.QuickCheck.Fun' rebuilds a path
-- through its table: for a 'String', a scan of up to 256 entries for each
-- byte of each character. It is not shrunk, and shows as
-- @<random function>@.
newtype RandomFunction argument result
    = RandomFunction (argument -> result)

-- | A map over the function's results.
instance Functor (RandomFunction argument) where
    fmap
        :: (result -> mappedResult)
        -> RandomFunction argument result
        -> RandomFunction argument mappedResult
    fmap mapping (RandomFunction function) = RandomFunction (mapping . function)

-- | A random function can't be shown whole, so it is only named.
instance Show (RandomFunction argument result) where
    show :: RandomFunction argument result -> String
    show _ = "<random function>"

-- | Drawn by QuickCheck's own instance for functions, from
-- 'Test.QuickCheck.coarbitrary' of the argument and 'arbitrary' of the
-- result.
instance
    (CoArbitrary argument, Arbitrary result)
    => Arbitrary (RandomFunction argument result)
    where
    arbitrary :: Gen (RandomFunction argument result)
    arbitrary = RandomFunction <$> arbitrary

-- | The function's value at an argument.
applyRandom :: RandomFunction argument result -> argument -> result
applyRandom (RandomFunction function) = function

-- | A random function's values at the arguments, each argument once, in
-- the order first given: @{"ab" -> Just "x", "abc" -> Nothing}@. It costs
-- O(k²) for k arguments, to drop the repeats; QuickCheck only evaluates it
-- when it prints a failing case.
randomTableOn
    :: forall argument result
     . (Eq argument, Show argument, Show result)
    => RandomFunction argument result
    -> [argument]
    -> String
randomTableOn randomFunction arguments =
    "{" <> intercalate ", " (map entry (nub arguments)) <> "}"
  where
    -- An argument, and the function's value there.
    entry :: argument -> String
    entry argumentGiven =
        show argumentGiven
            <> " -> "
            <> show (applyRandom randomFunction argumentGiven)

-- | Tables with a label in front of each, saying whose they are.
labelTables :: String -> [String] -> [String]
labelTables label = map ((label <> ": ") <>)

-- | A case as 'show' shows it, followed by one line for each of its
-- tables: what 'Test.QuickCheck.forAllShow' prints of a failing case, with
-- the values of its random functions where the case uses them.
showWithTables
    :: (Show testCase) => (testCase -> [String]) -> testCase -> String
showWithTables tablesOf testCase =
    intercalate "\n" (show testCase : tablesOf testCase)
