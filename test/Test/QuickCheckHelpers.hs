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
    checkOn,
    nonTrivial,

    -- * Texts
    genSplits,
    genNonEmptySplits,
    unequalPieces,
    allNonEmptySplits,
    allNonEmptySplitsCount,
    allSplits,
    allSplitsCount,
    mostSplitsChecked,
    fewerSplitsChecked,
    forSplitsToCheck,
    forDrawnAndListedSplits,
    onSomeSplit,
    everySplitChecked,
    inThreeOrMorePieces,
    inUnequalPieces,
    withAnEmptyPiece,
    genTextOver,
    genAlphabetOrAnyText,
    genBiasedText,
    genTextCharacter,
    isSurrogate,
    genAnyText,
    genBiasedTo,

    -- * Numbers
    genFiniteFloat,

    -- * Searching
    searchedOrDrawn,

    -- * Shrinking
    shrinkingStaysInside,

    -- * Random functions
    RandomFunction,
    genRandomFunction,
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
                        Arbitrary1 (liftArbitrary),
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
                        getSize,
                        listOf,
                        oneof,
                        sized,
                        suchThat,
                        suchThatMaybe)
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

-- | The check, made on a part of a larger case: the same minimum and
-- label, the case holding when its part does.
checkOn :: (whole -> part) -> Check part -> Check whole
checkOn partOf (minimumPercent, label, holdsOnPart) =
    (minimumPercent, label, holdsOnPart . partOf)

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

-- | How many splits 'allNonEmptySplits' lists for a text of the given
-- length: @2^(n-1)@ for @n > 0@ characters, and 1 for the empty text. An
-- 'Integer', so that it can't overflow a 32-bit 'Int'; O(log n)
-- multiplications.
allNonEmptySplitsCount :: Int -> Integer
allNonEmptySplitsCount textLength
    | textLength <= 0 = 1
    | otherwise = 2 ^ (textLength - 1)

-- | Every split of a text with at most one empty piece at each boundary:
-- each split into non-empty pieces ('allNonEmptySplits'), with an empty
-- piece or none before each piece and after the last. @4 * 3^(n-1)@ of
-- them for a text of @n > 0@ characters ('allSplitsCount'), and 2 for the
-- empty text: no pieces, and one empty piece. The pieces of each join
-- back to the text. Runs of two or more empty pieces are left out, so
-- the list is finite; 'forDrawnAndListedSplits' checks a random split
-- beside it, which reaches them.
allSplits :: Text -> [[Text]]
allSplits text = concatMap withEmptyPieces (allNonEmptySplits text)
  where
    -- The split, with an empty piece or none before each piece and after
    -- the last.
    withEmptyPieces :: [Text] -> [[Text]]
    withEmptyPieces pieces = case pieces of
        [] -> [[], [DT.empty]]
        (piece : laterPieces) ->
            [ emptyOrNone <> (piece : laterSplit)
            | emptyOrNone <- [[], [DT.empty]]
            , laterSplit <- withEmptyPieces laterPieces
            ]

-- | How many splits 'allSplits' lists for a text of the given length:
-- @4 * 3^(n-1)@ for @n > 0@ characters, and 2 for the empty text. An
-- 'Integer', so that it can't overflow a 32-bit 'Int'; O(log n)
-- multiplications.
allSplitsCount :: Int -> Integer
allSplitsCount textLength
    | textLength <= 0 = 2
    | otherwise = 4 * 3 ^ (textLength - 1)

-- | The most splits of one input a property checks one by one
-- ('forSplitsToCheck', 'forDrawnAndListedSplits'): 131,072, every split
-- of 18 characters into non-empty pieces, or of 10 characters with empty
-- pieces (78,732). The number of splits grows exponentially with the
-- length, so past some length no run could check them all. A longer input
-- is still drawn, and checked in a random split, so the bound leaves no
-- input out. It counts splits, not characters, because one length gives
-- very different counts: 18 characters with empty pieces have about 516
-- million splits. 'prop_rejectsOnItsStep' measured natively: 0.17 s at
-- 2,048 splits (12 characters into non-empty pieces), about 0.5 s at 8,192
-- and 32,768, and 1.6 to 4.5 s at 131,072. At 131,072, each property alone,
-- natively: 'prop_literalInPieces' about 20 s (30% of its inputs are short
-- enough), the others 2 to 9 s.
mostSplitsChecked :: Int
mostSplitsChecked = 131072

-- | The most splits of one input checked one by one by the properties
-- whose splits cost too much for 'mostSplitsChecked': 8,192, every split
-- of 14 characters into non-empty pieces, or of 7 characters with empty
-- pieces (2,916). A property uses it when its time alone, natively, grows
-- by more than 30 s over its time before it checked every split. Longer
-- inputs are still drawn and checked on a random split. Measured
-- natively: 'prop_holeInPieces' (every result compared, views included,
-- with the joined one), 200 tests, about 40 s at 131,072 splits and 6 to
-- 10 s at 8,192; at 131,072, 'prop_matchKindsDisjoint' grew from 0.4 s to
-- 36.3 s, 'prop_schemaViewShape' from 1.1 s to 49.9 s, and
-- 'prop_matchRenamed' from 11.0 s to 180.1 s. The fold properties at
-- 131,072, against their times with one split: a random lawful fold 0.4 s
-- to 998 s, 'orFold' and 'eitherFold' 1.6 s to 431 s, 'foldFilling'
-- reading only the states it visits 1.3 s to 681 s, and the
-- commutation of 'fmap' with 'orFold' 0.8 s to 415 s; at 8,192, none
-- grew by more than 23 s.
fewerSplitsChecked :: Int
fewerSplitsChecked = 8192

-- | A claim about reading a text in non-empty pieces, checked on the splits
-- of the text: every split into non-empty pieces ('allNonEmptySplits')
-- when there are at most the given number of them
-- ('allNonEmptySplitsCount'), and one random split ('genNonEmptySplits')
-- when there are more. Each check over the splits must reach its minimum
-- ('covering'). The splits are drawn blind, and a failure shows only the
-- split it fails on: a text of 18 characters has 131,072 splits. Checking
-- stops at the first split that fails. A text costs one check for each
-- split listed.
forSplitsToCheck
    :: (Testable claim)
    => Int
    -> Text
    -> [Check [[Text]]]
    -> ([Text] -> claim)
    -> Property
forSplitsToCheck mostSplits text splitChecks claimOnSplit =
    forAllBlind genSplitsToCheck (checkEachSplit splitChecks claimOnSplit)
  where
    -- Every split of the text, when there are at most the bound, or one
    -- random split.
    genSplitsToCheck :: Gen [[Text]]
    genSplitsToCheck
        | allNonEmptySplitsCount (DT.length text) <= toInteger mostSplits =
            pure (allNonEmptySplits text)
        | otherwise = (: []) <$> genNonEmptySplits text

-- | A claim about reading a text in pieces that may be empty, checked on a
-- split drawn of it, and beside it on every split 'allSplits' lists of the
-- text, when there are at most the given number of them
-- ('allSplitsCount'). The drawn split keeps the whole domain reachable,
-- runs of empty pieces included, which the listed splits leave out. Each
-- check over the splits must reach its minimum ('covering'). A failure
-- shows only the split it fails on, and checking stops there. A text costs
-- one check for each split listed, and one for the drawn split.
forDrawnAndListedSplits
    :: (Testable claim)
    => Int
    -> [Text]
    -> [Check [[Text]]]
    -> ([Text] -> claim)
    -> Property
forDrawnAndListedSplits mostSplits drawnPieces splitChecks claimOnSplit =
    checkEachSplit splitChecks claimOnSplit (drawnPieces : listedSplits)
  where
    -- The text the drawn split cuts.
    text :: Text
    text = DT.concat drawnPieces

    -- Every split of the text, when there are at most the bound; none
    -- otherwise.
    listedSplits :: [[Text]]
    listedSplits
        | allSplitsCount (DT.length text) <= toInteger mostSplits =
            allSplits text
        | otherwise = []

-- | The claim on each split given, each failure shown with its split, and
-- each check over the splits required to reach its minimum ('covering').
checkEachSplit
    :: (Testable claim)
    => [Check [[Text]]]
    -> ([Text] -> claim)
    -> [[Text]]
    -> Property
checkEachSplit splitChecks claimOnSplit splitsToCheck =
    covering splitChecks splitsToCheck $
        conjoin
            [ counterexample ("pieces: " <> show pieces) (claimOnSplit pieces)
            | pieces <- splitsToCheck
            ]

-- | A check that some split checked has the property.
onSomeSplit :: Double -> String -> ([Text] -> Bool) -> Check [[Text]]
onSomeSplit minimumPercent label holdsOnSplit =
    atLeast minimumPercent label (any holdsOnSplit)

-- | A check that every split of a text was checked: 4 or more splits.
-- 'forSplitsToCheck' gives that many only for a text of 3 or more
-- characters, and checks one when it draws a random split.
-- 'forDrawnAndListedSplits' gives at least 5 when it lists the splits of a
-- non-empty text, and the drawn split alone, or 3 for the empty text,
-- otherwise.
everySplitChecked :: Double -> Check [[Text]]
everySplitChecked minimumPercent =
    atLeast minimumPercent "every split checked" ((>= 4) . length)

-- | A check that some split checked has 3 or more pieces.
inThreeOrMorePieces :: Double -> Check [[Text]]
inThreeOrMorePieces minimumPercent =
    onSomeSplit minimumPercent "3+ pieces" ((>= 3) . length)

-- | A check that some split checked has unequal pieces ('unequalPieces').
inUnequalPieces :: Double -> Check [[Text]]
inUnequalPieces minimumPercent =
    onSomeSplit minimumPercent "unequal pieces" unequalPieces

-- | A check that some split checked has an empty piece.
withAnEmptyPiece :: Double -> Check [[Text]]
withAnEmptyPiece minimumPercent =
    onSomeSplit minimumPercent "an empty piece" (any DT.null)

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

-- | A candidate of the generator's that passes the test, or else, when
-- none is found, one drawn from it. The search is QuickCheck's
-- 'suchThatMaybe': up to n + 1 candidates, at sizes n to 2n for the size
-- n, so it costs at most n + 1 draws and tests, and one more draw when
-- none passes.
searchedOrDrawn :: Gen candidate -> (candidate -> Bool) -> Gen candidate
searchedOrDrawn genCandidate passes =
    genCandidate `suchThatMaybe` passes >>= maybe genCandidate pure

-- | A shrinker stays inside a property's domain: the claim, true of every
-- case the generator draws, holds for each case on a random walk of
-- shrinking steps from a drawn one. A walk takes up to as many steps as the
-- size, each to a random one of the shrinker's first candidates, as many as
-- the size plus one, and stops early at a case with no candidate. A
-- candidate further on is reached once smaller cases have fewer: a text has
-- several candidates for each character, so listing them all at each step
-- would take minutes. Each check must hold for some case reached by a step.
-- A failure shows the first case that breaks the claim. Costs at most
-- size + 1 candidates and one check of the claim a step.
shrinkingStaysInside
    :: forall testCase
     . Gen testCase
    -> (testCase -> [testCase])
    -> (testCase -> String)
    -> [Check testCase]
    -> (testCase -> Property)
    -> Property
shrinkingStaysInside genCase shrinkCase showCase checks claim =
    forAllBlind genWalk $ \casesOnWalk ->
        covering (map onSomeStep checks) casesOnWalk $
            conjoin
                [ counterexample (showCase testCase) (claim testCase)
                | testCase <- casesOnWalk
                ]
  where
    -- A drawn case, then the case after each step from it.
    genWalk :: Gen [testCase]
    genWalk = do
        drawnCase <- genCase
        stepCount <- sized (\size -> choose (0, size))
        (drawnCase :) <$> walkFrom stepCount drawnCase

    -- The cases after at most the given number of steps.
    walkFrom :: Int -> testCase -> Gen [testCase]
    walkFrom stepsLeft caseSoFar = do
        size <- getSize
        case take (size + 1) (shrinkCase caseSoFar) of
            candidates@(_ : _) | stepsLeft > 0 -> do
                nextCase <- elements candidates
                (nextCase :) <$> walkFrom (stepsLeft - 1) nextCase
            _ -> pure []

    -- The check, made on the cases after a step.
    onSomeStep :: Check testCase -> Check [testCase]
    onSomeStep (minimumPercent, label, holdsOnCase) =
        (minimumPercent, label, any holdsOnCase . drop 1)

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

-- | Drawn as QuickCheck's own instance for functions draws them, from
-- 'Test.QuickCheck.coarbitrary' of the argument and 'arbitrary' of the
-- result.
instance
    (CoArbitrary argument, Arbitrary result)
    => Arbitrary (RandomFunction argument result)
    where
    arbitrary :: Gen (RandomFunction argument result)
    arbitrary = genRandomFunction arbitrary

-- | A random function whose result at each argument is drawn by the given
-- generator, from 'Test.QuickCheck.coarbitrary' of the argument:
-- QuickCheck's 'liftArbitrary' for functions. @argument@ and @result@ are
-- the function's argument and result types.
genRandomFunction
    :: (CoArbitrary argument)
    => Gen result
    -> Gen (RandomFunction argument result)
genRandomFunction genResult = RandomFunction <$> liftArbitrary genResult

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
