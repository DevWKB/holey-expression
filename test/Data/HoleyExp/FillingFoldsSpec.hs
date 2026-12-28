{-# LANGUAGE TypeApplications #-}

{- |
Module      : FillingFoldsSpec
Description : Testing spec for the ready-made filling folds
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

Every fold obeys the fold laws, agrees with an oracle, and stops as soon
as no text can complete its filling: it ends at the longest text read
that makes a filling, or rejects when none does. Every instance reads back
what it prints.
-}
module Data.HoleyExp.FillingFoldsSpec (spec) where

{- FOURMOLU_DISABLE -}
import Control.Applicative    ((<|>))
import Control.Monad          (guard)
import Data.Bifunctor         (bimap,
                               first)
import Data.Char              (isAlpha,
                               isDigit,
                               isSpace)
import Data.Either            (isLeft,
                               isRight)
import Data.Either.Extra      (eitherToMaybe)
import Data.Foldable          (toList)
import Data.HoleyExp.Text
import Data.Int               (Int8)
import Data.List              (find,
                               nub)
import Data.List.NonEmpty     qualified as NE
import Data.Map.Strict        (Map)
import Data.Map.Strict        qualified as Map
import Data.Set               (Set)
import Data.Set               qualified as Set
import Data.Maybe             (fromMaybe,
                               isJust,
                               isNothing,
                               listToMaybe)
import Data.Text              qualified as DT
import Data.Word              (Word8)
import Numeric.Natural        (Natural)
import Test.Helpers           (ForbiddenCharacters (..),
                               LawfulStop (..),
                               PrefixEnd,
                               RandomChunksFold,
                               RandomFold,
                               RandomLawfulFold,
                               ChunkMachineState,
                               RandomMachine (..),
                               TextReadFamily (..),
                               UnitTest (..),
                               allPrefixes,
                               chunkMachineFoldOf,
                               chunkMachinePrefixStates,
                               chunkMachineRejection,
                               chunkMachineResult,
                               chunksMayRead,
                               delimitedFold,
                               endsBeforeNonDigits,
                               growingReasons,
                               heldFoldOf,
                               holdingRandomFoldOf,
                               keepingFoldOf,
                               keepingRandomFoldOf,
                               lawfulFoldOf,
                               lawfulFoldTables,
                               machineFold,
                               machineFoldWith,
                               machinePrefixStates,
                               machineRejection,
                               machineResult,
                               machineStateRecurs,
                               machineStepOn,
                               machineTables,
                               observeFold,
                               observePieces,
                               prefixFoldOf,
                               prefixTestTables,
                               randomChunksFoldOf,
                               randomChunksFoldTables,
                               randomFoldOf,
                               randomFoldTables,
                               rejectZFold,
                               test_case,
                               textReadOutputs,
                               textsMayRead)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Arbitrary (arbitrary, shrink),
                               Gen,
                               Property,
                               Testable (property),
                               arbitraryBoundedIntegral,
                               arbitrarySizedNatural,
                               checkCoverage,
                               choose,
                               chooseInteger,
                               counterexample,
                               cover,
                               elements,
                               forAll,
                               forAllShrinkShow,
                               frequency,
                               listOf,
                               listOf1,
                               oneof,
                               resize,
                               scale,
                               shrinkList,
                               shrinkNothing,
                               shuffle,
                               sized,
                               sublistOf,
                               suchThat,
                               suchThatMaybe,
                               vectorOf,
                               (.&&.),
                               (===))
import Test.QuickCheck.HExp   (atRandomSize)
import Test.QuickCheckHelpers (Check,
                               RandomFunction,
                               applyRandom,
                               atLeast,
                               covering,
                               everySplitChecked,
                               fewerSplitsChecked,
                               forDrawnAndListedSplits,
                               genAlphabetOrAnyText,
                               genAnyText,
                               genBiasedText,
                               genBiasedTo,
                               genFiniteFloat,
                               genSplits,
                               genTextCharacter,
                               genTextOver,
                               inThreeOrMorePieces,
                               labelTables,
                               mostSplitsChecked,
                               randomTableOn,
                               searchedOrDrawn,
                               showWithTables,
                               withAnEmptyPiece)
import Text.Read              (readMaybe)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        describe "the fold laws" $ do
            prop "Text" $
                forAll
                    (genFoldInput genNumberText)
                    (prop_foldLaws mostSplitsChecked (const []) textFold)
            prop "a fold that rejects early" $
                forAll
                    (genFoldInput genNumberText)
                    (prop_foldLaws mostSplitsChecked (const []) rejectZFold)
            prop "the tests' delimited fold" $
                forAll genDelimitedFoldCase prop_delimitedFoldLaws
            prop "the tests' prefix fold" $
                forAllShrinkShow
                    genPrefixFoldCase
                    (traverse shrink)
                    (showWithTables prefixCaseTables)
                    prop_prefixFoldLaws
            prop "validateFold over any lawful fold" $
                forAllShrinkShow
                    genValidateCase
                    shrinkValidateCase
                    (showWithTables validateCaseTables)
                    prop_validateFoldLaws
            prop "pairFold over any lawful folds" $
                forAllShrinkShow
                    genPairCase
                    (traverse shrink)
                    (showWithTables pairCaseTables)
                    prop_pairFoldLaws
            prop "listFold over any lawful fold" $
                forAllShrinkShow
                    genListCase
                    (traverse shrink)
                    (showWithTables listCaseTables)
                    prop_listFoldLaws
            prop "orFold and eitherFold over any lawful folds" $
                forAllShrinkShow
                    genOrCase
                    (traverse shrink)
                    (showWithTables orCaseTables)
                    prop_orFoldLaws
            prop "foldFilling over any machine" $
                forAllShrinkShow
                    genMachineCase
                    (traverse shrink)
                    (showWithTables machineCaseTables)
                    prop_machineFoldLaws
            prop "foldChunks over any machine that reads in turn" $
                forAllShrinkShow
                    genLawfulFoldCase
                    (traverse shrink)
                    (showWithTables lawfulFoldCaseTables)
                    prop_chunkMachineFoldLaws
            prop "a random lawful fold" $
                forAllShrinkShow
                    genLawfulFoldCase
                    (traverse shrink)
                    (showWithTables lawfulFoldCaseTables)
                    prop_lawfulFoldLaws
        prop "a lawful fold shows what the fold read off it shows" $
            forAllShrinkShow
                (genSourceCase genLawfulSource)
                (traverse shrink)
                (showWithTables lawfulSourceCaseTables)
                prop_lawfulFoldReadOff
        prop "a fold that keeps its fillings keeps them, and is lawful" $
            forAllShrinkShow
                (genSourceCase genKeepingSource)
                (traverse shrink)
                (showWithTables keepingSourceCaseTables)
                prop_keepingFoldLaws
        prop
            "a fold that keeps its fillings shows what the fold read off \
            \it shows"
            $ forAllShrinkShow
                (genSourceCase genKeepingSource)
                (traverse shrink)
                (showWithTables keepingSourceCaseTables)
                prop_keepingFoldReadOff
        prop "a fold that holds its fillings holds them, and is lawful" $
            forAllShrinkShow
                (genSourceCase genHoldingSource)
                (traverse shrink)
                (showWithTables holdingSourceCaseTables)
                prop_holdingFoldLaws
        prop
            "a fold that holds its fillings shows what the fold read off \
            \it shows"
            $ forAllShrinkShow
                (genSourceCase genHoldingSource)
                (traverse shrink)
                (showWithTables holdingSourceCaseTables)
                prop_holdingFoldReadOff
        prop "pairFold keeps its fillings when its second fold does" $
            forAllShrinkShow
                genKeepingPairCase
                (traverse shrink)
                (showWithTables keepingPairCaseTables)
                prop_pairKeepsFillings
        prop "pairFold holds its fillings when its second fold does" $
            forAllShrinkShow
                genHoldingPairCase
                (traverse shrink)
                (showWithTables holdingPairCaseTables)
                prop_pairHoldsFillings
        prop "listFold keeps its fillings when its item fold holds them" $
            forAllShrinkShow
                genKeepingListCase
                (traverse shrink)
                (showWithTables keepingListCaseTables)
                prop_listKeepsFillings
        prop
            "listFold drops a filling when its item fold drops one before a \
            \separator"
            $ forAllShrinkShow
                genDroppingListCase
                (traverse shrink)
                (showWithTables droppingListCaseTables)
                prop_listNeedsHolding
        describe "wholeFold" $ do
            prop "keeps its fillings, for any parser" $
                forAllShrinkShow
                    genWholeFoldCase
                    (traverse shrink)
                    (showWithTables wholeFoldCaseTables)
                    prop_wholeFoldKeepsFillings
            prop
                "holds its fillings when its parser accepts every longer \
                \text"
                $ forAllShrinkShow
                    genWholeFoldCase
                    (traverse shrink)
                    (showWithTables wholeFoldCaseTables)
                    prop_wholeFoldHoldsFillings
            prop "the fold laws, for any parser" $
                forAllShrinkShow
                    genWholeFoldCase
                    (traverse shrink)
                    (showWithTables wholeFoldCaseTables)
                    prop_wholeFoldLaws
            prop
                "shows its parser's reading of the text read so far, for \
                \any parser"
                $ forAllShrinkShow
                    genWholeFoldCase
                    (traverse shrink)
                    (showWithTables wholeFoldCaseTables)
                    prop_wholeFoldShowsParser
        describe "rejectedFold"
            $ prop "shows only its reason, before and after any text"
            $ forAll genRejectedFoldCase prop_rejectedFoldShowsOnlyReason
        describe "fillingStopped"
            $ prop
                "holds exactly when a fold has rejected or ended, for any \
                \fold"
            $ forAllShrinkShow
                (genSourceCase genAnyFoldSource)
                (traverse shrink)
                (showWithTables anyCaseTables)
                prop_fillingStoppedWhenRejectedOrEnded
        prop "foldFilling reads only the states it visits" $
            forAllShrinkShow
                genNumberedCopyCase
                shrinkNumberedCopyCase
                (showWithTables numberedCopyCaseTables)
                prop_numberedCopyFoldsAlike
        describe "fmap over a fold's fillings" $ do
            prop "shows the fold's outputs, mapped" $
                forAllShrinkShow
                    (genMappedCase genAnyFoldSource)
                    (traverse shrink)
                    (showWithTables mappedAnyCaseTables)
                    prop_fmapShowsMapped
            prop "keeps a lawful fold lawful, for any function" $
                forAllShrinkShow
                    (genMappedCase genLawfulSource)
                    (traverse shrink)
                    (showWithTables mappedLawfulCaseTables)
                    prop_fmapKeepsLaws
            prop "keeps a fold that keeps its fillings keeping them" $
                forAllShrinkShow
                    (genMappedCase (genLawfulOrRandom genKeepingSource))
                    (traverse shrink)
                    (showWithTables mappedKeepingCaseTables)
                    prop_fmapKeepsKeeping
            prop "keeps a fold that holds its fillings holding them" $
                forAllShrinkShow
                    (genMappedCase (genLawfulOrRandom genHoldingSource))
                    (traverse shrink)
                    (showWithTables mappedHoldingCaseTables)
                    prop_fmapKeepsHolding
            prop "commutes with orFold" $
                forAllShrinkShow
                    genTwoMappedCase
                    (traverse shrink)
                    (showWithTables orMappedCaseTables)
                    prop_orFoldCommutes
            prop "commutes with eitherFold" $
                forAllShrinkShow
                    genTwoMappedCase
                    (traverse shrink)
                    (showWithTables eitherMappedCaseTables)
                    prop_eitherFoldCommutes
            prop "commutes with pairFold" $
                forAllShrinkShow
                    genPairMappedCase
                    (traverse shrink)
                    (showWithTables pairMappedCaseTables)
                    prop_pairFoldCommutes
            prop "commutes with listFold" $
                forAllShrinkShow
                    genListMappedCase
                    (traverse shrink)
                    (showWithTables listMappedCaseTables)
                    prop_listFoldCommutes
            prop "commutes with validateFold: a check after the map" $
                forAllShrinkShow
                    genMappedCheckCase
                    (traverse shrink)
                    (showWithTables checkAfterMapCaseTables)
                    prop_validateCheckAfterMap
            prop "commutes with validateFold: a map after the check" $
                forAllShrinkShow
                    genMappedCheckCase
                    (traverse shrink)
                    (showWithTables mapAfterCheckCaseTables)
                    prop_validateMapAfterCheck
        numberChecks "naturalFold" PromisesHolding naturalFold $
            expectedIntegral False (>= 0)
        numberChecks "integerFold" PromisesHolding integerFold $
            expectedIntegral True (const True)
        numberChecks
            "boundedFold @Int"
            PromisesHolding
            (boundedFold @Int)
            expectedBounded
        numberChecks
            "boundedFold @Int8"
            PromisesHolding
            (boundedFold @Int8)
            expectedBounded
        numberChecks
            "boundedFold @Word8"
            PromisesHolding
            (boundedFold @Word8)
            expectedBounded
        numberChecks
            "boundedFold @Word"
            PromisesHolding
            (boundedFold @Word)
            expectedBounded
        numberChecks
            "realFloatFold @Double"
            PromisesKeeping
            (realFloatFold @Double)
            expectedFloat
        numberChecks
            "realFloatFold @Float"
            PromisesKeeping
            (realFloatFold @Float)
            expectedFloat
        foldChecks
            "decimalFold"
            PromisesKeeping
            (frequency [(2, genNumberText), (1, genDecimalText)])
            decimalFold
            expectedDecimal
            (completesWithZero expectedDecimal)
        foldChecks
            "clockFold"
            PromisesKeeping
            genClockText
            clockFold
            expectedClock
            clockCanComplete
        describe "keywordFold" $ do
            prop "the fold laws" $
                forAll genKeywordInput $
                    \(keywords, input@(DT.concat -> text, _)) ->
                        covering keywordChecks (keywords, text) $
                            prop_foldLaws
                                mostSplitsChecked
                                (const [])
                                (keywordFold keywords)
                                input
            prop "keeps its fillings" $
                forAll genKeywordInput $
                    \(keywords, input@(DT.concat -> text, _)) ->
                        let wordsFold :: FillingFold Int
                            wordsFold = keywordFold keywords
                         in covering keywordChecks (keywords, text)
                                . stoppedAfterFillingCover 13 wordsFold input
                                $ prop_keepsFillingsCovered 17 wordsFold input
            prop
                "holds its fillings when every text between two words is a \
                \word"
                $ forAll genKeywordInput
                $ \(drawnKeywords, input@(DT.concat -> text, _)) ->
                    let
                        -- The drawn words, with every text between two of
                        -- them added.
                        keywords :: [(Text, Int)]
                        keywords = withWordsBetween drawnKeywords

                        -- The fold of those words.
                        wordsFold :: FillingFold Int
                        wordsFold = keywordFold keywords
                     in
                        covering keywordChecks (keywords, text)
                            . cover
                                39
                                (length keywords > length drawnKeywords)
                                "words added between two words"
                            . readsOnAfterFillingCover 7 wordsFold input
                            $ prop_holdsFillingsCovered 25 wordsFold input
            prop "agrees with lookup" $
                forAll genKeywordInput $ \(keywords, (DT.concat -> text, _)) ->
                    covering keywordChecks (keywords, text)
                        . cover 15 (repeatsAWord keywords) "a repeated word"
                        $ prop_oracle
                            (keywordFold keywords)
                            (`lookup` keywords)
                            text
            prop "stops as soon as no word can follow" $
                forAll genKeywordInput $ \(keywords, (DT.concat -> text, _)) ->
                    covering keywordChecks (keywords, text) $
                        prop_promptStop
                            (keywordFold keywords)
                            ( longestStop
                                (`lookup` keywords)
                                (startsAKeyword (map fst keywords))
                            )
                            text
        foldChecks
            "enumFold @Ordering"
            PromisesHolding
            (genKeywordText "LTEQG" (map fst orderings))
            (enumFold @Ordering)
            (`lookup` orderings)
            (startsAKeyword (map fst orderings))
        foldFamilyChecks
            "charFold"
            PromisesHolding
            (pure ())
            (const genCharFoldText)
            noTables
            (const charFold)
            (const expectedChar)
            (const (longestStop expectedChar ((<= 1) . DT.length)))
            [ atLeast
                19
                "a text of more than 3 characters"
                ((> 3) . DT.length . snd)
            , atLeast
                22
                "a character other than a and b"
                (DT.any (`notElem` ("ab" :: String)) . snd)
            ]
        foldFamilyChecks
            "spanFold"
            PromisesHolding
            genSpanCase
            genSpanText
            spanTables
            spanFoldOf
            (expectedSpan . spanAccepts)
            ( \spanCase ->
                longestStop
                    (expectedSpan (spanAccepts spanCase))
                    (DT.all (spanAccepts spanCase))
            )
            [ atLeast
                4.9
                "accepted with more than 3 characters"
                ( \(spanCase, text) ->
                    DT.length text > 3
                        && isJust (expectedSpan (spanAccepts spanCase) text)
                )
            , atLeast
                47
                "a character other than a, b and x"
                (DT.any (`notElem` ("abx" :: String)) . snd)
            , atLeast
                43
                "the test rejects a or b, or accepts x"
                ( \(spanCase, _) ->
                    not (spanAccepts spanCase 'a')
                        || not (spanAccepts spanCase 'b')
                        || spanAccepts spanCase 'x'
                )
            ]
        foldChecks
            "orFold"
            PromisesKeeping
            genPartText
            (orFold naturalFold (keywordFold numberWords))
            (\text -> expectedNatural text <|> lookup text numberWords)
            (\text -> completesNatural text || startsAWordOf numberWords text)
        foldChecks
            "eitherFold"
            PromisesKeeping
            genPartText
            (eitherFold naturalFold (keywordFold units))
            expectedNumberOrUnit
            (\text -> completesNatural text || startsAWordOf units text)
        foldChecksStopping
            "validateFold"
            PromisesNothing
            genPartText
            (validateFold atMost100 naturalFold)
            (\text -> expectedNatural text >>= eitherToMaybe . atMost100)
            validatedStop
        foldFamilyChecks
            "pairFold"
            PromisesKeeping
            genPartSeparator
            genPairText
            noTables
            (\separator -> pairFold separator naturalFold (keywordFold units))
            expectedPair
            ( \separator ->
                longestStop (expectedPair separator) $
                    pairCanComplete separator
            )
            separatorChecks
        foldFamilyChecks
            "listFold"
            PromisesKeeping
            genPartSeparator
            genListText
            noTables
            (`listFold` naturalFold)
            expectedList
            ( \separator ->
                longestStop (expectedList separator) $
                    listCanComplete separator
            )
            (separatorChecks <> [manyItemsCheck])
        describe "nonEmptyFold" $ do
            prop "the fold laws" $
                forAll (genFoldInput (genAlphabetOrAnyText "ab")) $
                    \input@(DT.concat -> text, _) ->
                        covering nonEmptyChecks text $
                            prop_foldLaws
                                mostSplitsChecked
                                (const [])
                                nonEmptyFold
                                input
            prop "keeps its fillings" $
                forAll (genFoldInput (genAlphabetOrAnyText "ab")) $
                    \input@(DT.concat -> text, _) ->
                        covering nonEmptyChecks text $
                            prop_keepsFillingsCovered 42 nonEmptyFold input
            prop "holds its fillings" $
                forAll (genFoldInput (genAlphabetOrAnyText "ab")) $
                    \input@(DT.concat -> text, _) ->
                        covering nonEmptyChecks text $
                            prop_holdsFillingsCovered 42 nonEmptyFold input
            prop "agrees with its oracle" $
                forAll genMaybeEmpty $ \text ->
                    covering nonEmptyChecks text $
                        prop_oracle nonEmptyFold expectedNonEmpty text
            prop "never rejects or ends" $
                forAll genMaybeEmpty $ \text ->
                    let afterText :: FillingFold Text
                        afterText = foldMore nonEmptyFold text
                     in not (fillingStopped afterText)
        describe "an instance reads back what it prints" $ do
            prop "Int" $
                forAll arbitraryBoundedIntegral (prop_instanceRoundTrip @Int)
            prop "Word" $
                forAll arbitraryBoundedIntegral (prop_instanceRoundTrip @Word)
            prop "Natural" $
                forAll genWideInteger $ \integer ->
                    coversLongNumbers integer $
                        prop_instanceRoundTrip @Natural (naturalOf integer)
            prop "Integer" $
                forAll genWideInteger $ \integer ->
                    coversLongNumbers integer (prop_instanceRoundTrip integer)
            prop "Double" $
                forAll genAnyFloat (prop_instanceRoundTrip @Double)
            prop "Float" $ forAll genAnyFloat (prop_instanceRoundTrip @Float)
            prop "Bool" $
                forAll (arbitrary :: Gen Bool) (prop_instanceRoundTrip @Bool)
    describe "Unit Tests:" $ do
        describe "Messages:" $ do
            test_case "Int" test_intMessages
            test_case "Double" test_doubleMessages
            test_case "Natural" test_naturalMessages
            test_case "Int8" test_int8Messages
            test_case "Word8" test_word8Messages
            test_case "keywordFold" test_keywordMessages
            test_case "Bool" test_boolMessages
            test_case "charFold" test_charMessages
            test_case "spanFold" test_spanMessages
        describe "Keywords:" $ do
            test_case "the first of two equal words counts" test_firstWins
            test_case "no words rejects at once" test_noKeywords
        describe "Stopping:" $ do
            test_case "a stopped fold no longer steps" test_stoppedSkipsStep
        describe "Decimals and clocks:" $ do
            test_case "decimalFold" test_decimalMessages
            test_case "clockFold" test_clockMessages
        describe "Combinators:" $ do
            test_case "orFold: the left filling counts" test_leftCounts
            test_case
                "orFold: the left filling counts at the right fold's end"
                test_validatedLeftCounts
            test_case "orFold: both reasons" test_bothReasons
            test_case "pairFold" test_pairMessages
            test_case "listFold" test_listMessages
            test_case
                "validateFold: a filling, then a rejection"
                test_validateDropsFilling
            test_case
                "pairFold: a second fold that drops a filling"
                test_pairDropsFilling
            test_case
                "listFold: an item that is no filling at a separator"
                test_listDropsFilling
            test_case
                "listFold: an item fold that drops a filling only at the \
                \separator"
                test_listKeepsDecimals
            test_case
                "listFold: an unlawful item fold that rejects after its end"
                test_listNeedsLawfulItems
        describe "Folds that need not hold their fillings:" $ do
            test_case "decimalFold: 5, then 5." test_decimalNeedNotHold
            test_case "realFloatFold: 5, then 5." test_realFloatNeedNotHold
            test_case "clockFold: 5, then 5:" test_clockNeedNotHold
            test_case
                "keywordFold: a text between two words that is no word"
                test_keywordNeedNotHold
            test_case
                "wholeFold: a parser that rejects a longer text"
                test_wholeNeedNotHold
            test_case "pairFold: 1;5, then 1;5." test_pairNeedNotHold
            test_case "listFold: 1, then 1," test_listNeedNotHold
        describe "Long numbers:" $ do
            test_case "Integer, across blocks" test_integerBlocks
            test_case "Word8, after leading zeros" test_leadingZeros

-- | The properties of a fold over the generator's texts: the fold laws,
-- what it promises about its fillings, its oracle, and that it stops as
-- soon as the last argument says no text can complete it, at the longest
-- text the oracle reads ('longestStop').
foldChecks
    :: (Eq filling, Show filling)
    => String
    -> FillingPromise
    -> Gen Text
    -> FillingFold filling
    -> (Text -> Maybe filling)
    -> (Text -> Bool)
    -> Spec
foldChecks name promise genText holeFold expected isViable =
    foldChecksStopping
        name
        promise
        genText
        holeFold
        expected
        (longestStop expected isViable)

-- | 'foldChecks', with where the fold stops given.
foldChecksStopping
    :: (Eq filling, Show filling)
    => String
    -> FillingPromise
    -> Gen Text
    -> FillingFold filling
    -> (Text -> Maybe filling)
    -> (Text -> Stop filling)
    -> Spec
foldChecksStopping name promise genText holeFold expected expectedStop =
    foldFamilyChecks
        name
        promise
        (pure ())
        (const genText)
        noTables
        (const holeFold)
        (const expected)
        (const expectedStop)
        []

-- | What the tests check about the fillings a ready-made fold shows.
data FillingPromise
    = -- | Nothing: it may reject after showing a filling, or end before
      -- its text ('validateFold').
      PromisesNothing
    | -- | It keeps its fillings (@def:keeps-fillings@ in the metatheory).
      PromisesKeeping
    | -- | It holds its fillings (@def:holds-fillings@ in the metatheory),
      -- so it keeps them too.
      PromisesHolding

-- | The properties of a family of folds: each case draws the fold's
-- parameters, then texts for that fold. The fold laws, what it promises
-- about its fillings, its oracle, and where it stops, each with the given
-- covers over the parameters and the text, which keep the widened domain
-- reached. A failing case shows the tables of its parameters' random
-- functions at all the text read.
foldFamilyChecks
    :: forall parameters filling
     . (Show parameters, Eq filling, Show filling)
    => String
    -> FillingPromise
    -> Gen parameters
    -> (parameters -> Gen Text)
    -> (parameters -> Text -> [String])
    -> (parameters -> FillingFold filling)
    -> (parameters -> Text -> Maybe filling)
    -> (parameters -> Text -> Stop filling)
    -> [Check (parameters, Text)]
    -> Spec
foldFamilyChecks
    name
    promise
    genParameters
    textsFor
    tablesFor
    foldOf
    oracleOf
    stopFor
    checks =
        describe name $ do
            prop "the fold laws"
                $ forAllShrinkShow
                    genLawsCase
                    (traverse shrink)
                    (showWithTables lawsCaseTables)
                $ \(parameters, input@(DT.concat -> text, _)) ->
                    covering checks (parameters, text) $
                        prop_foldLaws
                            mostSplitsChecked
                            ( \splitInput ->
                                lawsCaseTables (parameters, splitInput)
                            )
                            (foldOf parameters)
                            input
            case promise of
                PromisesNothing -> pure ()
                PromisesKeeping -> keepsCheck
                PromisesHolding -> keepsCheck >> holdsCheck
            prop "agrees with its oracle"
                $ forAllShrinkShow
                    genTextCase
                    (traverse shrinkByDropping)
                    (showWithTables textCaseTables)
                $ \(parameters, text) ->
                    covering checks (parameters, text) $
                        prop_oracle
                            (foldOf parameters)
                            (oracleOf parameters)
                            text
            prop "stops as soon as no text can complete it"
                $ forAllShrinkShow
                    genTextCase
                    (traverse shrinkByDropping)
                    (showWithTables textCaseTables)
                $ \(parameters, text) ->
                    covering checks (parameters, text) $
                        prop_promptStop
                            (foldOf parameters)
                            (stopFor parameters)
                            text
      where
        -- That the fold keeps its fillings, over the laws' cases.
        keepsCheck :: Spec
        keepsCheck =
            prop "keeps its fillings"
                $ forAllShrinkShow
                    genLawsCase
                    (traverse shrink)
                    (showWithTables lawsCaseTables)
                $ \(parameters, input@(DT.concat -> text, _)) ->
                    covering checks (parameters, text)
                        . stoppedAfterFillingCover
                            6
                            (foldOf parameters)
                            input
                        $ prop_keepsFillingsCovered
                            6.5
                            (foldOf parameters)
                            input

        -- That the fold holds its fillings, over the laws' cases and cut
        -- texts.
        holdsCheck :: Spec
        holdsCheck =
            prop "holds its fillings"
                $ forAllShrinkShow
                    genHoldingCase
                    (traverse shrink)
                    (showWithTables lawsCaseTables)
                $ \(parameters, input@(DT.concat -> text, _)) ->
                    covering checks (parameters, text)
                        . readsOnAfterFillingCover
                            2
                            (foldOf parameters)
                            input
                        $ prop_holdsFillingsCovered
                            6.5
                            (foldOf parameters)
                            input

        -- The fold's parameters, and a text for that fold.
        genTextCase :: Gen (parameters, Text)
        genTextCase = do
            parameters <- genParameters
            text <- textsFor parameters
            pure (parameters, text)

        -- The fold's parameters, and fold input of texts for that fold.
        genLawsCase :: Gen (parameters, ([Text], Text))
        genLawsCase = do
            parameters <- genParameters
            input <- genFoldInput (textsFor parameters)
            pure (parameters, input)

        -- The fold's parameters, and fold input as for the laws, or, half
        -- the time, a text for that fold cut in two: so that the text often
        -- makes a filling and the fold, having read the more text too,
        -- reads on, where holding says more than keeping.
        genHoldingCase :: Gen (parameters, ([Text], Text))
        genHoldingCase = do
            parameters <- genParameters
            input <-
                oneof
                    [ genFoldInput (textsFor parameters)
                    , genCutFoldInput (textsFor parameters)
                    ]
            pure (parameters, input)

        -- Smaller texts, with characters dropped and none replaced: an
        -- oracle built on 'read' also accepts spaces, which the folds
        -- reject, so 'genNumberText' leaves them out, and a character
        -- shrunk by QuickCheck may become one.
        shrinkByDropping :: Text -> [Text]
        shrinkByDropping =
            map DT.pack . shrinkList shrinkNothing . DT.unpack

        -- The tables of a text case's parameters, at its text.
        textCaseTables :: (parameters, Text) -> [String]
        textCaseTables (parameters, text) = tablesFor parameters text

        -- The tables of a laws case's parameters, at all the text read.
        lawsCaseTables :: (parameters, ([Text], Text)) -> [String]
        lawsCaseTables (parameters, (DT.concat -> text, more)) =
            tablesFor parameters (text <> more)

-- | No tables: the parameters of a family with no random functions.
noTables :: parameters -> Text -> [String]
noTables _ _ = []

-- | The covers of a widened separator for the tested 'pairFold' and
-- 'listFold': one other than a space and a comma, and one their parts
-- also use, a digit or a letter of a unit or number word.
separatorChecks :: [Check (Char, Text)]
separatorChecks =
    [ atLeast
        46
        "a separator other than a space and a comma"
        ((`notElem` (" ," :: String)) . fst)
    , atLeast
        20
        "a separator a part also uses"
        ((`elem` ("0129adewkyont" :: String)) . fst)
    ]

-- | The cover of the tested 'listFold''s widened item count: more than
-- four items, past what its texts once held.
manyItemsCheck :: Check (Char, Text)
manyItemsCheck =
    atLeast
        42
        "more than four items"
        ( \(separator, text) ->
            DT.count (DT.singleton separator) text > 3
        )

-- | The covers of 'keywordFold''s widened domain: words and texts beyond
-- the biased branch's characters.
keywordChecks :: [Check ([(Text, Int)], Text)]
keywordChecks =
    [ atLeast
        34
        "a word with a character other than a and b"
        (any (DT.any (`notElem` ("ab" :: String)) . fst) . fst)
    , atLeast
        19
        "a text with a character other than a, b and x"
        (DT.any (`notElem` ("abx" :: String)) . snd)
    ]

-- | The covers of 'nonEmptyFold''s widened domain: texts beyond the biased
-- branch's length and characters.
nonEmptyChecks :: [Check Text]
nonEmptyChecks =
    [ atLeast 14 "a text of more than 3 characters" ((> 3) . DT.length)
    , atLeast
        16
        "a character other than a and b"
        (DT.any (`notElem` ("ab" :: String)))
    ]

-- | The properties of a number fold, against its oracle, with what it
-- promises about its fillings. When any text can complete a number, a @0@
-- can. Every number fold keeps its fillings (@lem:library-folds-keep@ in
-- the metatheory), and the integral ones hold them
-- (@lem:library-folds-hold@).
numberChecks
    :: (Eq number, Show number)
    => String
    -> FillingPromise
    -> FillingFold number
    -> (Text -> Maybe number)
    -> Spec
numberChecks name promise numberFold expected =
    foldChecks
        name
        promise
        genNumberText
        numberFold
        expected
        (completesWithZero expected)

-- | Whether a text can still make a number: when any text can complete it, a
-- @0@ can.
completesWithZero :: (Text -> Maybe number) -> Text -> Bool
completesWithZero expected text =
    isJust (expected text) || isJust (expected (text <> "0"))

-- | The instance's fold for a filling type.
instanceFold
    :: forall filling. (HoleFilling Text filling) => FillingFold filling
instanceFold =
    fromMaybe
        (wholeFold (const (Left "no fillingFold")))
        (fillingFold @Text @filling)

--------------------------------------------------------------------------------
-- Oracles

-- | What an integral fold reads: digits, after a @-@ if it is allowed, with
-- a value in range.
expectedIntegral
    :: (Num number) => Bool -> (Integer -> Bool) -> Text -> Maybe number
expectedIntegral allowsMinus inRange text = do
    let digits :: Text
        digits =
            if allowsMinus
                then fromMaybe text (DT.stripPrefix "-" text)
                else text
    guard (not (DT.null digits) && DT.all isDigit digits)
    value <- readMaybe @Integer (DT.unpack text)
    guard (inRange value)
    pure (fromInteger value)

-- | What 'boundedFold' reads.
expectedBounded
    :: forall number. (Integral number, Bounded number) => Text -> Maybe number
expectedBounded =
    expectedIntegral
        (smallest < 0)
        (\value -> smallest <= value && value <= largest)
  where
    smallest :: Integer
    smallest = toInteger (minBound :: number)

    largest :: Integer
    largest = toInteger (maxBound :: number)

-- | What 'realFloatFold' reads. 'genNumberText' leaves out what only 'read'
-- accepts, so 'readMaybe' is an oracle.
expectedFloat :: (Read number) => Text -> Maybe number
expectedFloat = readMaybe . DT.unpack

-- | Whether a text starts one of the words.
startsAKeyword :: [Text] -> Text -> Bool
startsAKeyword keywordTexts text = any (text `DT.isPrefixOf`) keywordTexts

-- | What 'decimalFold' reads: digits before the point and after it, read as
-- one integer, over a power of 10.
expectedDecimal :: Text -> Maybe Rational
expectedDecimal text = do
    let isNegative :: Bool
        isNegative = "-" `DT.isPrefixOf` text

        wholePart, rest :: Text
        (wholePart, rest) =
            DT.breakOn "." (fromMaybe text (DT.stripPrefix "-" text))
    guard (allDigits wholePart)
    fraction <-
        if DT.null rest
            then Just ""
            else do
                fraction <- DT.stripPrefix "." rest
                guard (allDigits fraction)
                pure fraction
    digitsValue <- readMaybe @Integer (DT.unpack (wholePart <> fraction))
    let magnitude :: Rational
        magnitude = fromInteger digitsValue / 10 ^ DT.length fraction
    pure (if isNegative then negate magnitude else magnitude)

-- | Whether a text is one or more digits.
allDigits :: Text -> Bool
allDigits text = not (DT.null text) && DT.all isDigit text

-- | What 'clockFold' reads: one to three fields split at @:@, the first of
-- any length and the others two digits below 60.
expectedClock :: Text -> Maybe Natural
expectedClock text = case DT.splitOn ":" text of
    firstField : laterFields
        | length laterFields <= 2 && allDigits firstField -> do
            firstValue <- readMaybe @Natural (DT.unpack firstField)
            laterValues <- traverse laterValue laterFields
            pure (foldl joinField firstValue laterValues)
    _ -> Nothing
  where
    -- The fields so far, in the next field's unit, plus that field.
    joinField :: Natural -> Natural -> Natural
    joinField earlier value = earlier * 60 + value

    laterValue :: Text -> Maybe Natural
    laterValue field = do
        guard (DT.length field == 2 && allDigits field)
        value <- readMaybe (DT.unpack field)
        guard (value < 60)
        pure value

-- | Whether 'clockFold' can still read a text: one or two more digits
-- complete any field.
clockCanComplete :: Text -> Bool
clockCanComplete text =
    any (isJust . expectedClock . (text <>)) ["", "0", "00"]

-- | What 'naturalFold' reads.
expectedNatural :: Text -> Maybe Natural
expectedNatural = expectedIntegral False (>= 0)

-- | Whether a text can still make a natural number.
completesNatural :: Text -> Bool
completesNatural = completesWithZero expectedNatural

-- | Words for numbers. @1@ is also a number, so 'orFold' must prefer the
-- number.
numberWords :: [(Text, Natural)]
numberWords = [("one", 1), ("1", 100), ("two", 2)]

-- | Units of time, in days.
units :: [(Text, Natural)]
units = [("day", 1), ("week", 7)]

-- | Whether a text starts one of the words.
startsAWordOf :: [(Text, value)] -> Text -> Bool
startsAWordOf keywords = startsAKeyword (map fst keywords)

-- | The check of the tested 'validateFold'.
atMost100 :: Natural -> Either Text Natural
atMost100 value = if value > 100 then Left "above 100" else Right value

-- | What a state makes, a rejected state making its reason. A machine's
-- fold read with it keeps its fillings
-- (@lem:keeping-text-read-folds@ in the metatheory).
keepingResult :: RandomMachine state -> state -> Either Text state
keepingResult machine state =
    maybe (machineResult machine state) Left (machineRejection machine state)

-- | The states a machine visits reading a text, numbered from 0 in the
-- order first visited: the states after each prefix, as the model reads
-- them. O(n log n) for a text of n characters.
visitedStateNumbers
    :: forall state. (Ord state) => RandomMachine state -> Text -> Map state Int
visitedStateNumbers machine text =
    foldl' numberIfNew Map.empty (snd <$> machinePrefixStates machine text)
  where
    -- The numbering, with the state given the next number if it has none.
    numberIfNew :: Map state Int -> state -> Map state Int
    numberIfNew stateNumbers state
        | Map.member state stateNumbers = stateNumbers
        | otherwise = Map.insert state (Map.size stateNumbers) stateNumbers

-- | The numbered states, by their numbers.
statesByNumber :: Map state Int -> Map Int state
statesByNumber stateNumbers =
    Map.fromList [(number, state) | (state, number) <- Map.toList stateNumbers]

-- | The fold of a machine over 'Int' that copies a machine on its
-- numbered states, and follows a random 'Int' machine everywhere else.
-- On a numbered state, the copy steps to the number of the state the
-- machine steps to, if that state is numbered; its result is the
-- machine's, with the state's number as the filling; and its rejection is
-- the machine's.
numberedCopyFold
    :: forall state
     . (Ord state)
    => RandomMachine state
    -> RandomMachine Int
    -> Map state Int
    -> FillingFold Int
numberedCopyFold machine machineElsewhere stateNumbers =
    foldFilling @Int copyStep copyResult copyRejection copyStart
  where
    -- The numbered states, by their numbers.
    numberedStates :: Map Int state
    numberedStates = statesByNumber stateNumbers

    -- The step: the machine's, from a numbered state to a numbered state.
    copyStep :: Int -> Char -> Int
    copyStep number character =
        fromMaybe (machineStepOn machineElsewhere number character) $ do
            state <- Map.lookup number numberedStates
            Map.lookup (machineStepOn machine state character) stateNumbers

    -- The result: a numbered state's, with its number as the filling.
    copyResult :: Int -> Either Text Int
    copyResult number = case Map.lookup number numberedStates of
        Just state -> number <$ machineResult machine state
        Nothing -> machineResult machineElsewhere number

    -- The rejection: a numbered state's.
    copyRejection :: Int -> Maybe Text
    copyRejection number =
        maybe
            (machineRejection machineElsewhere number)
            (machineRejection machine)
            (Map.lookup number numberedStates)

    -- The first state's number. The first state is always visited (it is
    -- the empty prefix's state), so the random machine's is never used.
    copyStart :: Int
    copyStart =
        fromMaybe
            (machineStart machineElsewhere)
            (Map.lookup (machineStart machine) stateNumbers)

-- | The shortest prefix of a text whose state is rejected, if one is,
-- with that state and the reason, given why a state is rejected and each
-- prefix of the text with its state, shortest first.
machineFirstRejectionBy
    :: (state -> Maybe Text)
    -> NE.NonEmpty (Text, state)
    -> Maybe (Text, state, Text)
machineFirstRejectionBy rejectionOf prefixStates =
    listToMaybe
        [ (prefix, state, reason)
        | (prefix, state) <- toList prefixStates
        , Just reason <- [rejectionOf state]
        ]

-- | What the fold of a machine shows after reading a text, by the model
-- of 'foldChunks', given what a state makes, why a state is rejected, and
-- each prefix of the text with its state, shortest first, the text
-- itself last: with no rejected prefix, what the text's state makes;
-- otherwise, ended at the longest shorter prefix whose state makes a
-- filling, with the first rejected state's result as its whole reading;
-- or, with none, rejected with that state's reason. It serves the
-- machines of 'foldFilling', with their states after each prefix as
-- 'machinePrefixStates' gives them, and every chunk machine whose step
-- reads in turn and keeps its rejections.
machineExpectedBy
    :: forall state filling
     . (state -> Either Text filling)
    -> (state -> Maybe Text)
    -> NE.NonEmpty (Text, state)
    -> (Either Text filling, Maybe Text, Maybe (filling, Text))
machineExpectedBy resultOf rejectionOf prefixStates =
    case machineFirstRejectionBy rejectionOf prefixStates of
        Nothing -> (resultOf finalState, Nothing, Nothing)
        Just (firstRejected, rejectedState, reason) ->
            case listToMaybe (reverse (fillingsBefore firstRejected)) of
                Just (prefix, value) ->
                    ( resultOf rejectedState
                    , Nothing
                    , Just (value, DT.drop (DT.length prefix) text)
                    )
                Nothing -> (Left reason, Just reason, Nothing)
  where
    -- The whole text, and the state after it.
    text :: Text
    finalState :: state
    (text, finalState) = NE.last prefixStates

    -- The prefixes shorter than the given one whose states make a
    -- filling, shortest first, with their fillings.
    fillingsBefore :: Text -> [(Text, filling)]
    fillingsBefore firstRejected =
        [ (prefix, value)
        | (prefix, state) <- NE.take (DT.length firstRejected) prefixStates
        , Right value <- [resultOf state]
        ]

-- | What the tested 'pairFold' reads with the separator: a number, the
-- separator and a unit.
expectedPair :: Char -> Text -> Maybe (Natural, Natural)
expectedPair separator text = do
    let firstPart, rest :: Text
        (firstPart, rest) = DT.break (== separator) text
    secondPart <- DT.stripPrefix (DT.singleton separator) rest
    (,) <$> expectedNatural firstPart <*> lookup secondPart units

-- | What the tested 'listFold' reads with the separator: numbers between
-- separators.
expectedList :: Char -> Text -> Maybe [Natural]
expectedList separator =
    traverse expectedNatural . DT.splitOn (DT.singleton separator)

-- | What the tested 'eitherFold' reads: a number or a unit.
expectedNumberOrUnit :: Text -> Maybe (Either Natural Natural)
expectedNumberOrUnit text =
    (Left <$> expectedNatural text) <|> (Right <$> lookup text units)

-- | Whether the tested 'pairFold' can still read a text with the
-- separator: before the separator, a number can be completed; after it,
-- the number is whole and a unit can be.
pairCanComplete :: Char -> Text -> Bool
pairCanComplete separator text =
    case DT.stripPrefix (DT.singleton separator) rest of
        Nothing -> completesNatural firstPart
        Just secondPart ->
            isJust (expectedNatural firstPart)
                && startsAWordOf units secondPart
  where
    -- The text before the first separator, and the rest from it.
    firstPart, rest :: Text
    (firstPart, rest) = DT.break (== separator) text

-- | Whether the tested 'listFold' can still read a text with the
-- separator: every item but the last is a number, and the last can be
-- completed.
listCanComplete :: Char -> Text -> Bool
listCanComplete separator text =
    case reverse (DT.splitOn (DT.singleton separator) text) of
        [] -> False
        lastItem : earlier ->
            all (isJust . expectedNatural) earlier && completesNatural lastItem

-- | Where the tested 'validateFold' stops: where 'naturalFold' stops, and
-- rejected there when its number fails the check.
validatedStop :: Text -> Stop Natural
validatedStop text =
    case longestStop expectedNatural completesNatural text of
        EndsWith number handedBack ->
            either (const Rejects) (`EndsWith` handedBack) (atMost100 number)
        stop -> stop

-- | Whether a word occurs twice.
repeatsAWord :: [(Text, value)] -> Bool
repeatsAWord keywords = length (nub keywordTexts) < length keywordTexts
  where
    keywordTexts :: [Text]
    keywordTexts = map fst keywords

-- | Each 'Ordering', as 'show' prints it.
orderings :: [(Text, Ordering)]
orderings = [(DT.show ordering, ordering) | ordering <- [minBound .. maxBound]]

-- | What 'charFold' reads.
expectedChar :: Text -> Maybe Char
expectedChar text = case DT.unpack text of
    [only] -> Just only
    _ -> Nothing

-- | A 'spanFold''s parameters: its description and its test, a random
-- function.
data SpanCase = SpanCase
    { spanDescription :: Text
    -- ^ What the fold expects, in its messages.
    , spanTest :: RandomFunction Char Bool
    -- ^ Whether a character may be in the span.
    }
    deriving (Show)

-- | The test of a span case.
spanAccepts :: SpanCase -> Char -> Bool
spanAccepts spanCase = applyRandom (spanTest spanCase)

-- | The 'spanFold' of a span case.
spanFoldOf :: SpanCase -> FillingFold Text
spanFoldOf spanCase =
    spanFold (spanDescription spanCase) (spanAccepts spanCase)

-- | The table of a span case's test, at the characters of the text read.
spanTables :: SpanCase -> Text -> [String]
spanTables spanCase text =
    [ "the test, by the character: "
        <> randomTableOn (spanTest spanCase) (DT.unpack text)
    ]

-- | What a 'spanFold' with the test reads: a non-empty text whose every
-- character passes.
expectedSpan :: (Char -> Bool) -> Text -> Maybe Text
expectedSpan accepts text = do
    guard (not (DT.null text) && DT.all accepts text)
    pure text

-- | What 'nonEmptyFold' reads.
expectedNonEmpty :: Text -> Maybe Text
expectedNonEmpty text = if DT.null text then Nothing else Just text

-- | A lawful fold from one of the families the tests build: random folds
-- by the text read, which reach every lawful fold
-- (@lem:text-read-folds@ in the metatheory), and delimited folds and
-- machines' folds beside them, which weren't made from one. The tests
-- read a 'RandomLawfulFold' off each, and put 'validateFold' on each.
data LawfulSource
    = -- | A random lawful fold.
      SourceRandom RandomLawfulFold
    | -- | The tests' delimited fold.
      SourceDelimited ForbiddenCharacters Text
    | -- | A random machine's fold, its 'Int' fillings shown as text.
      SourceMachine (RandomMachine Int)
    deriving (Show)

-- | The fold of a source. A machine's fillings are shown with 'DT.show',
-- which is one-to-one, so the fold behaves as the machine's does.
foldOfSource :: LawfulSource -> FillingFold Text
foldOfSource (SourceRandom lawfulFold) = lawfulFoldOf lawfulFold
foldOfSource (SourceDelimited forbidden delimiterText) =
    delimitedFold forbidden delimiterText
foldOfSource (SourceMachine machine) = DT.show <$> machineFold machine

-- | The family a 'LawfulSource' is from, for the covers.
data SourceFamily
    = -- | Random folds by the text read.
      RandomFamily
    | -- | The tests' delimited folds.
      DelimitedFamily
    | -- | Random machines' folds.
      MachineFamily
    deriving (Eq)

-- | The family a source is from.
sourceFamily :: LawfulSource -> SourceFamily
sourceFamily source = case source of
    SourceRandom _ -> RandomFamily
    SourceDelimited _ _ -> DelimitedFamily
    SourceMachine _ -> MachineFamily

-- | A lawful fold that keeps its fillings (@def:keeps-fillings@ in the
-- metatheory), of the families the tests build: random folds by the text
-- read that keep their fillings, which reach every such fold
-- (@lem:keeping-text-read-folds@), and, beside them, folds built by other
-- code: machines' folds, machines' folds whose reason grows after they
-- reject, and 'orFold' and 'eitherFold' over two of these. The tests'
-- delimited fold is not among them: it can take back a filling (with the
-- delimiter @ab@ it shows the filling @xa@, then ends at @x@).
data KeepingSource
    = -- | A random fold by the text read that keeps its fillings.
      KeepingRandom RandomLawfulFold
    | -- | A random machine's fold, read so that a rejected state makes no
      -- filling, its 'Int' fillings shown as text.
      KeepingMachine (RandomMachine Int)
    | -- | That machine's fold, with 'growingReasons': a reason that changes
      -- after it rejects, from code other than the random folds'.
      KeepingGrowingReason (RandomMachine Int)
    | -- | Two keeping folds as alternatives (@lem:or-fold-lawful@).
      KeepingAlternative OrCombinator KeepingSource KeepingSource
    deriving (Show)

-- | Which combinator puts two folds together as alternatives.
data OrCombinator
    = -- | 'orFold'.
      UsingOrFold
    | -- | 'eitherFold', its fillings shown as text.
      UsingEitherFold
    deriving (Eq, Show)

-- | Two folds as alternatives, by the combinator. 'eitherFold''s fillings
-- are shown with 'DT.show', which is one-to-one on @Either Text Text@, so
-- the fold behaves as 'eitherFold' does.
alternativeOf
    :: OrCombinator -> FillingFold Text -> FillingFold Text -> FillingFold Text
alternativeOf UsingOrFold leftFold rightFold = orFold leftFold rightFold
alternativeOf UsingEitherFold leftFold rightFold =
    DT.show <$> eitherFold leftFold rightFold

-- | Any fold: a lawful one of the families the tests build, or one that
-- need not be lawful, by the text read or by the chunks read. The folds by
-- the chunks read reach every fold, since a fold is known by what it shows
-- after each list of chunks; the others make ends, rejections and
-- delimiters likely.
data AnyFoldSource
    = -- | A lawful fold of the families 'genLawfulSource' draws.
      AnyLawful LawfulSource
    | -- | A random fold by the text read, which need not be lawful.
      AnyByTextRead RandomFold
    | -- | A random fold by the chunks read, which need not be lawful, and
      -- may depend on how its text was cut.
      AnyByChunksRead RandomChunksFold
    deriving (Show)

-- | The fold of a source.
foldOfAny :: AnyFoldSource -> FillingFold Text
foldOfAny (AnyLawful source) = foldOfSource source
foldOfAny (AnyByTextRead randomFold) = randomFoldOf randomFold
foldOfAny (AnyByChunksRead randomFold) = randomChunksFoldOf randomFold

-- | The fold of a source that keeps its fillings: a lawful one of the
-- families 'genKeepingSource' draws, or a random fold by the text read made
-- to keep them, which need not be lawful. The random folds reach every fold
-- that keeps its fillings, as far as what it shows after each text read
-- whole ('keepingRandomFoldOf').
foldOfAnyKeeping :: Either KeepingSource RandomFold -> FillingFold Text
foldOfAnyKeeping = either foldOfKeeping keepingRandomFoldOf

-- | The fold of a source that holds its fillings: a lawful one of the
-- families 'genHoldingSource' draws, or a random fold by the text read made
-- to hold them, which need not be lawful. The random folds reach every fold
-- that holds its fillings, as far as what it shows after each text read
-- whole ('holdingRandomFoldOf').
foldOfAnyHolding :: Either HoldingSource RandomFold -> FillingFold Text
foldOfAnyHolding = either foldOfHolding holdingRandomFoldOf

-- | The fold of a source as an item fold whose list reads items: before
-- any text it does not reject, and if it has ended there, it hands back
-- nothing. After any text it is the source's fold. A list whose item fold
-- has stopped before any text never cuts its text at a separator, so it can
-- keep its fillings when the item fold does not hold them
-- (@lem:list-fold-keeps@ in the metatheory gives an example). A fold that
-- has not stopped there is left as it is, so every such fold is reached.
startingFoldOf :: Either LawfulSource RandomFold -> FillingFold Text
startingFoldOf source =
    sourceFold
        { fillingRejected = Nothing
        , fillingEnded = (DT.empty <$) <$> fillingEnded sourceFold
        }
  where
    -- The source's own fold.
    sourceFold :: FillingFold Text
    sourceFold = either foldOfSource randomFoldOf source

-- | The pair of any fold and a second fold, given by the function from the
-- second source, with the separator.
pairFoldOf
    :: (secondSource -> FillingFold Text)
    -> (Char, AnyFoldSource, secondSource)
    -> FillingFold (Text, Text)
pairFoldOf foldOfSecond (separator, firstSource, secondSource) =
    pairFold separator (foldOfAny firstSource) (foldOfSecond secondSource)

-- | The family an 'AnyFoldSource' is from, for the covers and for drawing
-- a fold of a given family.
data AnyFoldFamily
    = -- | Lawful folds of the families 'genLawfulSource' draws.
      AnyLawfulFamily
    | -- | Random folds by the text read.
      AnyByTextReadFamily
    | -- | Random folds by the chunks read.
      AnyByChunksReadFamily
    deriving (Bounded, Enum, Eq, Show)

-- | The family a source is from.
anyFoldFamily :: AnyFoldSource -> AnyFoldFamily
anyFoldFamily source = case source of
    AnyLawful _ -> AnyLawfulFamily
    AnyByTextRead _ -> AnyByTextReadFamily
    AnyByChunksRead _ -> AnyByChunksReadFamily

-- | Covers for the family of a source, for the fold on the named side.
anyFamilyCovers :: String -> AnyFoldSource -> Property -> Property
anyFamilyCovers side source =
    cover 16 (family == AnyLawfulFamily) (side <> ": a lawful fold")
        . cover
            16
            (family == AnyByTextReadFamily)
            (side <> ": a fold by the text read")
        . cover
            16
            (family == AnyByChunksReadFamily)
            (side <> ": a fold by the chunks read")
  where
    -- The family the source is from.
    family :: AnyFoldFamily
    family = anyFoldFamily source

-- | The family a keeping source is from, for the covers.
data KeepingFamily
    = -- | Random folds by the text read that keep their fillings.
      KeepingRandomFamily
    | -- | Machines' folds.
      KeepingMachineFamily
    | -- | Machines' folds whose reason grows after they reject.
      KeepingGrowingFamily
    | -- | 'orFold' and 'eitherFold' over two keeping folds.
      KeepingAlternativeFamily
    deriving (Eq)

-- | The family a keeping source is from.
keepingFamily :: KeepingSource -> KeepingFamily
keepingFamily source = case source of
    KeepingRandom _ -> KeepingRandomFamily
    KeepingMachine _ -> KeepingMachineFamily
    KeepingGrowingReason _ -> KeepingGrowingFamily
    KeepingAlternative{} -> KeepingAlternativeFamily

-- | The fold of a keeping source.
foldOfKeeping :: KeepingSource -> FillingFold Text
foldOfKeeping (KeepingRandom lawfulFold) = keepingFoldOf lawfulFold
foldOfKeeping (KeepingMachine machine) = keepingMachineFold machine
foldOfKeeping (KeepingGrowingReason machine) =
    growingReasons (keepingMachineFold machine)
foldOfKeeping (KeepingAlternative combinator leftSource rightSource) =
    alternativeOf
        combinator
        (foldOfKeeping leftSource)
        (foldOfKeeping rightSource)

-- | A machine's fold, read so that a rejected state makes no filling, its
-- 'Int' fillings shown as text.
keepingMachineFold :: RandomMachine Int -> FillingFold Text
keepingMachineFold machine = DT.show <$> machineFoldWith keepingResult machine

-- | The fold a keeping source is adjusted from, which need not keep its
-- fillings: the fold by the text read of the same random functions, the
-- machine's fold with what its states make as drawn, and alternatives
-- over those.
drawnFoldOf :: KeepingSource -> FillingFold Text
drawnFoldOf (KeepingRandom lawfulFold) = lawfulFoldOf lawfulFold
drawnFoldOf (KeepingMachine machine) = DT.show <$> machineFold machine
drawnFoldOf (KeepingGrowingReason machine) =
    growingReasons (DT.show <$> machineFold machine)
drawnFoldOf (KeepingAlternative combinator leftSource rightSource) =
    alternativeOf combinator (drawnFoldOf leftSource) (drawnFoldOf rightSource)

-- | A lawful fold that holds its fillings (@def:holds-fillings@ in the
-- metatheory), of the families the tests build: random folds by the text
-- read that hold their fillings, which reach every such fold
-- (@lem:holding-text-read-folds@), and, beside them, folds built by other
-- code: machines' folds made to meet the condition of that lemma's part 3,
-- and those with 'growingReasons'.
data HoldingSource
    = -- | A random fold by the text read that holds its fillings.
      HoldingRandom RandomLawfulFold
    | -- | A random machine's fold, made to hold its fillings
      -- ('heldMachineFold').
      HoldingMachine (RandomMachine Int)
    | -- | That machine's fold, with 'growingReasons': a reason that changes
      -- after it rejects, from code other than the random folds'.
      HoldingGrowingReason (RandomMachine Int)
    deriving (Show)

-- | The family a holding source is from, for the covers.
data HoldingFamily
    = -- | Random folds by the text read that hold their fillings.
      HoldingRandomFamily
    | -- | Machines' folds made to hold their fillings.
      HoldingMachineFamily
    | -- | Those machines' folds, whose reason grows after they reject.
      HoldingGrowingFamily
    deriving (Eq)

-- | The family a holding source is from.
holdingFamily :: HoldingSource -> HoldingFamily
holdingFamily source = case source of
    HoldingRandom _ -> HoldingRandomFamily
    HoldingMachine _ -> HoldingMachineFamily
    HoldingGrowingReason _ -> HoldingGrowingFamily

-- | The fold of a holding source.
foldOfHolding :: HoldingSource -> FillingFold Text
foldOfHolding (HoldingRandom lawfulFold) = heldFoldOf lawfulFold
foldOfHolding (HoldingMachine machine) = heldMachineFold machine
foldOfHolding (HoldingGrowingReason machine) =
    growingReasons (heldMachineFold machine)

-- | The fold a holding source is adjusted from, which keeps its fillings
-- but need not hold them: the fold by the text read of the same random
-- functions that keeps its fillings, and the machine's fold read so that a
-- rejected state makes its reason.
keptFoldOf :: HoldingSource -> FillingFold Text
keptFoldOf (HoldingRandom lawfulFold) = keepingFoldOf lawfulFold
keptFoldOf (HoldingMachine machine) = keepingMachineFold machine
keptFoldOf (HoldingGrowingReason machine) =
    growingReasons (keepingMachineFold machine)

-- | Whether a state of 'heldMachineFold' comes after one that made a
-- filling.
data FillingSeen
    = -- | No state before it made a filling.
      NoFillingYet
    | -- | A state before it made a filling.
      FillingSeen

-- | A random machine's fold, made to meet the condition of part 3 of
-- @lem:holding-text-read-folds@ in the metatheory: a state that comes
-- after a state that made a filling is rejected if it makes none, and a
-- rejected state makes its reason ('keepingResult'). So a state that makes
-- a filling steps to one that makes a filling or is rejected. A machine
-- that already meets the condition is left as it is, on the states its
-- text visits, so the fold is 'keepingMachineFold''s. Its 'Int' fillings
-- are shown as text. O(1) more work per character.
heldMachineFold :: RandomMachine Int -> FillingFold Text
heldMachineFold machine =
    DT.show . fst
        <$> foldFilling @(Int, FillingSeen)
            heldStep
            heldResult
            heldRejection
            (machineStart machine, NoFillingYet)
  where
    -- The machine's step, noting whether the state it leaves made a
    -- filling. The fold never steps a rejected state.
    heldStep :: (Int, FillingSeen) -> Char -> (Int, FillingSeen)
    heldStep (state, seenBefore) character =
        ( machineStepOn machine state character
        , case machineResult machine state of
            Right _ -> FillingSeen
            Left _ -> seenBefore
        )

    -- The machine's rejection, or, after a state that made a filling, a
    -- rejection of a state that makes none.
    heldRejection :: (Int, FillingSeen) -> Maybe Text
    heldRejection (state, seenBefore) =
        machineRejection machine state <|> case seenBefore of
            FillingSeen
                | isLeft (machineResult machine state) ->
                    Just "no filling after a filling"
            _ -> Nothing

    -- What a state makes, a rejected state making its reason.
    heldResult :: (Int, FillingSeen) -> Either Text (Int, FillingSeen)
    heldResult heldState@(state, _) = case heldRejection heldState of
        Just reason -> Left reason
        Nothing -> heldState <$ machineResult machine state

-- | The stop @lem:text-read-folds@ in the metatheory reads off a fold at a
-- text: its rejection's reason; or, once it has ended, the position of
-- the text before the end among the text's prefixes whose reading is a
-- filling, shortest first; otherwise reading on. O(n²) fold steps for a
-- text of n characters.
stopOfFold :: FillingFold Text -> Text -> LawfulStop
stopOfFold holeFold text = case observeFold (foldMore holeFold text) of
    (_, Just reason, _) -> LawfulRejects reason
    (_, Nothing, Just (_, handedBack)) ->
        -- A lawful fold's text before its end makes a filling, so it is
        -- among them; an unlawful one's isn't, and the position, one past
        -- the last, then points elsewhere.
        LawfulEnds
            ( length
                ( takeWhile
                    (/= DT.length text - DT.length handedBack)
                    fillingLengths
                )
            )
    (_, Nothing, Nothing) -> LawfulReadsOn
  where
    -- The lengths of the text's prefixes whose reading is a filling,
    -- shortest first.
    fillingLengths :: [Int]
    fillingLengths =
        [ prefixLength
        | (prefixLength, prefix) <- zip [0 ..] (DT.inits text)
        , isRight (runFold holeFold prefix)
        ]

--------------------------------------------------------------------------------
-- Generators

-- | Fold input: a text cut into pieces, and more text to read after it.
-- The text is its pieces joined, so the two can't disagree, and the two
-- parts differ in type, so they can't be swapped.
genFoldInput :: Gen Text -> Gen ([Text], Text)
genFoldInput genText = do
    text <- genText
    pieces <- genSplits text
    more <- genText
    pure (pieces, more)

-- | Fold input from one drawn text, cut in two at a random point: the
-- text before the cut, cut into pieces, and the text after it as the more
-- text.
genCutFoldInput :: Gen Text -> Gen ([Text], Text)
genCutFoldInput genText = do
    wholeText <- genText
    cut <- choose (0, DT.length wholeText)
    let
        -- The text before the cut, and the text after it.
        text, more :: Text
        (text, more) = DT.splitAt cut wholeText
    pieces <- genSplits text
    pure (pieces, more)

-- | Forbidden characters, a delimiter and fold input for the delimited
-- fold, drawn as 'genDelimitedSource' draws them.
genDelimitedFoldCase
    :: Gen (ForbiddenCharacters, Text, ([Text], Text))
genDelimitedFoldCase = do
    (forbidden, delimiterText, genText) <- genDelimitedSource
    input <- genFoldInput genText
    pure (forbidden, delimiterText, input)

-- | Forbidden characters, a delimiter, and a generator of texts for that
-- delimited fold, every length growing with QuickCheck's size: the fold
-- is lawful for every forbidden set and every delimiter, so the generator
-- reaches each. The three draw on one pool of characters: @abz@ half the
-- time, so that the forbidden characters, the delimiter and the text
-- often share characters (a delimiter whose first character recurs, a
-- forbidden character inside the delimiter), and otherwise a pool of any
-- characters. Each character is drawn from the pool or from any character
-- ('genBiasedTo'). The forbidden set and the delimiter are each sometimes
-- empty.
genDelimitedSource :: Gen (ForbiddenCharacters, Text, Gen Text)
genDelimitedSource = do
    characterPool <-
        frequency [(1, pure "abz"), (1, listOf1 genTextCharacter)]
    forbiddenText <-
        frequency [(1, pure ""), (3, genBiasedText (DT.pack characterPool))]
    delimiterText <-
        frequency [(1, pure ""), (3, nonEmptyTextOver characterPool)]
    pure
        ( ForbiddenCharacters forbiddenText
        , delimiterText
        , genDelimitedText characterPool delimiterText
        )
  where
    -- A text of characters drawn by 'genBiasedTo', with at least one.
    nonEmptyTextOver :: String -> Gen Text
    nonEmptyTextOver pool = DT.pack <$> listOf1 (genBiasedTo pool)

-- | A text for the delimited fold: pieces joined together, as many as the
-- size allows. Each piece is a character ('genBiasedTo' over the pool), the
-- whole delimiter (where the fold ends) or a start of it (which the fold
-- must hold back until it knows whether the delimiter follows).
genDelimitedText :: String -> Text -> Gen Text
genDelimitedText characterPool delimiterText = DT.concat <$> listOf piece
  where
    -- One piece of the text.
    piece :: Gen Text
    piece =
        frequency
            [ (4, DT.singleton <$> genBiasedTo characterPool)
            , (1, pure delimiterText)
            , (1, delimiterStart)
            ]

    -- The delimiter's first characters, any number of them.
    delimiterStart :: Gen Text
    delimiterStart =
        (`DT.take` delimiterText) <$> choose (0, DT.length delimiterText)

-- | Fold input of any characters, every length growing with QuickCheck's
-- size.
genAnyFoldInput :: Gen ([Text], Text)
genAnyFoldInput = genFoldInput genAnyText

-- | A random test of prefixes, and fold input as 'genAnyFoldInput' draws
-- it.
genPrefixFoldCase :: Gen (RandomFunction Text PrefixEnd, ([Text], Text))
genPrefixFoldCase = (,) <$> arbitrary <*> genAnyFoldInput

-- | A random lawful fold, and fold input as 'genAnyFoldInput' draws it.
genLawfulFoldCase :: Gen (RandomLawfulFold, ([Text], Text))
genLawfulFoldCase = (,) <$> arbitrary <*> genAnyFoldInput

-- | A lawful fold of each family, as often as each other, with a generator
-- of texts drawn as that family's own laws draw them.
genLawfulSource :: Gen (LawfulSource, Gen Text)
genLawfulSource = oneof [randomSource, delimitedSource, machineSource]
  where
    -- A random lawful fold, with texts of any characters.
    randomSource :: Gen (LawfulSource, Gen Text)
    randomSource =
        (\lawfulFold -> (SourceRandom lawfulFold, genAnyText)) <$> arbitrary

    -- A delimited fold, with its texts.
    delimitedSource :: Gen (LawfulSource, Gen Text)
    delimitedSource =
        ( \(forbidden, delimiterText, genText) ->
            (SourceDelimited forbidden delimiterText, genText)
        )
            <$> genDelimitedSource

    -- A random machine's fold, with texts for a machine.
    machineSource :: Gen (LawfulSource, Gen Text)
    machineSource =
        (\machine -> (SourceMachine machine, genMachineText)) <$> arbitrary

-- | A lawful fold that keeps its fillings, of each family, as often as
-- each other, with a generator of texts drawn as that family's own laws
-- draw them, as 'genLawfulSource' draws them. Alternatives nest: each
-- side is drawn at half the size, so the nesting stops once the size is
-- 1 (a size-0 or size-1 draw has no alternatives).
genKeepingSource :: Gen (KeepingSource, Gen Text)
genKeepingSource = sized $ \size ->
    oneof
        ( [randomSource, machineSource, growingSource]
            <> [alternativeSource | size > 1]
        )
  where
    -- A random fold by the text read that keeps its fillings, with texts
    -- of any characters.
    randomSource :: Gen (KeepingSource, Gen Text)
    randomSource =
        (\lawfulFold -> (KeepingRandom lawfulFold, genAnyText)) <$> arbitrary

    -- A random machine's fold that keeps its fillings, with texts for a
    -- machine.
    machineSource :: Gen (KeepingSource, Gen Text)
    machineSource =
        (\machine -> (KeepingMachine machine, genMachineText)) <$> arbitrary

    -- A random machine's fold that keeps its fillings, with a reason that
    -- grows after it rejects, with texts for a machine.
    growingSource :: Gen (KeepingSource, Gen Text)
    growingSource =
        (\machine -> (KeepingGrowingReason machine, genMachineText))
            <$> arbitrary

    -- Two keeping folds as alternatives, each drawn at half the size, with
    -- texts drawn by one side's generator or the other's.
    alternativeSource :: Gen (KeepingSource, Gen Text)
    alternativeSource = do
        combinator <- elements [UsingOrFold, UsingEitherFold]
        (leftSource, genLeftText) <- scale (`div` 2) genKeepingSource
        (rightSource, genRightText) <- scale (`div` 2) genKeepingSource
        pure
            ( KeepingAlternative combinator leftSource rightSource
            , oneof [genLeftText, genRightText]
            )

-- | A lawful fold that holds its fillings, of each family as often as each
-- other, with a generator of texts as 'genKeepingSource' draws them for
-- the same kind of fold.
genHoldingSource :: Gen (HoldingSource, Gen Text)
genHoldingSource = oneof [randomSource, machineSource, growingSource]
  where
    -- A random fold by the text read that holds its fillings, with texts
    -- of any characters.
    randomSource :: Gen (HoldingSource, Gen Text)
    randomSource =
        (\lawfulFold -> (HoldingRandom lawfulFold, genAnyText)) <$> arbitrary

    -- A random machine's fold made to hold its fillings, with texts for a
    -- machine.
    machineSource :: Gen (HoldingSource, Gen Text)
    machineSource =
        (\machine -> (HoldingMachine machine, genMachineText)) <$> arbitrary

    -- That machine's fold, with a reason that grows after it rejects, with
    -- texts for a machine.
    growingSource :: Gen (HoldingSource, Gen Text)
    growingSource =
        (\machine -> (HoldingGrowingReason machine, genMachineText))
            <$> arbitrary

-- | Two folds as alternatives, by either combinator: any lawful folds on
-- the left and on the right, each as 'genLawfulSource' draws it, with fold
-- input of texts drawn by one side's generator or the other's.
genOrCase
    :: Gen ((OrCombinator, LawfulSource, LawfulSource), ([Text], Text))
genOrCase = do
    combinator <- elements [UsingOrFold, UsingEitherFold]
    (leftSource, genLeftText) <- genLawfulSource
    (rightSource, genRightText) <- genLawfulSource
    input <- genFoldInput (oneof [genLeftText, genRightText])
    pure ((combinator, leftSource, rightSource), input)

-- | A lawful fold of each family, as 'genLawfulSource' draws it, a
-- random check, and fold input as the family's own laws draw it. The
-- check is a random function of the filling.
genValidateCase
    :: Gen
        ( LawfulSource
        , RandomFunction Text (Either Text Text)
        , ([Text], Text)
        )
genValidateCase = do
    (source, input) <- genSourceCase genLawfulSource
    checkFunction <- arbitrary
    pure (source, checkFunction, input)

-- | Smaller cases of 'genValidateCase': the fold input shrunk, and the fold
-- and its check kept.
shrinkValidateCase
    :: ( LawfulSource
       , RandomFunction Text (Either Text Text)
       , ([Text], Text)
       )
    -> [ ( LawfulSource
         , RandomFunction Text (Either Text Text)
         , ([Text], Text)
         )
       ]
shrinkValidateCase (source, checkFunction, input) =
    (,,) source checkFunction <$> shrink input

-- | A separator, two lawful folds of the families 'genLawfulSource' draws,
-- and fold input for their pair, of texts as 'genPairOver' draws them
-- from the two folds' own texts.
genPairCase
    :: Gen ((Char, LawfulSource, LawfulSource), ([Text], Text))
genPairCase = do
    separator <- genSeparator
    (firstSource, genFirstText) <- genLawfulSource
    (secondSource, genSecondText) <- genLawfulSource
    input <-
        genFoldInput (genPairOver separator genFirstText genSecondText)
    pure ((separator, firstSource, secondSource), input)

-- | A separator, a lawful fold of the families 'genLawfulSource' draws,
-- and fold input for its list, of texts of two kinds as often as each
-- other. A drawn text is the fold's own texts joined by the separator, as
-- 'genSeparated' draws them. A searched text is a first item, the
-- separator and a last item. The first item is one of the fold's own
-- texts without the separator, at half the size, searched for so that
-- the list reads on past the separator after it, or a drawn one when
-- none is found. The last item is one of the fold's own texts at the
-- whole size. So the list often reaches a later item with text left after
-- that item stops, where only a list that reads on through a rejected
-- item's fold shows what does not depend on where the input was cut.
-- Most first items a fold reads through are rejected at the separator,
-- since their whole reading is a reason, so they are searched for, not
-- left to chance. Only the texts are searched for, never the fold, so
-- each family and each fold stays as likely.
genListCase :: Gen ((Char, LawfulSource), ([Text], Text))
genListCase = do
    separator <- genSeparator
    (source, genItemText) <- genLawfulSource
    let
        -- The list of the source's fold.
        listOfSource :: FillingFold [Text]
        listOfSource = listFold separator (foldOfSource source)

        -- Whether the list, having read the item and the separator, has
        -- neither rejected nor ended.
        readsPastSeparator :: Text -> Bool
        readsPastSeparator itemText =
            not
                ( fillingStopped
                    (foldMore listOfSource (DT.snoc itemText separator))
                )

        -- A searched text: a first item, the separator and a last item.
        genSearchedText :: Gen Text
        genSearchedText = do
            firstItem <-
                searchedOrDrawn
                    (DT.filter (/= separator) <$> scale (`div` 2) genItemText)
                    readsPastSeparator
            lastItem <- genItemText
            pure (firstItem <> DT.singleton separator <> lastItem)
    input <-
        oneof
            [ genFoldInput (genSeparated separator genItemText)
            , genFoldInput genSearchedText
            ]
    pure ((separator, source), input)

-- | A separator for a combinator over lawful folds: any character, half
-- the time from a, b and z, the characters the families' biased texts
-- use, so that the separator often lands inside an inner fold's text.
genSeparator :: Gen Char
genSeparator = genBiasedTo "abz"

-- | Texts drawn by the generator, joined by the separator: at least one,
-- as many as the size allows. They share the size, so that the whole
-- text grows with the size as one drawn text does. Half the time every
-- part but the last is a copy of the first, so that a fold that reads
-- the first part whole without stopping reads the others the same way,
-- and reaches the last part, which then takes half the size, so that it
-- has text left after the fold stops in it.
genSeparated :: Char -> Gen Text -> Gen Text
genSeparated separator genText = sized $ \size -> do
    partCount <- choose (1, size + 1)
    -- A part, sharing the size with the others.
    let genPart :: Gen Text
        genPart = resize (size `div` partCount) genText
    parts <-
        frequency
            [ (1, vectorOf partCount genPart)
            ,
                ( 1
                , ( \firstPart lastPart ->
                        replicate (partCount - 1) firstPart <> [lastPart]
                  )
                    <$> genPart
                    <*> resize (size `div` 2) genText
                )
            ]
    pure (DT.intercalate (DT.singleton separator) parts)

-- | A text for a pair: a first part from the first generator; then, three
-- times in four, the separator and a second part of texts from the second
-- generator joined by the separator ('genSeparated'), since the second
-- part can hold it. The two parts share the size.
genPairOver :: Char -> Gen Text -> Gen Text -> Gen Text
genPairOver separator genFirstText genSecondText = do
    firstPart <- scale (`div` 2) genFirstText
    frequency
        [ (1, pure firstPart)
        ,
            ( 3
            , (\secondPart -> firstPart <> DT.singleton separator <> secondPart)
                <$> scale (`div` 2) (genSeparated separator genSecondText)
            )
        ]

-- | Any fold, of each family as often as each other, as
-- 'genAnyFoldSourceOf' draws it.
genAnyFoldSource :: Gen (AnyFoldSource, Gen Text)
genAnyFoldSource = elements [minBound .. maxBound] >>= genAnyFoldSourceOf

-- | A fold of the family, with a generator of texts: a lawful fold's own,
-- as 'genLawfulSource' draws them, and any characters for the random
-- folds.
genAnyFoldSourceOf :: AnyFoldFamily -> Gen (AnyFoldSource, Gen Text)
genAnyFoldSourceOf family = case family of
    AnyLawfulFamily -> first AnyLawful <$> genLawfulSource
    AnyByTextReadFamily ->
        (\randomFold -> (AnyByTextRead randomFold, genAnyText)) <$> arbitrary
    AnyByChunksReadFamily ->
        (\randomFold -> (AnyByChunksRead randomFold, genAnyText))
            <$> arbitrary

-- | A lawful source from the generator, or a random fold by the text read,
-- as often as each other, with a generator of texts: the lawful source's
-- own, and any characters for the random fold.
genLawfulOrRandom
    :: Gen (lawfulSource, Gen Text)
    -> Gen (Either lawfulSource RandomFold, Gen Text)
genLawfulOrRandom genLawful =
    oneof
        [ first Left <$> genLawful
        , (\randomFold -> (Right randomFold, genAnyText)) <$> arbitrary
        ]

-- | A case for a pair whose second fold keeps its fillings, as
-- 'genPairCaseWith' draws it, searching for pairs that have rejected or
-- ended, where keeping constrains them.
genKeepingPairCase
    :: Gen
        ( (Char, AnyFoldSource, Either KeepingSource RandomFold)
        , ([Text], Text)
        )
genKeepingPairCase =
    genPairCaseWith
        (genLawfulOrRandom genKeepingSource)
        foldOfAnyKeeping
        fillingStopped

-- | A case for a pair whose second fold holds its fillings, as
-- 'genPairCaseWith' draws it, searching for pairs that read on, where
-- holding says more than keeping.
genHoldingPairCase
    :: Gen
        ( (Char, AnyFoldSource, Either HoldingSource RandomFold)
        , ([Text], Text)
        )
genHoldingPairCase =
    genPairCaseWith
        (genLawfulOrRandom genHoldingSource)
        foldOfAnyHolding
        (not . fillingStopped)

-- | A separator, any fold as the first part, a second source from the
-- generator, whose fold the function gives, and fold input. The test says
-- which pairs, having read the text and the more text, a searched case
-- looks for. The first fold's family is drawn first, each as often as the
-- others; then the case is of two kinds, as often as each other. A drawn
-- case has a first fold of that family, and a text as 'genPairOver' draws
-- it from the two folds' own texts, cut into pieces, and more text: half
-- the time another such text, and otherwise the second fold's own texts
-- joined by the separator ('genSeparated'), so that the second part, once
-- it shows a filling, often reads on in its own texts and stops there. A
-- searched case is made of parts searched for among the same draws: a
-- first fold of that family together with a first part of its texts,
-- without the separator, after which the first fold reads past the
-- separator; a second part at which the second fold shows a filling; and
-- more text after which the pair passes the test. The first fold is
-- searched for with its part, not only the part, since most folds that
-- need not be lawful have ended before reading anything, handing back
-- text, and then no part reads past the separator; and it is searched for
-- within the drawn family, so that each family stays as likely. A part
-- that is not found is a drawn one.
genPairCaseWith
    :: forall secondSource
     . Gen (secondSource, Gen Text)
    -> (secondSource -> FillingFold Text)
    -> (FillingFold (Text, Text) -> Bool)
    -> Gen ((Char, AnyFoldSource, secondSource), ([Text], Text))
genPairCaseWith genSecond foldOfSecond passes = do
    separator <- genSeparator
    firstFamily <- elements [minBound .. maxBound]
    (secondSource, genSecondText) <- genSecond
    let
        -- The second part's fold.
        secondFold :: FillingFold Text
        secondFold = foldOfSecond secondSource

        -- A text for a pair whose first fold has the given texts.
        genTextAfter :: Gen Text -> Gen Text
        genTextAfter genFirstText =
            genPairOver separator genFirstText genSecondText

        -- More text after a text for a pair whose first fold has the given
        -- texts.
        genMoreAfter :: Gen Text -> Gen Text
        genMoreAfter genFirstText =
            oneof
                [ genTextAfter genFirstText
                , genSeparated separator genSecondText
                ]

        -- A first fold of the family, with its texts, and a first part of
        -- them without the separator, at half the size, as in
        -- 'genPairOver'.
        genFirstWithPart :: Gen ((AnyFoldSource, Gen Text), Text)
        genFirstWithPart = do
            firstWithTexts@(_, genFirstText) <- genAnyFoldSourceOf firstFamily
            firstPart <-
                DT.filter (/= separator) <$> scale (`div` 2) genFirstText
            pure (firstWithTexts, firstPart)

        -- A second part, of the second fold's texts joined by the
        -- separator, at half the size, as in 'genPairOver'.
        genSecondPart :: Gen Text
        genSecondPart = scale (`div` 2) (genSeparated separator genSecondText)

        -- Whether the first fold, having read its part and the separator,
        -- reads past the separator: its pair with a second fold that never
        -- rejects has not rejected there. The case's own second fold is
        -- left out, since one that need not be lawful may reject before
        -- reading anything and still show a filling later.
        readsPastSeparator :: ((AnyFoldSource, Gen Text), Text) -> Bool
        readsPastSeparator ((firstSource, _), firstPart) =
            isNothing
                ( fillingRejected
                    (foldMore pairAlone (DT.snoc firstPart separator))
                )
          where
            -- The first fold's pair with a second fold that never rejects.
            pairAlone :: FillingFold (Text, Text)
            pairAlone =
                pairFold separator (foldOfAny firstSource) (wholeFold Right)

        -- A drawn case: its first fold and its fold input.
        genDrawnCase :: Gen (AnyFoldSource, ([Text], Text))
        genDrawnCase = do
            (firstSource, genFirstText) <- genAnyFoldSourceOf firstFamily
            text <- genTextAfter genFirstText
            pieces <- genSplits text
            more <- genMoreAfter genFirstText
            pure (firstSource, (pieces, more))

        -- A searched case, each part a drawn one when not found: its
        -- first fold and its fold input.
        genSearchedCase :: Gen (AnyFoldSource, ([Text], Text))
        genSearchedCase = do
            ((firstSource, genFirstText), firstPart) <-
                searchedOrDrawn genFirstWithPart readsPastSeparator
            secondPart <-
                searchedOrDrawn genSecondPart (isRight . runFold secondFold)
            let
                -- The pair of the two parts' folds.
                pairOfSources :: FillingFold (Text, Text)
                pairOfSources =
                    pairFoldOf
                        foldOfSecond
                        (separator, firstSource, secondSource)

                -- The text: the two parts, joined by the separator.
                text :: Text
                text = firstPart <> DT.singleton separator <> secondPart

                -- Whether the pair, having read the text and the more
                -- text, passes the test.
                passesAfterText :: Text -> Bool
                passesAfterText more =
                    passes (foldMore pairOfSources (text <> more))
            pieces <- genSplits text
            more <- searchedOrDrawn (genMoreAfter genFirstText) passesAfterText
            pure (firstSource, (pieces, more))
    (firstSource, input) <- oneof [genDrawnCase, genSearchedCase]
    pure ((separator, firstSource, secondSource), input)

-- | A separator, a lawful fold that holds its fillings as the item fold,
-- as 'genHoldingSource' draws it, and fold input for its list, of texts as
-- 'genSeparated' draws them from the item fold's own texts, each of two
-- kinds half the time: fold input of such texts, so that the last item of
-- the text often shows a filling and reads on into the more text, past a
-- separator and into later items, where holding is needed; and one such
-- text cut in two at a random point ('genCutFoldInput'), whose more text
-- is cut short at its first separator, or half the time at its start, and
-- followed there by a separator and an item the item fold rejects, so
-- that the list must end at its items there. A holding fold rejects only
-- before any filling, so an item of its own texts that it rejects is
-- searched for, not left to chance; when none is found, the cut text keeps
-- its own more text, which reads on past a separator as the first kind
-- does.
genKeepingListCase :: Gen ((Char, HoldingSource), ([Text], Text))
genKeepingListCase = do
    separator <- genSeparator
    (source, genItemText) <- genHoldingSource
    let
        -- A text of items for the list.
        genItemsText :: Gen Text
        genItemsText = genSeparated separator genItemText

        -- A cut text of items, whose more text, up to its first separator
        -- or else none of it, is followed by a separator and an item the
        -- item fold rejects, when one is found.
        genWithRejectedItem :: Gen ([Text], Text)
        genWithRejectedItem = do
            (pieces, more) <- genCutFoldInput genItemsText
            lastItemMore <-
                elements [DT.takeWhile (/= separator) more, DT.empty]
            maybeRejected <-
                suchThatMaybe
                    (DT.filter (/= separator) <$> genItemText)
                    (isJust . fillingRejected . foldMore (foldOfHolding source))
            pure
                ( pieces
                , maybe
                    more
                    ( \rejectedItem ->
                        lastItemMore
                            <> DT.singleton separator
                            <> rejectedItem
                    )
                    maybeRejected
                )
    input <-
        oneof
            [ genFoldInput genItemsText
            , genWithRejectedItem
            ]
    pure ((separator, source), input)

-- | A separator, a lawful fold or a random one as the item fold, and fold
-- input of the item fold's own texts without the separator. Three times in
-- four the input is searched for, so that the item fold drops a filling
-- there ('dropsFilling'): once by rejecting, and twice by showing a reason
-- and reading on, which is rarer. Searched texts are drawn at half the
-- size, since a lawful fold seldom reads on through a long text. Only the
-- input is searched for, never the fold, so each kind of fold stays as
-- likely.
genDroppingListCase
    :: Gen ((Char, Either LawfulSource RandomFold), ([Text], Text))
genDroppingListCase = do
    separator <- genSeparator
    (source, genItemText) <- genLawfulOrRandom genLawfulSource
    let
        -- The item fold.
        itemFold :: FillingFold Text
        itemFold = startingFoldOf source

        -- Fold input of the item fold's texts, without the separator.
        genItemInput :: Gen ([Text], Text)
        genItemInput = genFoldInput (DT.filter (/= separator) <$> genItemText)

        -- Such input at half the size, where the item fold drops a filling
        -- and has rejected or not, as the argument says; or a drawn one,
        -- when none is found.
        genDropping :: Bool -> Gen ([Text], Text)
        genDropping byRejecting =
            searchedOrDrawn (scale (`div` 2) genItemInput) $ \itemInput ->
                dropsFilling itemFold itemInput
                    && rejectedAfter
                        itemFold
                        (DT.concat (inputPieces itemInput))
                        == byRejecting
    input <-
        frequency
            [ (1, genItemInput)
            , (1, genDropping True)
            , (2, genDropping False)
            ]
    pure ((separator, source), input)

-- | A random parser, and fold input of any characters.
genWholeFoldCase
    :: Gen (RandomFunction Text (Either Text Text), ([Text], Text))
genWholeFoldCase = (,) <$> arbitrary <*> genAnyFoldInput

-- | 'wholeFold' over a random parser.
randomParserFold
    :: RandomFunction Text (Either Text Text) -> FillingFold Text
randomParserFold = wholeFold . applyRandom

-- | A reason, and fold input of any characters, as 'genAnyFoldInput'
-- draws it.
genRejectedFoldCase :: Gen (Text, ([Text], Text))
genRejectedFoldCase = (,) <$> genAnyText <*> genAnyFoldInput

-- | A random map over the fillings, each of three kinds as often: any
-- function; one whose results are at most one character long; and one with
-- two results, the empty text and @a@, so that it often sends two different
-- fillings to one.
genMapping :: Gen (RandomFunction Text Text)
genMapping =
    oneof
        [ arbitrary
        , fmap (DT.take 1) <$> arbitrary
        , fmap twoValued <$> arbitrary
        ]
  where
    -- The empty text for a result of even length, and @a@ otherwise.
    twoValued :: Text -> Text
    twoValued result = if even (DT.length result) then "" else "a"

-- | A source from the generator, and fold input of the source's texts.
-- @source@ is what the generator pairs with a generator of texts: a fold's
-- parts, or a description of a fold.
genSourceCase :: Gen (source, Gen Text) -> Gen (source, ([Text], Text))
genSourceCase genSource = do
    (source, genText) <- genSource
    input <- genFoldInput genText
    pure (source, input)

-- | A case of a source, as 'genSourceCase' draws it, with a random map over
-- its fold's fillings. @source@ describes the fold.
genMappedCase
    :: Gen (source, Gen Text)
    -> Gen ((source, RandomFunction Text Text), ([Text], Text))
genMappedCase genSource = do
    (source, input) <- genSourceCase genSource
    mappingFunction <- genMapping
    pure ((source, mappingFunction), input)

-- | Any fold, as 'genAnyFoldSource' draws it, a random map over its
-- fillings, a random check, and fold input of
-- the fold's texts.
genMappedCheckCase
    :: Gen
        ( ( AnyFoldSource
          , RandomFunction Text Text
          , RandomFunction Text (Either Text Text)
          )
        , ([Text], Text)
        )
genMappedCheckCase = do
    ((source, mappingFunction), input) <- genMappedCase genAnyFoldSource
    checkFunction <- arbitrary
    pure ((source, mappingFunction, checkFunction), input)

-- | Two folds, each as 'genAnyFoldSource' draws it, a random map over the
-- fillings of each, and fold input of texts drawn by one fold's generator
-- or the other's. 'orFold' takes only the first map.
genTwoMappedCase
    :: Gen
        ( ( RandomFunction Text Text
          , RandomFunction Text Text
          , AnyFoldSource
          , AnyFoldSource
          )
        , ([Text], Text)
        )
genTwoMappedCase = do
    (leftSource, genLeftText) <- genAnyFoldSource
    (rightSource, genRightText) <- genAnyFoldSource
    leftMapping <- genMapping
    rightMapping <- genMapping
    input <- genFoldInput (oneof [genLeftText, genRightText])
    pure ((leftMapping, rightMapping, leftSource, rightSource), input)

-- | A separator, two folds, each as 'genAnyFoldSource' draws it, a random
-- map over the fillings of each, and fold input for their pair, of texts as
-- 'genPairOver' draws them from the two folds' own texts.
genPairMappedCase
    :: Gen
        ( ( Char
          , RandomFunction Text Text
          , RandomFunction Text Text
          , AnyFoldSource
          , AnyFoldSource
          )
        , ([Text], Text)
        )
genPairMappedCase = do
    separator <- genSeparator
    (firstSource, genFirstText) <- genAnyFoldSource
    (secondSource, genSecondText) <- genAnyFoldSource
    firstMapping <- genMapping
    secondMapping <- genMapping
    input <-
        genFoldInput (genPairOver separator genFirstText genSecondText)
    pure
        ( (separator, firstMapping, secondMapping, firstSource, secondSource)
        , input
        )

-- | A separator, a fold as 'genAnyFoldSource' draws it, a random map over
-- its fillings, and fold input for its list, of texts as 'genSeparated'
-- draws them from the fold's own texts.
genListMappedCase
    :: Gen
        ( (Char, RandomFunction Text Text, AnyFoldSource)
        , ([Text], Text)
        )
genListMappedCase = do
    separator <- genSeparator
    (source, genItemText) <- genAnyFoldSource
    mappingFunction <- genMapping
    input <- genFoldInput (genSeparated separator genItemText)
    pure ((separator, mappingFunction, source), input)

-- | A random machine over 'Int', and fold input as 'genMachineInput'
-- draws it.
genMachineCase :: Gen (RandomMachine Int, ([Text], Text))
genMachineCase = (,) <$> arbitrary <*> genMachineInput

-- | Fold input for a machine, of texts as 'genMachineText' draws them.
genMachineInput :: Gen ([Text], Text)
genMachineInput = genFoldInput genMachineText

-- | A text for a machine: any characters, as many as the size allows,
-- half of them drawn from a and b, so that a state meets the same
-- character again.
genMachineText :: Gen Text
genMachineText = genBiasedText "ab"

-- | A machine over lists of numbers, the random 'Int' machine its
-- numbered copy follows off the machine's visited states, and fold input
-- as 'genMachineInput' draws it. Lists of numbers have more values than
-- 'Int', so no numbering of all of them fits in 'Int': the copy can only
-- follow the machine where the text goes.
genNumberedCopyCase
    :: Gen (RandomMachine [Int], RandomMachine Int, ([Text], Text))
genNumberedCopyCase = (,,) <$> arbitrary <*> arbitrary <*> genMachineInput

-- | Smaller cases of 'genNumberedCopyCase': the fold input shrunk, and both
-- machines kept.
shrinkNumberedCopyCase
    :: (RandomMachine [Int], RandomMachine Int, ([Text], Text))
    -> [(RandomMachine [Int], RandomMachine Int, ([Text], Text))]
shrinkNumberedCopyCase (machine, machineElsewhere, input) =
    (,,) machine machineElsewhere <$> shrink input

-- | Decimals with as many digits on each side of the point as the size
-- allows, some with no point or no digits after it, and some with a near
-- miss at the end.
genDecimalText :: Gen Text
genDecimalText = do
    sign <- elements ["", "-"]
    wholePart <- genTextOver "0123456789"
    point <- frequency [(3, pure "."), (1, pure "")]
    fraction <- genTextOver "0123456789"
    ending <- frequency [(4, pure ""), (1, elements ["e5", ".", "-", "x"])]
    pure (sign <> wholePart <> point <> fraction <> ending)

-- | Clock texts: a first field of as many digits as the size allows, and
-- later fields of two digits, with tens digits above 5 now and then and
-- now and then a near miss of any number of digits; the same cut at any
-- point, so that a field is incomplete; and texts over clock characters or
-- of any characters. The number of later fields is drawn at a random size
-- ('atRandomSize'), so that the counts the fold reads (none, one or two)
-- are common, and every count is reached.
genClockText :: Gen Text
genClockText =
    frequency
        [ (3, clockText)
        , (2, clockText >>= cutShort)
        , (1, genAlphabetOrAnyText "059:x")
        ]
  where
    -- The fields, joined by colons.
    clockText :: Gen Text
    clockText = DT.intercalate ":" <$> fields

    -- The text with at least one character dropped from its end, and any
    -- number of them.
    cutShort :: Text -> Gen Text
    cutShort text = (`DT.dropEnd` text) <$> choose (1, max 1 (DT.length text))

    -- The first field and the later ones.
    fields :: Gen [Text]
    fields = do
        firstField <- genTextOver "0123456789"
        laterFields <- atRandomSize (listOf laterField)
        pure (firstField : laterFields)

    -- A later field: two digits below 70, or digits of any number.
    laterField :: Gen Text
    laterField =
        frequency
            [
                ( 4
                , (\tens ones -> DT.pack [tens, ones])
                    <$> elements ['0' .. '6']
                    <*> elements ['0' .. '9']
                )
            , (1, genTextOver "0123456789")
            ]

-- | One part of a filling: numbers, words, near misses of both, and whole
-- parts with text after them, where a fold ends.
genPartText :: Gen Text
genPartText =
    frequency
        [ (2, genTextOver "0129")
        , (2, elements ["day", "week", "one", "two", "1"])
        , (1, genKeywordText "adewkyont" ["day", "week", "one", "two"])
        , (1, genTextOver "1x-")
        , (1, (<>) <$> elements ["12", "day", "one"] <*> genTrailing)
        ]

-- | Text that can't follow a whole number or word.
genTrailing :: Gen Text
genTrailing = elements ["x", " ", "x1", "-"]

-- | Two parts, mostly a number and a unit with the separator between them.
genPairText :: Char -> Gen Text
genPairText separator = do
    firstPart <- frequency [(3, genTextOver "0129"), (1, genPartText)]
    separatorText <-
        frequency [(3, pure (DT.singleton separator)), (1, pure "")]
    secondPart <- frequency [(3, elements (map fst units)), (1, genPartText)]
    trailing <- frequency [(3, pure ""), (1, genTrailing)]
    pure (firstPart <> separatorText <> secondPart <> trailing)

-- | Parts separated by the separator, as many as the size allows
-- ('genSeparated'): half the time any parts, and half the time natural
-- numbers only, so that the whole text often makes a list.
genListText :: Char -> Gen Text
genListText separator =
    oneof
        [ genSeparated separator genPartText
        , genSeparated separator (DT.show <$> arbitrarySizedNatural @Integer)
        ]

-- | A separator for the tested 'pairFold' and 'listFold': any character,
-- half the time from the characters their parts use, a space and a
-- comma, so that the separator often lands inside a part.
genPartSeparator :: Gen Char
genPartSeparator = genBiasedTo " ,0129adewkyontx-"

-- | Texts of which a third are empty, a third over @ab@, and a third of
-- any characters, each as long as the size allows.
genMaybeEmpty :: Gen Text
genMaybeEmpty = oneof [pure "", genTextOver "ab", genAnyText]

-- | A random description of any characters, and a random test.
genSpanCase :: Gen SpanCase
genSpanCase = SpanCase <$> genAnyText <*> arbitrary

-- | Texts for a span, as long as the size allows: characters the test
-- accepts three times in four (any character when none is found), and
-- otherwise any character; so long spans occur, and a span often meets a
-- character that fails.
genSpanText :: SpanCase -> Gen Text
genSpanText spanCase = DT.pack <$> listOf spanCharacter
  where
    -- A character the test accepts three times in four, and otherwise any
    -- character.
    spanCharacter :: Gen Char
    spanCharacter =
        frequency [(3, acceptedCharacter), (1, genTextCharacter)]

    -- A character the test accepts, or any character when none is found
    -- soon: a test that accepts almost nothing must not make the
    -- generator loop.
    acceptedCharacter :: Gen Char
    acceptedCharacter =
        (genTextCharacter `suchThatMaybe` spanAccepts spanCase)
            >>= maybe genTextCharacter pure

-- | As many words as the size allows, each over @ab@ half the time and
-- otherwise of any characters; then a random sublist of them, each
-- extended by more such text, so that a word is often a proper prefix of
-- another; then a random sublist of the first words again, so that words
-- of either kind repeat; all in a random order, each with its position as
-- its value. Every length grows with the size. With them, fold input of
-- those words, of words with more text after them, and of other text; and
-- a third of the time, when a word was extended, that word followed by
-- part of its extension. 'keywordFold' is parametric in its
-- values, and distinct positions tell every word apart, so one type of
-- values stands for all.
genKeywordInput :: Gen ([(Text, Int)], ([Text], Text))
genKeywordInput = do
    count <- sized $ \size -> choose (0, size)
    firstTexts <- vectorOf count (genAlphabetOrAnyText "ab")
    extensions <- traverse withSuffix =<< sublistOf firstTexts
    repeatedTexts <- sublistOf firstTexts
    keywordTexts <-
        shuffle
            (firstTexts <> map (uncurry (<>)) extensions <> repeatedTexts)
    input <-
        frequency $
            (2, genFoldInput (genKeywordText "abx" keywordTexts))
                : [(1, genOnIntoLonger extensions) | not (null extensions)]
    pure (zip keywordTexts [0 ..], input)
  where
    -- The word, with more text over @ab@ or of any characters to extend it.
    withSuffix :: Text -> Gen (Text, Text)
    withSuffix wordText = (,) wordText <$> genAlphabetOrAnyText "ab"

    -- Fold input that reads a word, then a prefix of the suffix that
    -- extends it into a longer word, so that the fold reads on after a
    -- filling.
    genOnIntoLonger :: [(Text, Text)] -> Gen ([Text], Text)
    genOnIntoLonger extensions = do
        (wordText, suffix) <- elements extensions
        pieces <- genSplits wordText
        suffixLength <- choose (0, DT.length suffix)
        pure (pieces, DT.take suffixLength suffix)

-- | Texts for 'charFold', drawn as 'genKeywordText' draws them with words
-- of one character each: the fold's own fillings, alone or followed by
-- more text, so that the fold ends with text after it, and otherwise texts
-- over @ab@ or of any characters. The characters are @a@ or @b@ half the
-- time ('genBiasedTo'), and as many as the size allows.
genCharFoldText :: Gen Text
genCharFoldText =
    genKeywordText "ab" . map DT.singleton =<< listOf1 (genBiasedTo "ab")

-- | The words, with every text between two of them added as a word, each
-- numbered after the last: so that every text that begins with a word and
-- begins a word is a word (@lem:library-folds-hold@ in the metatheory).
-- Words that already meet this are left as they are. O(k · L² · log k)
-- for k words of at most L characters.
withWordsBetween :: [(Text, Int)] -> [(Text, Int)]
withWordsBetween keywords =
    keywords <> zip (Set.toList addedWords) [length keywords ..]
  where
    -- The words, as a set.
    wordSet :: Set Text
    wordSet = Set.fromList (map fst keywords)

    -- The texts between two words that are not words themselves.
    addedWords :: Set Text
    addedWords = Set.fromList (concatMap wordsBetweenIn (Set.toList wordSet))

    -- The prefixes of a word that begin with a word and are not words.
    wordsBetweenIn :: Text -> [Text]
    wordsBetweenIn wordText =
        [ prefix
        | (prefix, afterAWord) <- zip prefixes (scanl1 (||) prefixIsWord)
        , afterAWord
        , not (Set.member prefix wordSet)
        ]
      where
        -- The word's prefixes, shortest first.
        prefixes :: [Text]
        prefixes = DT.inits wordText

        -- Whether each prefix is a word.
        prefixIsWord :: [Bool]
        prefixIsWord = map (`Set.member` wordSet) prefixes

-- | The words, the words with more text after them, texts of the
-- alphabet, and texts of any characters, each as long as the size allows.
genKeywordText :: Text -> [Text] -> Gen Text
genKeywordText alphabet [] = genAlphabetOrAnyText alphabet
genKeywordText alphabet keywordTexts =
    frequency
        [ (2, elements keywordTexts)
        , (1, (<>) <$> elements keywordTexts <*> genTextOver alphabet)
        , (2, genTextOver alphabet)
        , (1, genAnyText)
        ]

-- | Texts for the number folds: valid numbers, numbers at the edge of the
-- bounded types, long numbers, texts over number characters, and texts of
-- any characters but those that only 'read' accepts. 'read' also reads
-- spaces, parentheses, hex and octal (@0x@, @0o@), @Infinity@ and @NaN@,
-- which the folds reject, so leaving out the characters they need
-- ('isReadOnly') keeps 'readMaybe' an oracle.
genNumberText :: Gen Text
genNumberText =
    frequency
        [ (3, genTextOver "0189-.eE+az")
        ,
            ( 1
            , DT.pack
                <$> listOf (genTextCharacter `suchThat` (not . isReadOnly))
            )
        , (1, DT.show <$> (arbitrary :: Gen Int))
        , (1, DT.show <$> (genAnyFloat :: Gen Double))
        , (1, DT.show <$> nearBounds)
        , (1, longDigits)
        ]
  where
    -- Whether 'read' needs the character for a number the folds reject: a
    -- space, a parenthesis, the letter of a hex or octal prefix, or the
    -- first letter of Infinity or NaN.
    isReadOnly :: Char -> Bool
    isReadOnly character =
        isSpace character || character `elem` ("()xXoOIN" :: String)

    -- Within 3 of a bound of a type, on either side: the bound and the
    -- values next to it, where a range check off by one fails. A boundary,
    -- not a cap: the other branches reach every magnitude.
    nearBounds :: Gen Integer
    nearBounds = do
        bound <-
            elements
                [ toInteger (minBound :: Int)
                , toInteger (maxBound :: Int)
                , toInteger (minBound :: Int8)
                , toInteger (maxBound :: Int8)
                , toInteger (maxBound :: Word8)
                , toInteger (maxBound :: Word)
                , 0
                ]
        offset <- choose (-3, 3)
        pure (bound + offset)

    -- At least 15 digits, so a number nears or passes a block of 19, and up
    -- to 15 more than the size, so it may fill many blocks, after leading
    -- zeros as many as the size allows.
    longDigits :: Gen Text
    longDigits = do
        sign <- elements ["", "-"]
        zeros <- genTextOver "0"
        count <- sized (\size -> choose (15, 15 + size))
        digits <- vectorOf count (elements ['0' .. '9'])
        pure (sign <> zeros <> DT.pack digits)

-- | Integers of up to one digit more than the size, and small ones.
genWideInteger :: Gen Integer
genWideInteger =
    frequency
        [ (1, arbitrary)
        ,
            ( 2
            , sized (\size -> chooseInteger (negate (10 ^ size), 10 ^ size))
            )
        ]

-- | The magnitude of an integer.
naturalOf :: Integer -> Natural
naturalOf = fromInteger . abs

-- | A floating-point number: half the time any finite value of the type
-- ('genFiniteFloat'), so that 'show' prints both signs of exponent and
-- every magnitude is read, and otherwise QuickCheck's own, which favours
-- small values, integers and simple fractions.
genAnyFloat :: (Arbitrary number, RealFloat number) => Gen number
genAnyFloat = oneof [genFiniteFloat, arbitrary]

--------------------------------------------------------------------------------
-- Properties

-- | A claim about fold input, checked on its own split and on every split
-- of its text listed beside it, when there are at most the given number of
-- them ('forDrawnAndListedSplits'), each with the same more text after it.
-- On some split checked there must be 3 or more pieces, in at least 45% of
-- the tests, and an empty piece, in at least 40%; and every split must be
-- checked in at least 4%. The lowest rates measured over the fold
-- properties were 93%, 79% and 8%. A failing split is shown with the
-- tables the second argument gives for the input cut that way, each
-- labelled as that split's.
forFoldSplits
    :: (Testable claim)
    => Int
    -> (([Text], Text) -> [String])
    -> ([Text], Text)
    -> (([Text], Text) -> claim)
    -> Property
forFoldSplits mostSplits tablesOn (drawnPieces, more) claimOn =
    forDrawnAndListedSplits
        mostSplits
        drawnPieces
        [inThreeOrMorePieces 45, withAnEmptyPiece 40, everySplitChecked 4]
        ( \splitPieces ->
            foldr
                counterexample
                (property (claimOn (splitPieces, more)))
                (labelTables "on this split" (tablesOn (splitPieces, more)))
        )

-- | The first fold law, that chunking doesn't matter: having read a text in
-- pieces, a fold shows what it shows having read it whole. Checked on the
-- input's split and on every split listed beside it, up to the given number
-- of them ('forFoldSplits', each failure shown with the tables the second
-- argument gives), against the text's whole reading, made once.
prop_splitsShowAlike
    :: forall filling
     . (Eq filling, Show filling)
    => Int
    -> (([Text], Text) -> [String])
    -> FillingFold filling
    -> ([Text], Text)
    -> Property
prop_splitsShowAlike mostSplits tablesOn holeFold input@(DT.concat -> text, _) =
    forFoldSplits mostSplits tablesOn input $ \(splitPieces, _) ->
        observeFold (foldl foldMore holeFold splitPieces) === afterTextShown
  where
    -- What the fold shows having read the text whole, shared by every
    -- split.
    afterTextShown :: (Either Text filling, Maybe Text, Maybe (filling, Text))
    afterTextShown = observeFold (foldMore holeFold text)

-- | The fold laws: chunking doesn't matter, the empty text changes nothing,
-- a rejection is final, an end is final, a fold is never both rejected and
-- ended, and an ended fold's filling is what the text before its end makes.
-- Chunking is checked by 'prop_splitsShowAlike', with the first two
-- arguments. The other laws read the text whole, and are checked once.
prop_foldLaws
    :: forall filling
     . (Eq filling, Show filling)
    => Int
    -> (([Text], Text) -> [String])
    -> FillingFold filling
    -> ([Text], Text)
    -> Property
prop_foldLaws mostSplits tablesOn holeFold input@(DT.concat -> text, more) =
    prop_splitsShowAlike mostSplits tablesOn holeFold input
        .&&. observeFold (foldMore afterText "") === observeFold afterText
        .&&. counterexample "a rejection is final" rejectionIsFinal
        .&&. counterexample "an end is final" endIsFinal
        .&&. counterexample "rejected and ended" notBoth
        .&&. counterexample "where it ends" endsWhereItSays
  where
    -- The fold, having read the text whole, and the more text after it.
    afterText, afterMore :: FillingFold filling
    afterText = foldMore holeFold text
    afterMore = foldMore afterText more

    -- Whether a fold that has rejected the text stays rejected after the
    -- more text, with no filling.
    rejectionIsFinal :: Bool
    rejectionIsFinal = case fillingRejected afterText of
        Nothing -> True
        Just _ ->
            isLeft (fillingSoFar afterText)
                && isJust (fillingRejected afterMore)

    -- Whether a fold that has ended at the text stays ended after the
    -- more text, with the same value, handing the more text back too.
    endIsFinal :: Bool
    endIsFinal = case fillingEnded afterText of
        Nothing -> True
        Just (value, handedBack) ->
            fillingEnded afterMore == Just (value, handedBack <> more)
                && isNothing (fillingRejected afterMore)

    -- Whether the fold is not both rejected and ended at the text.
    notBoth :: Bool
    notBoth =
        isNothing (fillingRejected afterText)
            || isNothing (fillingEnded afterText)

    -- Whether an ended fold hands back a suffix of the text, and its
    -- value is the whole reading of the text before that suffix.
    endsWhereItSays :: Bool
    endsWhereItSays = case fillingEnded afterText of
        Nothing -> True
        Just (value, handedBack) ->
            handedBack `DT.isSuffixOf` text
                && runFold holeFold (DT.dropEnd (DT.length handedBack) text)
                    == Right value

-- | The fold laws for the tests' delimited fold, with the forbidden
-- characters, the delimiter and the fold input given.
prop_delimitedFoldLaws
    :: (ForbiddenCharacters, Text, ([Text], Text)) -> Property
prop_delimitedFoldLaws (forbidden, delimiterText, input) =
    checkCoverage
        . cover 17 (isJust (fillingEnded afterText)) "ended"
        . cover 21 (isJust (fillingRejected afterText)) "rejected"
        . cover
            10
            (maybe False (`DT.isInfixOf` delimiterText) rejection)
            "rejected with a character of the delimiter"
        . cover 14 (DT.null forbiddenText) "nothing forbidden"
        . cover 11 (DT.null delimiterText) "no delimiter"
        . cover
            30
            (DT.length delimiterText > 3)
            "a delimiter of more than 3 characters"
        . cover 35 (DT.length text > 9) "a text of more than 9 characters"
        . cover
            45
            (DT.any (`notElem` ("abz" :: String)) text)
            "a character other than a, b and z"
        . cover
            3
            (endsInDelimiterStart 1)
            "the text ends in a start of the delimiter"
        . cover
            2
            (endsInDelimiterStart 3)
            "the text ends in 3 or more characters that start the delimiter"
        . cover
            0.7
            (endsInDelimiterStart 21)
            "the text ends in more than 20 characters that start the delimiter"
        . cover
            12
            firstCharacterRecurs
            "the delimiter's first character recurs in it"
        $ prop_foldLaws fewerSplitsChecked (const []) holeFold input
  where
    -- The text the fold input cuts into pieces.
    text :: Text
    text = DT.concat (fst input)

    -- The fold under test.
    holeFold :: FillingFold Text
    holeFold = delimitedFold forbidden delimiterText

    -- The forbidden characters, as a text.
    forbiddenText :: Text
    forbiddenText = case forbidden of
        ForbiddenCharacters forbiddenCharacters -> forbiddenCharacters

    -- Why the fold rejects the text, if it does.
    rejection :: Maybe Text
    rejection = fillingRejected afterText

    -- Whether the fold hasn't ended, and the text ends in at least the
    -- given number of characters that are a proper start of the
    -- delimiter, which the fold holds back.
    endsInDelimiterStart :: Int -> Bool
    endsInDelimiterStart fewest =
        isNothing (fillingEnded afterText)
            && any
                ( \suffixLength ->
                    DT.takeEnd suffixLength text `DT.isPrefixOf` delimiterText
                )
                [ fewest
                .. min (DT.length delimiterText - 1) (DT.length text)
                ]

    -- Whether the delimiter's first character occurs again in it.
    firstCharacterRecurs :: Bool
    firstCharacterRecurs = case DT.uncons delimiterText of
        Just (firstCharacter, laterCharacters) ->
            DT.elem firstCharacter laterCharacters
        Nothing -> False

    -- The fold, having read the text.
    afterText :: FillingFold Text
    afterText = foldMore holeFold text

-- | The fold laws for the tests' prefix fold, with its test of prefixes
-- and the fold input given.
prop_prefixFoldLaws
    :: (RandomFunction Text PrefixEnd, ([Text], Text)) -> Property
prop_prefixFoldLaws (prefixTest, input@(DT.concat -> text, _)) =
    checkCoverage
        . cover 38 (isJust (fillingEnded afterText)) "ended"
        . cover
            1.5
            (fmap snd (fillingEnded afterText) == Just "")
            "ended handing back nothing"
        . cover 5 (isJust (fillingEnded holeFold)) "ended before reading"
        $ prop_foldLaws
            fewerSplitsChecked
            (\splitInput -> prefixCaseTables (prefixTest, splitInput))
            holeFold
            input
  where
    -- The fold under test.
    holeFold :: FillingFold Text
    holeFold = prefixFoldOf prefixTest

    -- The fold, having read the text.
    afterText :: FillingFold Text
    afterText = foldMore holeFold text

-- | The fold laws for 'validateFold', with a random check, over a lawful
-- fold of each family the tests build (@lem:folds-lawful@ in the
-- metatheory). Fillings and checked values are texts, which stand for any
-- countable types: one-to-one maps over the fillings commute with
-- 'validateFold' (@lem:fold-map-commutes@), and keep and reflect the laws
-- (@lem:fold-map@).
prop_validateFoldLaws
    :: ( LawfulSource
       , RandomFunction Text (Either Text Text)
       , ([Text], Text)
       )
    -> Property
prop_validateFoldLaws (source, checkFunction, input@(DT.concat -> text, more)) =
    checkCoverage
        . cover 15 (family == RandomFamily) "a random lawful fold"
        . cover 16 (family == DelimitedFamily) "a delimited fold"
        . cover 16 (family == MachineFamily) "a machine's fold"
        . cover 21 (isJust (fillingEnded innerAfterText)) "ended"
        . cover 11 checkRejectsEnd "the check rejects an ended filling"
        . cover
            2.6
            checkAcceptsWhole
            "the check accepts the whole reading of a rejected end"
        . cover
            5.4
            readingMovesAfterEnd
            "ended, with a whole reading that changes as more text is read"
        . cover
            4.2
            checkRejectsReadingOn
            "the check rejects the whole reading of a fold that reads on"
        . cover 16 innerRejected "rejected by its fold"
        . cover 34 (DT.length text > 9) "a text of more than 9 characters"
        . cover
            45
            (DT.any (`notElem` ("abxz," :: String)) text)
            "a character other than a, b, x, z and a comma"
        $ prop_foldLaws
            fewerSplitsChecked
            ( \splitInput ->
                validateCaseTables (source, checkFunction, splitInput)
            )
            (validateFold check innerFold)
            input
  where
    -- The fold the check is put on.
    innerFold :: FillingFold Text
    innerFold = foldOfSource source

    -- The check.
    check :: Text -> Either Text Text
    check = applyRandom checkFunction

    -- The inner fold, having read the text, and then the text after it.
    innerAfterText, innerAfterMore :: FillingFold Text
    innerAfterText = foldMore innerFold text
    innerAfterMore = foldMore innerAfterText more

    -- Whether the inner fold has rejected the text.
    innerRejected :: Bool
    innerRejected = isJust (fillingRejected innerAfterText)

    -- Whether the inner fold has ended with a filling the check rejects.
    checkRejectsEnd :: Bool
    checkRejectsEnd =
        maybe False (isLeft . check . fst) (fillingEnded innerAfterText)

    -- Whether the check rejects the ended filling but accepts the inner
    -- whole reading: there, that reading can't be the rejected fold's.
    checkAcceptsWhole :: Bool
    checkAcceptsWhole =
        checkRejectsEnd && isRight (fillingSoFar innerAfterText >>= check)

    -- Whether the inner fold has ended, and its whole reading changes as
    -- it reads the text after: there, a reading kept from the end would
    -- depend on where the input was cut.
    readingMovesAfterEnd :: Bool
    readingMovesAfterEnd =
        isJust (fillingEnded innerAfterText)
            && fillingSoFar innerAfterText /= fillingSoFar innerAfterMore

    -- Whether the inner fold has neither rejected nor ended, and its whole
    -- reading is a filling the check rejects.
    checkRejectsReadingOn :: Bool
    checkRejectsReadingOn =
        not (fillingStopped innerAfterText)
            && either
                (const False)
                (isLeft . check)
                (fillingSoFar innerAfterText)

    -- The family the fold is from.
    family :: SourceFamily
    family = sourceFamily source

-- | The fold laws for 'pairFold', with a random separator, over two lawful
-- folds of the families the tests build (@lem:folds-lawful@ in the
-- metatheory). Fillings are texts, which stand for any countable types:
-- one-to-one maps over the parts commute with 'pairFold'
-- (@lem:fold-map-commutes@), and keep and reflect the laws
-- (@lem:fold-map@).
prop_pairFoldLaws
    :: ((Char, LawfulSource, LawfulSource), ([Text], Text))
    -> Property
prop_pairFoldLaws ((separator, firstSource, secondSource), input) =
    checkCoverage
        . cover 16 (firstFamily == RandomFamily) "a random lawful first part"
        . cover 17 (firstFamily == DelimitedFamily) "a delimited first part"
        . cover 14 (firstFamily == MachineFamily) "a machine's first part"
        . cover
            16
            (sourceFamily secondSource == RandomFamily)
            "a random lawful second part"
        . cover
            16
            (sourceFamily secondSource == DelimitedFamily)
            "a delimited second part"
        . cover
            15
            (sourceFamily secondSource == MachineFamily)
            "a machine's second part"
        . cover 4 (isJust (fillingEnded pairAfterText)) "ended"
        . cover 37 (isJust (fillingRejected pairAfterText)) "rejected"
        . cover
            7
            (not (fillingStopped pairAfterText))
            "reading on"
        . cover 39 (DT.elem separator text) "a separator in the text"
        . cover
            5.3
            endsBeforeSeparatorWithFilling
            "the first part ends before the separator, with a whole reading \
            \that is a filling"
        . cover
            14
            endsEarlyWithOtherReading
            "the first part ends early, with a whole reading other than its \
            \value"
        . cover 38 (DT.length text > 9) "a text of more than 9 characters"
        . cover
            46
            (DT.any (`notElem` (separator : "abz")) text)
            "a character other than the separator, a, b and z"
        $ prop_foldLaws
            mostSplitsChecked
            ( \splitInput ->
                pairCaseTables
                    ((separator, firstSource, secondSource), splitInput)
            )
            pairOfSources
            input
  where
    -- The text the fold input cuts into pieces.
    text :: Text
    text = DT.concat (fst input)

    -- The fold under test.
    pairOfSources :: FillingFold (Text, Text)
    pairOfSources =
        pairFold separator firstPartFold (foldOfSource secondSource)

    -- The first part's fold.
    firstPartFold :: FillingFold Text
    firstPartFold = foldOfSource firstSource

    -- The pair, having read the text.
    pairAfterText :: FillingFold (Text, Text)
    pairAfterText = foldMore pairOfSources text

    -- The first part's fold, having read the text before the first
    -- separator.
    firstAfterPart :: FillingFold Text
    firstAfterPart =
        foldMore firstPartFold (DT.takeWhile (/= separator) text)

    -- The first part's end, if it has ended before its text's end.
    earlyEnd :: Maybe (Text, Text)
    earlyEnd = case fillingEnded firstAfterPart of
        Just partEnd@(_, handedBack) | not (DT.null handedBack) -> Just partEnd
        _ -> Nothing

    -- Whether the first part has ended early, a separator follows, and the
    -- first part's whole reading is a filling: there, only a check for the
    -- early end keeps the pair from going on with that reading.
    endsBeforeSeparatorWithFilling :: Bool
    endsBeforeSeparatorWithFilling =
        DT.elem separator text
            && isJust earlyEnd
            && isRight (fillingSoFar firstAfterPart)

    -- Whether the first part has ended early with a whole reading other
    -- than its value: there, a reason kept from the end would depend on
    -- where the input was cut.
    endsEarlyWithOtherReading :: Bool
    endsEarlyWithOtherReading =
        maybe False ((fillingSoFar firstAfterPart /=) . Right . fst) earlyEnd

    -- The family the first part's fold is from.
    firstFamily :: SourceFamily
    firstFamily = sourceFamily firstSource

-- | The fold laws for 'listFold', with a random separator, over a lawful
-- fold of each family the tests build (@lem:list-fold-lawful@ in the
-- metatheory). Items are texts, which stand for any countable type:
-- one-to-one maps over the items commute with 'listFold'
-- (@lem:fold-map-commutes@), and keep and reflect the laws
-- (@lem:fold-map@).
prop_listFoldLaws :: ((Char, LawfulSource), ([Text], Text)) -> Property
prop_listFoldLaws ((separator, source), input@(DT.concat -> text, _)) =
    checkCoverage
        . cover 16 (family == RandomFamily) "a random lawful fold"
        . cover 17 (family == DelimitedFamily) "a delimited fold"
        . cover 14 (family == MachineFamily) "a machine's fold"
        . cover 23 (isJust (fillingEnded listAfterText)) "ended"
        . cover 16 (isJust (fillingRejected listAfterText)) "rejected"
        . cover
            8
            (not (fillingStopped listAfterText))
            "reading on"
        . cover 47 (DT.elem separator text) "more than one item"
        . cover
            12
            itemEndsWithOtherReading
            "an item ends early, with a whole reading other than its value"
        . cover
            0.85
            (rejectionMoves (> 0))
            "an item after a separator is rejected, and what it shows \
            \changes after its rejection"
        . cover
            1.5
            (rejectionMoves (== 0))
            "the first item is rejected, and what it shows changes after its \
            \rejection"
        . cover 43 (DT.length text > 9) "a text of more than 9 characters"
        . cover
            46
            (DT.any (`notElem` (separator : "abz")) text)
            "a character other than the separator, a, b and z"
        $ prop_foldLaws
            fewerSplitsChecked
            (\splitInput -> listCaseTables ((separator, source), splitInput))
            listOfSource
            input
  where
    -- The fold each item is read by.
    itemFold :: FillingFold Text
    itemFold = foldOfSource source

    -- The fold under test.
    listOfSource :: FillingFold [Text]
    listOfSource = listFold separator itemFold

    -- The list, having read the text.
    listAfterText :: FillingFold [Text]
    listAfterText = foldMore listOfSource text

    -- The item at which the list stops inside the text, if any: its
    -- position, its text, and its fold having read that text, rejected or
    -- ended before the text's end. Items before it are fillings at their
    -- separators.
    stoppingItem :: Maybe (Int, Text, FillingFold Text)
    stoppingItem = go 0 (DT.splitOn (DT.singleton separator) text)
      where
        -- The first stopping item from the given position on.
        go :: Int -> [Text] -> Maybe (Int, Text, FillingFold Text)
        go _ [] = Nothing
        go position (itemText : laterItems)
            | isStopped itemAfter = Just (position, itemText, itemAfter)
            | null laterItems || isLeft (fillingAtSeparator itemAfter) =
                Nothing
            | otherwise = go (position + 1) laterItems
          where
            -- The item's fold, having read the item's text.
            itemAfter :: FillingFold Text
            itemAfter = foldMore itemFold itemText

    -- Whether an item's fold has rejected, or ended before its text's end.
    isStopped :: FillingFold Text -> Bool
    isStopped itemAfter =
        isJust (fillingRejected itemAfter)
            || maybe False (not . DT.null . snd) (fillingEnded itemAfter)

    -- What an item makes when a separator follows it: the value it ended
    -- with there, or else its whole reading.
    fillingAtSeparator :: FillingFold Text -> Either Text Text
    fillingAtSeparator itemAfter = case fillingEnded itemAfter of
        Just (value, handedBack) | DT.null handedBack -> Right value
        _ -> fillingSoFar itemAfter

    -- Whether the stopping item has ended with a whole reading other than
    -- its value: there, a reading kept from the end would depend on where
    -- the input was cut.
    itemEndsWithOtherReading :: Bool
    itemEndsWithOtherReading = case stoppingItem of
        Just (_, _, itemAfter)
            | Just (value, _) <- fillingEnded itemAfter ->
                fillingSoFar itemAfter /= Right value
        _ -> False

    -- Whether the stopping item, at a position the test accepts, is
    -- rejected, and what it shows (its whole reading and its reason) at the
    -- end of its text differs from what it showed when it first rejected:
    -- there, what the list shows kept from the rejection would depend on
    -- where the input was cut. O(n) item folds for an item of n
    -- characters.
    rejectionMoves :: (Int -> Bool) -> Bool
    rejectionMoves positionTest = case stoppingItem of
        Just (position, itemText, itemAfter)
            | positionTest position
            , isJust (fillingRejected itemAfter)
            , Just firstRejected <-
                find
                    (isJust . fillingRejected)
                    (map (foldMore itemFold) (DT.inits itemText)) ->
                rejectedOutputs firstRejected /= rejectedOutputs itemAfter
        _ -> False

    -- What a rejected item's fold shows: its whole reading and its reason.
    rejectedOutputs :: FillingFold Text -> (Either Text Text, Maybe Text)
    rejectedOutputs itemAfter =
        (fillingSoFar itemAfter, fillingRejected itemAfter)

    -- The family the item fold is from.
    family :: SourceFamily
    family = sourceFamily source

-- | The fold laws for a random lawful fold. The covers reach what a
-- lawful fold may do beyond the other families: end with a whole reading
-- other than its value, end before a longer prefix with a filling, change
-- its reason once rejected, and stop late.
prop_lawfulFoldLaws :: (RandomLawfulFold, ([Text], Text)) -> Property
prop_lawfulFoldLaws (lawfulFold, input@(DT.concat -> text, _)) =
    checkCoverage
        . cover 18 (isJust endedNow) "ended"
        . cover 23 (isJust rejectedNow) "rejected"
        . cover 7.5 (isNothing endedNow && isNothing rejectedNow) "neither"
        . cover
            18
            endsWithOtherReading
            "ended with a whole reading other than its value"
        . cover
            7.5
            endsBeforeLongerFilling
            "ended before a longer prefix with a filling"
        . cover 2.2 reasonChanges "rejected with a reason other than the first"
        . cover 0.18 stopsLate "more than 20 characters read before the stop"
        $ prop_foldLaws
            fewerSplitsChecked
            (\splitInput -> lawfulFoldCaseTables (lawfulFold, splitInput))
            holeFold
            input
  where
    -- The fold under test.
    holeFold :: FillingFold Text
    holeFold = lawfulFoldOf lawfulFold

    -- What the fold shows having read the text.
    soFarNow :: Either Text Text
    rejectedNow :: Maybe Text
    endedNow :: Maybe (Text, Text)
    (soFarNow, rejectedNow, endedNow) = observeFold (foldMore holeFold text)

    -- What the fold shows after each prefix of the text, shortest first.
    prefixOutputs
        :: [(Text, (Either Text Text, Maybe Text, Maybe (Text, Text)))]
    prefixOutputs =
        [ (prefix, observeFold (foldMore holeFold prefix))
        | prefix <- DT.inits text
        ]

    -- The shortest prefix after which the fold has rejected or ended, with
    -- what it shows there.
    firstStop
        :: Maybe (Text, (Either Text Text, Maybe Text, Maybe (Text, Text)))
    firstStop =
        find
            (\(_, (_, rejected, ended)) -> isJust rejected || isJust ended)
            prefixOutputs

    -- Whether the fold has ended, and its whole reading isn't its value.
    endsWithOtherReading :: Bool
    endsWithOtherReading =
        maybe False ((soFarNow /=) . Right . fst) endedNow

    -- Whether the fold ended before a longer prefix, up to the one where
    -- it ended, whose reading is a filling.
    endsBeforeLongerFilling :: Bool
    endsBeforeLongerFilling = case firstStop of
        Just (stopPrefix, (_, _, Just (_, handedBack))) ->
            or
                [ isRight soFar
                | (prefix, (soFar, _, _)) <- prefixOutputs
                , DT.length prefix > DT.length stopPrefix - DT.length handedBack
                , DT.length prefix <= DT.length stopPrefix
                ]
        _ -> False

    -- Whether the fold is rejected with a reason other than the one it
    -- first rejected with.
    reasonChanges :: Bool
    reasonChanges = case firstStop of
        Just (_, (_, Just firstReason, _)) -> rejectedNow /= Just firstReason
        _ -> False

    -- Whether the fold read more than 20 characters before it stopped.
    stopsLate :: Bool
    stopsLate = maybe False ((> 20) . DT.length . fst) firstStop

-- | A lawful fold shows, after a text, what the random lawful fold read off
-- it shows: the one whose reading is the fold's reading of each text, and
-- whose stop is 'stopOfFold' (@lem:text-read-folds@ in the metatheory).
prop_lawfulFoldReadOff :: (LawfulSource, ([Text], Text)) -> Property
prop_lawfulFoldReadOff (source, (DT.concat -> text, _)) =
    checkCoverage
        . cover 15 (family == RandomFamily) "a random lawful fold"
        . cover 15 (family == DelimitedFamily) "a delimited fold"
        . cover 16 (family == MachineFamily) "a machine's fold"
        . cover 21 (isJust endedNow) "ended"
        . cover 15 (isJust rejectedNow) "rejected"
        . cover 10 (isNothing endedNow && isNothing rejectedNow) "neither"
        $ textReadOutputs
            EveryLawfulFold
            (runFold holeFold)
            (stopOfFold holeFold)
            text
            === outputsNow
  where
    -- The fold the stop is read off.
    holeFold :: FillingFold Text
    holeFold = foldOfSource source

    -- What the fold shows having read the text.
    outputsNow :: (Either Text Text, Maybe Text, Maybe (Text, Text))
    outputsNow = observeFold (foldMore holeFold text)

    -- Whether the fold has rejected, and whether it has ended.
    rejectedNow :: Maybe Text
    endedNow :: Maybe (Text, Text)
    (_, rejectedNow, endedNow) = outputsNow

    -- The family the fold is from.
    family :: SourceFamily
    family = sourceFamily source

-- | Keeping its fillings (@def:keeps-fillings@ in the metatheory), at the
-- text and the more text after it: if the fold's whole reading of the
-- text is a filling, then having read the text and the more text whole,
-- it hasn't rejected, and if it has ended, it hands back only some of the
-- more text, so it ends at the text or later. Both are read whole, as the
-- definition reads them, so that the property says the same of a fold
-- whose outputs depend on how its text was cut; for a lawful fold, the
-- first fold law makes the cut make no difference.
prop_keepsFillings
    :: forall filling. FillingFold filling -> ([Text], Text) -> Property
prop_keepsFillings holeFold (DT.concat -> text, more) =
    counterexample
        "rejected after a filling"
        (not showsFilling || isNothing (fillingRejected afterMore))
        .&&. counterexample
            "ended before a filling's text"
            (not showsFilling || endsAfterText)
  where
    -- The fold, having read the text whole, and the text and the more text
    -- whole.
    afterText, afterMore :: FillingFold filling
    afterText = foldMore holeFold text
    afterMore = foldMore holeFold (text <> more)

    -- Whether the whole reading of the text is a filling.
    showsFilling :: Bool
    showsFilling = isRight (fillingSoFar afterText)

    -- Whether the fold, if it has ended, hands back only a suffix of the
    -- more text.
    endsAfterText :: Bool
    endsAfterText =
        maybe
            True
            ((`DT.isSuffixOf` more) . snd)
            (fillingEnded afterMore)

-- | 'prop_keepsFillings', with a cover of the case where it says
-- something: a filling at the text, in at least the given percentage of
-- tests.
prop_keepsFillingsCovered
    :: Double -> FillingFold filling -> ([Text], Text) -> Property
prop_keepsFillingsCovered minimumPercent holeFold input =
    fillingAtTextCover minimumPercent holeFold input $
        prop_keepsFillings holeFold input

-- | A cover of the case where a promise about fillings says something: a
-- filling at the text, in at least the given percentage of tests.
fillingAtTextCover
    :: Double
    -> FillingFold filling
    -> ([Text], Text)
    -> Property
    -> Property
fillingAtTextCover minimumPercent holeFold (DT.concat -> text, _) =
    cover
        minimumPercent
        (isRight (runFold holeFold text))
        "the whole reading of the text is a filling"

-- | Holding its fillings, past keeping them (@def:holds-fillings@ in the
-- metatheory), at the text and the more text after it, both read whole:
-- if the fold's whole reading of the text is a filling, then having read
-- the text and the more text, it has ended or shows a filling. Both are
-- read whole, as the definition reads them, as in 'prop_keepsFillings'.
prop_holdsFillings :: FillingFold filling -> ([Text], Text) -> Property
prop_holdsFillings holeFold input =
    counterexample
        "a filling, then neither a filling nor an end"
        (not (dropsFilling holeFold input))

-- | Whether the fold drops a filling, at the text and the more text after
-- it, both read whole: its whole reading of the text is a filling, and
-- having read the more text too, it has not ended and shows a reason. A
-- fold holds its fillings (@def:holds-fillings@ in the metatheory), past
-- keeping them, when it drops none.
dropsFilling :: FillingFold filling -> ([Text], Text) -> Bool
dropsFilling holeFold (DT.concat -> text, more) =
    case fillingThenReason holeFold text (text <> more) of
        (Right _, Left _, Nothing) -> True
        _ -> False

-- | 'prop_holdsFillings', with a cover of the case where it says
-- something: a filling at the text, in at least the given percentage of
-- tests.
prop_holdsFillingsCovered
    :: Double -> FillingFold filling -> ([Text], Text) -> Property
prop_holdsFillingsCovered minimumPercent holeFold input =
    fillingAtTextCover minimumPercent holeFold input $
        prop_holdsFillings holeFold input

-- | A cover of the case where holding its fillings says more than keeping
-- them, in at least the given percentage of tests: a filling at the text,
-- and the fold neither rejected nor ended after the more text, where it
-- must show a filling.
readsOnAfterFillingCover
    :: forall filling
     . Double
    -> FillingFold filling
    -> ([Text], Text)
    -> Property
    -> Property
readsOnAfterFillingCover minimumPercent holeFold (DT.concat -> text, more) =
    cover
        minimumPercent
        (isRight (runFold holeFold text) && not (fillingStopped afterMore))
        "a filling, then reading on after the more text"
  where
    -- The fold, having read the text and the more text.
    afterMore :: FillingFold filling
    afterMore = foldMore holeFold (text <> more)

-- | A cover of the case where keeping its fillings constrains a fold that
-- can stop, in at least the given percentage of tests: a filling at the
-- text, and the fold stopped after the more text, where it must not have
-- rejected or ended before the text.
stoppedAfterFillingCover
    :: forall filling
     . Double
    -> FillingFold filling
    -> ([Text], Text)
    -> Property
    -> Property
stoppedAfterFillingCover minimumPercent holeFold (DT.concat -> text, more) =
    cover
        minimumPercent
        (showsFilling && stoppedAfterMore)
        "a filling, then stopped after the more text"
  where
    -- Whether the whole reading of the text is a filling.
    showsFilling :: Bool
    showsFilling = isRight (runFold holeFold text)

    -- Whether the fold has rejected or ended, having read the text and the
    -- more text.
    stoppedAfterMore :: Bool
    stoppedAfterMore = fillingStopped afterMore

    -- The fold, having read the text and the more text.
    afterMore :: FillingFold filling
    afterMore = foldMore holeFold (text <> more)

-- | The covers of the keeping families, as 'genKeepingSource' draws them.
keepingFamilyCovers :: KeepingSource -> Property -> Property
keepingFamilyCovers source =
    cover 12 (family == KeepingRandomFamily) "a random fold by the text read"
        . cover 12 (family == KeepingMachineFamily) "a machine's fold"
        . cover
            12
            (family == KeepingGrowingFamily)
            "a machine's fold whose reason grows"
        . cover 12 (family == KeepingAlternativeFamily) "two as alternatives"
  where
    -- The family the fold is from.
    family :: KeepingFamily
    family = keepingFamily source

-- | Covers for the two kinds of source 'genLawfulOrRandom' draws, for the
-- fold on the named side.
lawfulOrRandomCovers
    :: String -> Either lawfulSource RandomFold -> Property -> Property
lawfulOrRandomCovers side source =
    cover 25 (isLeft source) (side <> ": a lawful fold")
        . cover 25 (isRight source) (side <> ": a fold by the text read")

-- | Whether a fold has rejected after the text with a reason other than
-- the one it first rejected with, at the shortest prefix of the text after
-- which it has rejected. O(n) folds of the prefixes, for n characters.
reasonMoved :: FillingFold filling -> Text -> Bool
reasonMoved holeFold text = case fillingRejected (foldMore holeFold text) of
    Nothing -> False
    Just reasonNow -> firstReason /= Just reasonNow
  where
    -- The reason after the shortest prefix after which the fold has
    -- rejected.
    firstReason :: Maybe Text
    firstReason =
        listToMaybe
            [ reason
            | prefix <- DT.inits text
            , Just reason <- [fillingRejected (foldMore holeFold prefix)]
            ]

-- | A fold of each family that keeps its fillings keeps them, and is
-- lawful (@lem:keeping-text-read-folds@ in the metatheory).
prop_keepingFoldLaws :: (KeepingSource, ([Text], Text)) -> Property
prop_keepingFoldLaws (source, input@(DT.concat -> text, _)) =
    checkCoverage
        . keepingFamilyCovers source
        . cover 30 (isJust (fillingEnded afterText)) "ended"
        . cover 4 (isJust (fillingRejected afterText)) "rejected"
        . cover
            15
            (not (fillingStopped afterText))
            "reading on"
        . cover
            11
            (isRight (fillingSoFar afterText))
            "the whole reading of the text is a filling"
        . cover
            4.8
            rejectionMadeEnd
            "a rejection of the drawn fold, here an end"
        . cover
            18
            fillingMadeReason
            "a filling of the drawn fold past its end, here a reason"
        . cover 33 (DT.length text > 9) "a text of more than 9 characters"
        $ prop_keepsFillings holeFold input
            .&&. prop_foldLaws
                fewerSplitsChecked
                (\splitInput -> keepingSourceCaseTables (source, splitInput))
                holeFold
                input
  where
    -- The fold under test, and the fold it is adjusted from.
    holeFold, drawnFold :: FillingFold Text
    holeFold = foldOfKeeping source
    drawnFold = drawnFoldOf source

    -- Both, having read the text.
    afterText, drawnAfterText :: FillingFold Text
    afterText = foldMore holeFold text
    drawnAfterText = foldMore drawnFold text

    -- Whether the drawn fold rejects where the fold under test ends:
    -- there, a filling came before the rejection.
    rejectionMadeEnd :: Bool
    rejectionMadeEnd =
        isJust (fillingRejected drawnAfterText)
            && isJust (fillingEnded afterText)

    -- Whether the drawn fold's whole reading is a filling where the fold
    -- under test has ended past its text and shows a reason.
    fillingMadeReason :: Bool
    fillingMadeReason =
        isRight (fillingSoFar drawnAfterText)
            && isLeft (fillingSoFar afterText)
            && maybe
                False
                (not . DT.null . snd)
                (fillingEnded afterText)

-- | A lawful fold that keeps its fillings shows, after a text, what the
-- fold by the text read that keeps its fillings, read off it, shows: the
-- one whose reading is the fold's reading of each text, and whose stop
-- is 'stopOfFold' (@lem:keeping-text-read-folds@ in the metatheory).
prop_keepingFoldReadOff :: (KeepingSource, ([Text], Text)) -> Property
prop_keepingFoldReadOff (source, (DT.concat -> text, _)) =
    checkCoverage
        . keepingFamilyCovers source
        . cover 30 (isJust endedNow) "ended"
        . cover 4 (isJust rejectedNow) "rejected"
        . cover 15 (isNothing endedNow && isNothing rejectedNow) "neither"
        . cover
            1.4
            ( keepingFamily source /= KeepingRandomFamily
                && reasonMoved holeFold text
            )
            "rejected by a fold other than a random one, with a reason \
            \other than its first"
        $ textReadOutputs
            FillingsKept
            (runFold holeFold)
            (stopOfFold holeFold)
            text
            === outputsNow
  where
    -- The fold the stop is read off.
    holeFold :: FillingFold Text
    holeFold = foldOfKeeping source

    -- What the fold shows having read the text.
    outputsNow :: (Either Text Text, Maybe Text, Maybe (Text, Text))
    outputsNow = observeFold (foldMore holeFold text)

    -- Whether the fold has rejected, and whether it has ended.
    rejectedNow :: Maybe Text
    endedNow :: Maybe (Text, Text)
    (_, rejectedNow, endedNow) = outputsNow

-- | The covers of the holding families, as 'genHoldingSource' draws them.
holdingFamilyCovers :: HoldingSource -> Property -> Property
holdingFamilyCovers source =
    cover 15 (family == HoldingRandomFamily) "a random fold by the text read"
        . cover 15 (family == HoldingMachineFamily) "a machine's fold"
        . cover
            15
            (family == HoldingGrowingFamily)
            "a machine's fold whose reason grows"
  where
    -- The family the fold is from.
    family :: HoldingFamily
    family = holdingFamily source

-- | A fold of each family that holds its fillings holds them, keeps them,
-- and is lawful (@lem:holding-text-read-folds@ in the metatheory).
prop_holdingFoldLaws :: (HoldingSource, ([Text], Text)) -> Property
prop_holdingFoldLaws (source, input@(DT.concat -> text, _)) =
    checkCoverage
        . holdingFamilyCovers source
        . cover 37 (isJust (fillingEnded afterText)) "ended"
        . cover 6 (isJust (fillingRejected afterText)) "rejected"
        . cover
            7
            (not (fillingStopped afterText))
            "reading on"
        . readsOnAfterFillingCover 2 holeFold input
        . cover
            0.6
            reasonMadeFilling
            "a reason of the kept fold, here a filling"
        . cover 1.7 endsLater "an end later than the kept fold's"
        . cover 33 (DT.length text > 9) "a text of more than 9 characters"
        $ prop_holdsFillingsCovered 6 holeFold input
            .&&. prop_keepsFillings holeFold input
            .&&. prop_foldLaws
                fewerSplitsChecked
                (\splitInput -> holdingSourceCaseTables (source, splitInput))
                holeFold
                input
  where
    -- The fold under test, and the fold it is adjusted from.
    holeFold, keptFold :: FillingFold Text
    holeFold = foldOfHolding source
    keptFold = keptFoldOf source

    -- Both, having read the text.
    afterText, keptAfterText :: FillingFold Text
    afterText = foldMore holeFold text
    keptAfterText = foldMore keptFold text

    -- Whether the kept fold shows a reason where the fold under test shows
    -- a filling: the change the holding fold makes.
    reasonMadeFilling :: Bool
    reasonMadeFilling =
        isLeft (fillingSoFar keptAfterText) && isRight (fillingSoFar afterText)

    -- Whether both have ended, the fold under test handing back less.
    endsLater :: Bool
    endsLater = case (fillingEnded afterText, fillingEnded keptAfterText) of
        (Just (_, handedBack), Just (_, keptHandedBack)) ->
            DT.length handedBack < DT.length keptHandedBack
        _ -> False

-- | A lawful fold that holds its fillings shows, after a text, what the
-- fold by the text read that holds its fillings, read off it, shows: the
-- one whose reading is the fold's reading of each text, and whose stop is
-- 'stopOfFold' (@lem:holding-text-read-folds@ in the metatheory).
prop_holdingFoldReadOff :: (HoldingSource, ([Text], Text)) -> Property
prop_holdingFoldReadOff (source, (DT.concat -> text, _)) =
    checkCoverage
        . holdingFamilyCovers source
        . cover 37 (isJust endedNow) "ended"
        . cover 6 (isJust rejectedNow) "rejected"
        . cover 7 (isNothing endedNow && isNothing rejectedNow) "neither"
        . cover
            2
            ( holdingFamily source /= HoldingRandomFamily
                && reasonMoved holeFold text
            )
            "rejected by a fold other than a random one, with a reason \
            \other than its first"
        $ textReadOutputs
            FillingsHeld
            (runFold holeFold)
            (stopOfFold holeFold)
            text
            === outputsNow
  where
    -- The fold the stop is read off.
    holeFold :: FillingFold Text
    holeFold = foldOfHolding source

    -- What the fold shows having read the text.
    outputsNow :: (Either Text Text, Maybe Text, Maybe (Text, Text))
    outputsNow = observeFold (foldMore holeFold text)

    -- Whether the fold has rejected, and whether it has ended.
    rejectedNow :: Maybe Text
    endedNow :: Maybe (Text, Text)
    (_, rejectedNow, endedNow) = outputsNow

-- | 'pairFold' keeps its fillings when its second fold does, whatever its
-- first fold (@lem:library-folds-keep@ in the metatheory).
prop_pairKeepsFillings
    :: ( (Char, AnyFoldSource, Either KeepingSource RandomFold)
       , ([Text], Text)
       )
    -> Property
prop_pairKeepsFillings =
    pairFillingsProperty foldOfAnyKeeping $ \pairOfSources input ->
        stoppedAfterFillingCover 13 pairOfSources input $
            prop_keepsFillingsCovered 20 pairOfSources input

-- | 'pairFold' holds its fillings when its second fold does, whatever its
-- first fold (@lem:library-folds-hold@ in the metatheory). Holding includes
-- keeping, so both are checked.
prop_pairHoldsFillings
    :: ( (Char, AnyFoldSource, Either HoldingSource RandomFold)
       , ([Text], Text)
       )
    -> Property
prop_pairHoldsFillings pairCase@((separator, _, _), _) =
    pairFillingsProperty foldOfAnyHolding holdsCovered pairCase
  where
    -- Holding and keeping, with the covers of the cases where holding says
    -- more than keeping.
    holdsCovered :: FillingFold (Text, Text) -> ([Text], Text) -> Property
    holdsCovered pairOfSources input@(DT.concat -> text, more) =
        readsOnAfterFillingCover 14 pairOfSources input
            . cover
                11
                ( DT.elem separator more
                    && isRight (runFold pairOfSources text)
                    && not
                        (fillingStopped (foldMore pairOfSources (text <> more)))
                )
                "a filling, then reading on after more text with a separator"
            $ prop_holdsFillingsCovered 16 pairOfSources input
                .&&. prop_keepsFillings pairOfSources input

-- | A promise about the fillings of a pair, whatever its first fold, given
-- the fold of the second source and the promise's own check, with its
-- covers, at the pair and the fold input.
pairFillingsProperty
    :: forall lawfulSource
     . (Either lawfulSource RandomFold -> FillingFold Text)
    -> (FillingFold (Text, Text) -> ([Text], Text) -> Property)
    -> ( (Char, AnyFoldSource, Either lawfulSource RandomFold)
       , ([Text], Text)
       )
    -> Property
pairFillingsProperty
    foldOfSecond
    promiseCovered
    (caseSources@(separator, firstSource, secondSource), input) =
        checkCoverage
            . anyFamilyCovers "first" firstSource
            . lawfulOrRandomCovers "second" secondSource
            . cover 38 (DT.elem separator text) "a separator in the text"
            . cover
                11
                (anyFoldFamily firstSource /= AnyLawfulFamily && showsFilling)
                "first: a fold that need not be lawful, and a filling at the \
                \text"
            $ promiseCovered pairOfSources input
      where
        -- The text the fold input cuts into pieces.
        text :: Text
        text = DT.concat (fst input)

        -- The pair of the two parts' folds.
        pairOfSources :: FillingFold (Text, Text)
        pairOfSources = pairFoldOf foldOfSecond caseSources

        -- Whether the pair's whole reading of the text is a filling.
        showsFilling :: Bool
        showsFilling = isRight (runFold pairOfSources text)

-- | 'listFold' keeps its fillings when its item fold is lawful and holds
-- them, for any separator (@lem:list-fold-keeps@ in the metatheory). The
-- lemma asks less of the item fold: that it keeps its fillings, and shows
-- one until it ends on texts without the separator only. The folds drawn
-- here are enough: the list reads an item on past a separator only once the
-- item has stopped before it, so for each fold the lemma allows, some lawful
-- fold that holds its fillings on every text makes a list that shows the
-- same.
prop_listKeepsFillings
    :: ((Char, HoldingSource), ([Text], Text)) -> Property
prop_listKeepsFillings ((separator, source), input@(DT.concat -> text, more)) =
    checkCoverage
        . holdingFamilyCovers source
        . cover 45 (DT.elem separator text) "a separator in the text"
        . cover
            3.5
            (showsFilling && readsOnToSeparator)
            "a filling, then the last item reads on to a separator"
        . cover
            0.4
            (showsFilling && endedBeforeRejected)
            "a filling, then a rejected item ends the list"
        . cover
            0.7
            (showsFilling && readsOnToSeparator && readsPastSeparator)
            "a filling, then the list reads on past a separator into a \
            \later item"
        . stoppedAfterFillingCover 8 listOfItems input
        $ prop_keepsFillingsCovered 12 listOfItems input
  where
    -- The item fold, and the list of its fillings.
    itemFold :: FillingFold Text
    itemFold = foldOfHolding source
    listOfItems :: FillingFold [Text]
    listOfItems = listFold separator itemFold

    -- Whether the list's whole reading of the text is a filling.
    showsFilling :: Bool
    showsFilling = isRight (runFold listOfItems text)

    -- The more text, split before its first separator: the part the last
    -- item of the text reads on into, and the separator onward.
    lastItemMore, separatorOnward :: Text
    (lastItemMore, separatorOnward) = DT.break (== separator) more

    -- The list, having read the text and the more text.
    afterMore :: FillingFold [Text]
    afterMore = foldMore listOfItems (text <> more)

    -- Whether the last item of the text reads on into the more text, up
    -- to a separator there, where the item must be a filling or have
    -- ended: the case that needs the item fold to hold its fillings.
    readsOnToSeparator :: Bool
    readsOnToSeparator =
        not (DT.null lastItemMore) && not (DT.null separatorOnward)

    -- Whether the list reads on past the more text's first separator into
    -- a later item: some text follows that separator, and the list,
    -- having read the text and the more text, has neither rejected nor
    -- ended.
    readsPastSeparator :: Bool
    readsPastSeparator =
        not (DT.null (DT.drop 1 separatorOnward))
            && not (fillingStopped afterMore)

    -- Whether the list, having read the text and the more text, has ended
    -- at its items before an item that the item fold rejects: an end
    -- handing back text from a separator, before such an item.
    endedBeforeRejected :: Bool
    endedBeforeRejected =
        case fillingEnded afterMore of
            Just (_, handedBack)
                | Just (firstCharacter, afterSeparator) <-
                    DT.uncons handedBack
                , firstCharacter == separator ->
                    isJust
                        ( fillingRejected
                            ( foldMore
                                itemFold
                                (DT.takeWhile (/= separator) afterSeparator)
                            )
                        )
            _ -> False

-- | 'listFold' drops a filling when its item fold drops one before a
-- separator: the converse of 'prop_listKeepsFillings', that a list which
-- keeps its fillings has an item fold that holds them before the separator
-- (@lem:list-fold-keeps@ in the metatheory), for any item fold that has not
-- stopped before any text. Where the item fold drops one
-- ('dropsFilling'), the list shows a filling at the text, and rejects after
-- the more text, or else at a separator after that. Nothing is claimed of a
-- text that holds the separator, since no item does: 'decimalFold' drops a
-- filling at @5.@, and its list with the separator @.@ keeps its fillings.
-- The random folds reach every fold, as far as what it shows after each
-- text read whole, which is all the claim reads of the item fold.
prop_listNeedsHolding
    :: ((Char, Either LawfulSource RandomFold), ([Text], Text)) -> Property
prop_listNeedsHolding
    ((separator, source), input@(DT.concat -> text, more)) =
        checkCoverage
            . lawfulOrRandomCovers "the item fold" source
            . cover
                8
                (itemDrops && itemRejects)
                "a filling, then the item fold rejects"
            . cover
                9
                (itemDrops && not itemRejects)
                "a filling, then a reason at the separator"
            . cover
                3
                (itemDrops && not itemRejects && isLeft source)
                "a filling, then a reason at the separator, of a lawful fold"
            . cover
                14
                (itemDrops && DT.length wholeText > 9)
                "a filling dropped, in more than 9 characters"
            . cover
                8
                (itemDrops && separator `notElem` ("abz" :: String))
                "a filling dropped, with a separator other than a, b and z"
            . cover
                19
                (isJust (fillingEnded itemFold))
                "an item fold that has ended before any text"
            $ counterexample
                "the item fold drops a filling, and its list doesn't"
                (not itemDrops || listRejects)
      where
        -- The item fold, and the list of its fillings.
        itemFold :: FillingFold Text
        itemFold = startingFoldOf source
        listOfItems :: FillingFold [Text]
        listOfItems = listFold separator itemFold

        -- The text and the more text, joined.
        wholeText :: Text
        wholeText = text <> more

        -- Whether the item fold drops a filling, before any separator.
        itemDrops :: Bool
        itemDrops =
            not (DT.elem separator wholeText) && dropsFilling itemFold input

        -- Whether the item fold has rejected, having read both texts.
        itemRejects :: Bool
        itemRejects = rejectedAfter itemFold wholeText

        -- Whether the list shows a filling at the text, then rejects.
        listRejects :: Bool
        listRejects =
            isRight (runFold listOfItems text)
                && any
                    (rejectedAfter listOfItems)
                    [wholeText, DT.snoc wholeText separator]

-- | 'wholeFold' keeps its fillings, for any parser
-- (@lem:library-folds-keep@ in the metatheory).
prop_wholeFoldKeepsFillings
    :: (RandomFunction Text (Either Text Text), ([Text], Text))
    -> Property
prop_wholeFoldKeepsFillings (parserFunction, input) =
    checkCoverage
        (prop_keepsFillingsCovered 25 (randomParserFold parserFunction) input)

-- | 'wholeFold' holds its fillings when its parser accepts every text that
-- begins with one it accepts (@lem:library-folds-hold@ in the
-- metatheory): a random parser, made to by 'acceptingLonger', which
-- leaves every such parser as it is. 'textFold' is the instance whose
-- parser accepts every text.
prop_wholeFoldHoldsFillings
    :: (RandomFunction Text (Either Text Text), ([Text], Text))
    -> Property
prop_wholeFoldHoldsFillings (parserFunction, input@(DT.concat -> text, more)) =
    checkCoverage
        . cover
            24
            ( isLeft (drawnParser (text <> more))
                && isRight (acceptingLonger drawnParser (text <> more))
            )
            "a reason of the drawn parser, here a filling"
        $ prop_holdsFillingsCovered 47 parserFold input
  where
    -- The random parser as drawn.
    drawnParser :: Text -> Either Text Text
    drawnParser = applyRandom parserFunction

    -- The fold of the parser, made to accept every longer text.
    parserFold :: FillingFold Text
    parserFold = wholeFold (acceptingLonger drawnParser)

-- | The fold laws for 'wholeFold' over any parser (@lem:folds-lawful@ in
-- the metatheory). It never rejects or ends, so the laws that say
-- something are that the cuts of the text, and an empty text, change
-- nothing.
prop_wholeFoldLaws
    :: (RandomFunction Text (Either Text Text), ([Text], Text))
    -> Property
prop_wholeFoldLaws (parserFunction, input) =
    fillingAtTextCover
        25
        parserFold
        input
        ( prop_foldLaws
            mostSplitsChecked
            (\splitInput -> wholeFoldCaseTables (parserFunction, splitInput))
            parserFold
            input
        )
  where
    -- The fold of the random parser.
    parserFold :: FillingFold Text
    parserFold = randomParserFold parserFunction

-- | 'wholeFold' shows what its parser makes of the text read so far, for
-- any parser (@lem:whole-fold-shows-parser@ in the metatheory): before
-- any text, and after each piece of the text and the more text after it,
-- its whole reading is the parser's reading of the text read so far, and
-- it has neither rejected nor ended. Texts stand for any filling type, as
-- for the other 'wholeFold' properties: 'wholeFold' never looks inside a
-- filling.
prop_wholeFoldShowsParser
    :: (RandomFunction Text (Either Text Text), ([Text], Text))
    -> Property
prop_wholeFoldShowsParser (parserFunction, input) =
    checkCoverage
        . cover 48 (any isRight drawnReadings) "a filling at a cut"
        . cover 48 (any isLeft drawnReadings) "a reason at a cut"
        . cover
            46
            (any isRight drawnReadings && any isLeft drawnReadings)
            "a filling and a reason, at different cuts"
        $ forFoldSplits
            fewerSplitsChecked
            (\splitInput -> wholeFoldCaseTables (parserFunction, splitInput))
            input
            ( \splitInput ->
                observePieces
                    (randomParserFold parserFunction)
                    (inputPieces splitInput)
                    === map
                        (\readingSoFar -> (readingSoFar, Nothing, Nothing))
                        (readingsSoFar splitInput)
            )
  where
    -- The parser's reading of the text read so far, at each cut of fold
    -- input: before any text, and after each piece.
    readingsSoFar :: ([Text], Text) -> [Either Text Text]
    readingsSoFar splitInput =
        map
            (applyRandom parserFunction)
            (scanl (<>) "" (inputPieces splitInput))

    -- The parser's readings at the cuts of the drawn split.
    drawnReadings :: [Either Text Text]
    drawnReadings = readingsSoFar input

-- | 'fillingStopped' holds exactly when a fold has rejected or ended, for
-- any fold the tests draw ('genAnyFoldSource': lawful folds, and folds that
-- need not be lawful), before any text and after each piece of its fold
-- input. The fold's own fields are the oracle, read by a @case@. Fillings
-- are texts: 'fillingStopped' never looks at a filling, so its filling type
-- is parametric and one instance is enough.
prop_fillingStoppedWhenRejectedOrEnded
    :: (AnyFoldSource, ([Text], Text)) -> Property
prop_fillingStoppedWhenRejectedOrEnded
    (source, input@(DT.concat -> text, _)) =
        checkCoverage
            . anyFamilyCovers "the fold" source
            . cover 12 (rejected && not ended) "rejected, not ended"
            . cover 13 (ended && not rejected) "ended, not rejected"
            . cover 18 (rejected && ended) "rejected and ended"
            . cover 5 (not rejected && not ended) "neither: reading on"
            $ map fillingStopped foldsRead === map rejectedOrEnded foldsRead
      where
        -- The fold under test.
        holeFold :: FillingFold Text
        holeFold = foldOfAny source

        -- Whether the fold has rejected, having read the text whole.
        rejected :: Bool
        rejected = rejectedAfter holeFold text

        -- Whether the fold has ended, having read the text whole.
        ended :: Bool
        ended = endedAfter holeFold text

        -- The fold before any text, and after each piece of the input.
        foldsRead :: [FillingFold Text]
        foldsRead = scanl foldMore holeFold (inputPieces input)

        -- Whether a fold has rejected or ended, by its fields.
        rejectedOrEnded :: FillingFold Text -> Bool
        rejectedOrEnded foldRead =
            case (fillingRejected foldRead, fillingEnded foldRead) of
                (Nothing, Nothing) -> False
                _ -> True

-- | 'rejectedFold' shows only its reason, before any text and after each
-- piece of any text and the more text after it: its whole reading is the
-- reason, it is rejected with the reason, and it has not ended. The laws,
-- keeping and holding its fillings follow (@lem:folds-lawful@,
-- @lem:library-folds-keep@ and @lem:library-folds-hold@ in the
-- metatheory). Fillings are texts: the fold never makes one, so its
-- filling type is parametric and one instance is enough.
prop_rejectedFoldShowsOnlyReason :: (Text, ([Text], Text)) -> Property
prop_rejectedFoldShowsOnlyReason (reason, input@(DT.concat -> text, _)) =
    checkCoverage
        . cover 47 (not (DT.null reason)) "a reason that is not empty"
        . cover 33 (DT.length text > 9) "a text of more than 9 characters"
        $ forFoldSplits
            mostSplitsChecked
            (const [])
            input
            ( \splitInput@(splitPieces, _) ->
                observePieces reasonFold (inputPieces splitInput)
                    === replicate (length splitPieces + 2) onlyReason
            )
  where
    -- The fold under test.
    reasonFold :: FillingFold Text
    reasonFold = rejectedFold reason

    -- What it should show after every text.
    onlyReason :: (Either Text Text, Maybe Text, Maybe (Text, Text))
    onlyReason = (Left reason, Just reason, Nothing)

-- | The parser, made to accept every text that begins with one it
-- accepts: such a text gets its own reading, with a reason shown as its
-- text. A parser that already accepts them is left as it is. O(n) parser
-- calls for a text of n characters.
acceptingLonger
    :: (Text -> Either Text Text) -> Text -> Either Text Text
acceptingLonger parser text
    | any (isRight . parser) (DT.inits text) =
        Right (either id id (parser text))
    | otherwise = parser text

-- | The fold laws for 'orFold' and 'eitherFold' over any lawful folds
-- (@lem:or-fold-lawful@ in the metatheory). Random folds by the text read
-- reach every lawful fold on either side, and the delimited folds and
-- machines' folds beside them need not keep their fillings, so the end is
-- often the right fold's at a text where the left fold shows a filling.
-- Fillings are texts, which stand for any countable type: one-to-one maps
-- over the fillings commute with both (@lem:fold-map-commutes@), and keep
-- and reflect the laws (@lem:fold-map@).
prop_orFoldLaws
    :: ((OrCombinator, LawfulSource, LawfulSource), ([Text], Text))
    -> Property
prop_orFoldLaws ((combinator, leftSource, rightSource), input) =
    checkCoverage
        . cover 24 (combinator == UsingOrFold) "orFold"
        . cover 24 (combinator == UsingEitherFold) "eitherFold"
        . cover
            16
            (sourceFamily leftSource == RandomFamily)
            "a random lawful fold on the left"
        . cover
            16
            (sourceFamily leftSource == DelimitedFamily)
            "a delimited fold on the left"
        . cover
            16
            (sourceFamily leftSource == MachineFamily)
            "a machine's fold on the left"
        . cover
            15
            (sourceFamily rightSource == RandomFamily)
            "a random lawful fold on the right"
        . cover
            16
            (sourceFamily rightSource == DelimitedFamily)
            "a delimited fold on the right"
        . cover
            15
            (sourceFamily rightSource == MachineFamily)
            "a machine's fold on the right"
        . cover 26 (isJust (fillingEnded alternativeAfterText)) "ended"
        . cover 1.5 (isJust (fillingRejected alternativeAfterText)) "rejected"
        . cover
            19
            (not (fillingStopped alternativeAfterText))
            "reading on"
        . cover
            2.2
            (reasonMoved leftFold text || reasonMoved rightFold text)
            "a side rejected, with a reason other than its first"
        . cover 6.5 rightEndCounts "the end is the right side's"
        . cover
            4.8
            (rightEndCounts && leftFillingAtEnd)
            "the end is the right side's, where the left side shows a filling"
        . cover
            6.6
            (rightEndCounts && not leftFillingAtEnd)
            "the end is the right side's, where the left side shows a reason"
        . cover 33 (DT.length text > 9) "a text of more than 9 characters"
        . cover
            45
            (DT.any (`notElem` ("abz" :: String)) text)
            "a character other than a, b and z"
        $ prop_foldLaws
            fewerSplitsChecked
            ( \splitInput ->
                orCaseTables ((combinator, leftSource, rightSource), splitInput)
            )
            alternativeFold
            input
  where
    -- The text the fold input cuts into pieces.
    text :: Text
    text = DT.concat (fst input)

    -- The two sides, and the fold under test.
    leftFold, rightFold, alternativeFold :: FillingFold Text
    leftFold = foldOfSource leftSource
    rightFold = foldOfSource rightSource
    alternativeFold = alternativeOf combinator leftFold rightFold

    -- The fold under test and each side, having read the text.
    alternativeAfterText, leftAfterText, rightAfterText :: FillingFold Text
    alternativeAfterText = foldMore alternativeFold text
    leftAfterText = foldMore leftFold text
    rightAfterText = foldMore rightFold text

    -- Whether the fold under test ends where the right side does, not the
    -- left: the left side has rejected, or ended at a shorter reading.
    rightEndCounts :: Bool
    rightEndCounts =
        case (fillingEnded leftAfterText, fillingEnded rightAfterText) of
            (_, Nothing) -> False
            (Nothing, Just _) -> isJust (fillingRejected leftAfterText)
            (Just (_, leftBack), Just (_, rightBack)) ->
                DT.length rightBack < DT.length leftBack

    -- Whether the left side's whole reading of the text before the right
    -- side's end, if it has one, is a filling.
    leftFillingAtEnd :: Bool
    leftFillingAtEnd = case fillingEnded rightAfterText of
        Just (_, handedBack) ->
            isRight
                (runFold leftFold (DT.dropEnd (DT.length handedBack) text))
        Nothing -> False

-- | The fold laws for a random machine's fold, and that it shows the model
-- of 'foldFilling'.
prop_machineFoldLaws :: (RandomMachine Int, ([Text], Text)) -> Property
prop_machineFoldLaws (machine, input@(DT.concat -> text, _)) =
    checkCoverage
        . cover 28 (isJust (fillingEnded afterText)) "ended"
        . cover 6 (isJust (fillingRejected afterText)) "rejected"
        . cover
            25
            rejectedMakesFilling
            "the first rejected state makes a filling"
        . cover
            30
            rejectionWouldGoAway
            "stepping past the rejection would leave it"
        . cover
            12
            (machineStateRecurs machine text)
            "a state recurs before the first rejection"
        . cover
            4.5
            (isJust (machineRejection machine (machineStart machine)))
            "the first state is rejected"
        . cover
            0.8
            (isNothing firstRejection && DT.length text > 20)
            "more than 20 characters read with no rejection"
        . cover
            45
            (DT.any (`notElem` ("ab" :: String)) text)
            "a character other than a and b"
        $ observeFold afterText
            === machineExpectedBy
                (machineResult machine)
                (machineRejection machine)
                (machinePrefixStates machine text)
            .&&. prop_foldLaws
                fewerSplitsChecked
                (\splitInput -> machineCaseTables (machine, splitInput))
                holeFold
                input
  where
    -- The machine's fold.
    holeFold :: FillingFold Int
    holeFold = machineFold machine

    -- The fold, having read the text.
    afterText :: FillingFold Int
    afterText = foldMore holeFold text

    -- The shortest rejected prefix of the text, with its state and reason.
    firstRejection :: Maybe (Text, Int, Text)
    firstRejection =
        machineFirstRejectionBy
            (machineRejection machine)
            (machinePrefixStates machine text)

    -- Whether the first rejected state makes a filling.
    rejectedMakesFilling :: Bool
    rejectedMakesFilling = case firstRejection of
        Just (_, rejectedState, _) ->
            isRight (machineResult machine rejectedState)
        Nothing -> False

    -- Whether a prefix is rejected, but stepping on from the rejected
    -- state to the end of the text would reach a state that isn't.
    rejectionWouldGoAway :: Bool
    rejectionWouldGoAway =
        isJust firstRejection
            && isNothing
                ( machineRejection
                    machine
                    ( foldl
                        (machineStepOn machine)
                        (machineStart machine)
                        (DT.unpack text)
                    )
                )

-- | The fold laws for the fold that 'foldChunks' builds from a chunk
-- machine whose step reads in turn and keeps its rejections, and that it
-- shows the model of 'foldChunks', read whole. The machines are those of
-- random lawful folds ('chunkMachineFoldOf'), which reach what every such
-- machine shows. Reading in pieces is checked by the laws, the first of
-- which says that the fold shows the same after the pieces as read whole.
prop_chunkMachineFoldLaws :: (RandomLawfulFold, ([Text], Text)) -> Property
prop_chunkMachineFoldLaws (lawfulFold, input@(pieces, _)) =
    checkCoverage
        . cover 26 (isJust (fillingEnded afterText)) "ended"
        . cover 11 (isJust (fillingRejected afterText)) "rejected"
        . cover 12 (not (fillingStopped afterText)) "neither"
        . cover
            7
            (isJust (chunkMachineRejection (snd (NE.head prefixStates))))
            "the first state is rejected"
        . cover 7.5 endsInRejectingPiece "an end inside the rejecting piece"
        . cover 19 endsBeforeRejectingPiece "an end at an earlier piece"
        . cover
            26
            wholeReadingDiffers
            "a whole reading after the end other than its value"
        . cover 13 rejectsInsidePiece "a rejection inside a piece"
        $ observeFold afterText
            === machineExpectedBy
                (chunkMachineResult lawfulFold)
                chunkMachineRejection
                prefixStates
            .&&. prop_foldLaws
                fewerSplitsChecked
                (\splitInput -> lawfulFoldCaseTables (lawfulFold, splitInput))
                holeFold
                input
  where
    -- The chunk machine's fold.
    holeFold :: FillingFold Text
    holeFold = chunkMachineFoldOf lawfulFold

    -- The text the pieces make.
    text :: Text
    text = DT.concat pieces

    -- The fold, having read the text.
    afterText :: FillingFold Text
    afterText = foldMore holeFold text

    -- Each prefix of the text with the machine's state after it.
    prefixStates :: NE.NonEmpty (Text, ChunkMachineState)
    prefixStates = chunkMachinePrefixStates lawfulFold text

    -- How long the shortest rejected prefix is, if there is one.
    rejectionLength :: Maybe Int
    rejectionLength =
        (\(prefix, _, _) -> DT.length prefix)
            <$> machineFirstRejectionBy chunkMachineRejection prefixStates

    -- Where each piece starts and ends in the text.
    pieceBounds :: [(Int, Int)]
    pieceBounds =
        zip
            (scanl (+) 0 pieceLengths)
            (drop 1 (scanl (+) 0 pieceLengths))
      where
        -- How long each piece is.
        pieceLengths :: [Int]
        pieceLengths = map DT.length pieces

    -- Where the piece in which the rejection falls starts and ends: the
    -- piece whose last character the shortest rejected prefix ends at,
    -- or ends within.
    rejectingPiece :: Maybe (Int, Int)
    rejectingPiece = do
        rejectedAt <- rejectionLength
        find
            ( \(pieceStart, pieceEnd) ->
                pieceStart < rejectedAt && rejectedAt <= pieceEnd
            )
            pieceBounds

    -- Where the fold ended: how much of the text its filling takes. The
    -- first law makes it the same read in the pieces.
    endLength :: Maybe Int
    endLength =
        (\(_, handedBack) -> DT.length text - DT.length handedBack)
            <$> fillingEnded afterText

    -- Whether the fold ended inside the piece in which it is rejected.
    endsInRejectingPiece :: Bool
    endsInRejectingPiece = case (endLength, rejectingPiece) of
        (Just endAt, Just (pieceStart, _)) -> endAt > pieceStart
        _ -> False

    -- Whether the fold ended at or before the start of the piece in which
    -- it is rejected.
    endsBeforeRejectingPiece :: Bool
    endsBeforeRejectingPiece = case (endLength, rejectingPiece) of
        (Just endAt, Just (pieceStart, _)) -> endAt <= pieceStart
        _ -> False

    -- Whether the fold ended, with a whole reading other than its value.
    wholeReadingDiffers :: Bool
    wholeReadingDiffers = case fillingEnded afterText of
        Just (value, _) -> fillingSoFar afterText /= Right value
        Nothing -> False

    -- Whether the shortest rejected prefix ends inside a piece, not at
    -- its end.
    rejectsInsidePiece :: Bool
    rejectsInsidePiece = case (rejectionLength, rejectingPiece) of
        (Just rejectedAt, Just (_, pieceEnd)) -> rejectedAt < pieceEnd
        _ -> False

-- | A machine's fold depends only on the states it visits: after each
-- piece, and after reading further, the fold of a machine over lists of
-- numbers shows what its numbered copy over 'Int' shows, once the copy's
-- fillings are decoded. Off the visited states the copy follows a random
-- machine, so a fold that looked there would show something else
-- (@lem:fold-filling-visited@ in the metatheory).
prop_numberedCopyFoldsAlike
    :: (RandomMachine [Int], RandomMachine Int, ([Text], Text))
    -> Property
prop_numberedCopyFoldsAlike (machine, machineElsewhere, input@(pieces, more)) =
    checkCoverage
        . cover 29 (isJust (fillingEnded afterText)) "ended"
        . cover 5 (isJust (fillingRejected afterText)) "rejected"
        . cover
            2.3
            (machineStateRecurs machine textRead)
            "a state recurs before the first rejection"
        . cover
            48
            leavesVisitedStates
            "off the visited states, the copy follows the random machine"
        $ forFoldSplits
            fewerSplitsChecked
            ( \splitInput ->
                numberedCopyCaseTables (machine, machineElsewhere, splitInput)
            )
            input
            ( \splitInput ->
                observePieces (fmap Just originalFold) (inputPieces splitInput)
                    === observePieces
                        (fmap decode copyFold)
                        (inputPieces splitInput)
            )
  where
    -- The text the fold input cuts into pieces.
    text :: Text
    text = DT.concat pieces

    -- Everything the folds read.
    textRead :: Text
    textRead = text <> more

    -- The machine's visited states, numbered.
    stateNumbers :: Map [Int] Int
    stateNumbers = visitedStateNumbers machine textRead

    -- The machine's fold.
    originalFold :: FillingFold [Int]
    originalFold = machineFold machine

    -- The fold of the machine's numbered copy.
    copyFold :: FillingFold Int
    copyFold = numberedCopyFold machine machineElsewhere stateNumbers

    -- The machine's fold, having read the text.
    afterText :: FillingFold [Int]
    afterText = foldMore originalFold text

    -- The state a number stands for, if it stands for one.
    decode :: Int -> Maybe [Int]
    decode number = Map.lookup number (statesByNumber stateNumbers)

    -- Whether a visited state steps, on a character of the text read, to
    -- a state that isn't visited: there the copy follows the random
    -- machine.
    leavesVisitedStates :: Bool
    leavesVisitedStates =
        or
            [ Map.notMember (machineStepOn machine state character) stateNumbers
            | state <- Map.keys stateNumbers
            , character <- nub (DT.unpack textRead)
            ]

-- | The pieces fold input reads in turn: the text's pieces, then the more
-- text after it.
inputPieces :: ([Text], Text) -> [Text]
inputPieces (pieces, more) = pieces <> [more]

-- | Whether a fold has ended, having read the text whole.
endedAfter :: FillingFold filling -> Text -> Bool
endedAfter holeFold text = isJust (fillingEnded (foldMore holeFold text))

-- | Whether a fold has rejected, having read the text whole.
rejectedAfter :: FillingFold filling -> Text -> Bool
rejectedAfter holeFold text = isJust (fillingRejected (foldMore holeFold text))

-- | The fillings a fold shows before any text and after each piece: each
-- whole reading that is a filling, and each value it has ended with.
fillingsShown :: FillingFold filling -> [Text] -> [filling]
fillingsShown holeFold pieces =
    concatMap fillingsIn (observePieces holeFold pieces)

-- | The fillings a fold shows having read each text given whole.
fillingsAfterTexts :: FillingFold filling -> [Text] -> [filling]
fillingsAfterTexts holeFold =
    concatMap (fillingsIn . observeFold . foldMore holeFold)

-- | The fillings in one observation of a fold: its whole reading, when that
-- is a filling, and the value it has ended with.
fillingsIn
    :: (Either Text filling, Maybe Text, Maybe (filling, Text)) -> [filling]
fillingsIn (soFar, _, ended) =
    either (const []) pure soFar <> maybe [] (pure . fst) ended

-- | The table of a random function of the fillings, at the fillings given,
-- with the label saying which function it is.
fillingTables
    :: (Show result)
    => String
    -> RandomFunction Text result
    -> [Text]
    -> [String]
fillingTables label randomFunction fillings =
    [ label
        <> ", by the filling: "
        <> randomTableOn randomFunction fillings
    ]

-- | The tables of a lawful source's random functions, where its fold may
-- read the pieces ('textsMayRead'). A delimited fold has none.
lawfulSourceTables :: Maybe Char -> [Text] -> LawfulSource -> [String]
lawfulSourceTables maybeSeparator pieces source = case source of
    SourceRandom lawfulFold -> lawfulFoldTables textsRead lawfulFold
    SourceDelimited _ _ -> []
    SourceMachine machine -> machineTables textsRead machine
  where
    -- The texts the fold may read.
    textsRead :: [Text]
    textsRead = textsMayRead maybeSeparator pieces

-- | The tables of a keeping source's random functions, where its fold may
-- read the pieces: the texts of 'textsMayRead'.
keepingSourceTables :: Maybe Char -> [Text] -> KeepingSource -> [String]
keepingSourceTables maybeSeparator pieces source = case source of
    KeepingRandom lawfulFold -> lawfulFoldTables textsRead lawfulFold
    KeepingMachine machine -> machineTables textsRead machine
    KeepingGrowingReason machine -> machineTables textsRead machine
    KeepingAlternative _ leftSource rightSource ->
        labelTables "left" (sideTables leftSource)
            <> labelTables "right" (sideTables rightSource)
  where
    -- The texts the fold may read.
    textsRead :: [Text]
    textsRead = textsMayRead maybeSeparator pieces

    -- A side's tables, where it may read.
    sideTables :: KeepingSource -> [String]
    sideTables = keepingSourceTables maybeSeparator pieces

-- | The tables of a holding source's random functions, where its fold may
-- read the pieces ('textsMayRead').
holdingSourceTables :: Maybe Char -> [Text] -> HoldingSource -> [String]
holdingSourceTables maybeSeparator pieces source = case source of
    HoldingRandom lawfulFold -> lawfulFoldTables textsRead lawfulFold
    HoldingMachine machine -> machineTables textsRead machine
    HoldingGrowingReason machine -> machineTables textsRead machine
  where
    -- The texts the fold may read.
    textsRead :: [Text]
    textsRead = textsMayRead maybeSeparator pieces

-- | The tables of the random functions of a source 'genLawfulOrRandom'
-- draws, where its fold may read the pieces, given a lawful source's.
lawfulOrRandomTables
    :: (Maybe Char -> [Text] -> lawfulSource -> [String])
    -> Maybe Char
    -> [Text]
    -> Either lawfulSource RandomFold
    -> [String]
lawfulOrRandomTables lawfulTables maybeSeparator pieces =
    either
        (lawfulTables maybeSeparator pieces)
        (randomFoldTables (textsMayRead maybeSeparator pieces))

-- | The tables of any source's random functions, where its fold may read
-- the pieces: the texts of 'textsMayRead', or for a fold by the chunks
-- read, the lists of 'chunksMayRead'.
anySourceTables :: Maybe Char -> [Text] -> AnyFoldSource -> [String]
anySourceTables maybeSeparator pieces source = case source of
    AnyLawful lawfulSource ->
        lawfulSourceTables maybeSeparator pieces lawfulSource
    AnyByTextRead randomFold ->
        randomFoldTables (textsMayRead maybeSeparator pieces) randomFold
    AnyByChunksRead randomFold ->
        randomChunksFoldTables (chunksMayRead maybeSeparator pieces) randomFold

-- | The tables of a case of 'prop_prefixFoldLaws'.
prefixCaseTables
    :: (RandomFunction Text PrefixEnd, ([Text], Text)) -> [String]
prefixCaseTables (prefixTest, input) =
    prefixTestTables (textsMayRead Nothing (inputPieces input)) prefixTest

-- | The tables of a case of 'prop_validateFoldLaws': the source's, and the
-- check's at the fillings its fold shows.
validateCaseTables
    :: ( LawfulSource
       , RandomFunction Text (Either Text Text)
       , ([Text], Text)
       )
    -> [String]
validateCaseTables (source, checkFunction, input) =
    lawfulSourceTables Nothing (inputPieces input) source
        <> fillingTables
            "the check"
            checkFunction
            (fillingsShown (foldOfSource source) (inputPieces input))

-- | The tables of a case of 'prop_pairFoldLaws': each part's, where it may
-- read.
pairCaseTables
    :: ((Char, LawfulSource, LawfulSource), ([Text], Text)) -> [String]
pairCaseTables = pairCaseTablesWith lawfulSourceTables lawfulSourceTables

-- | The tables of a case of 'prop_pairKeepsFillings': each part's, where it
-- may read.
keepingPairCaseTables
    :: ( (Char, AnyFoldSource, Either KeepingSource RandomFold)
       , ([Text], Text)
       )
    -> [String]
keepingPairCaseTables =
    pairCaseTablesWith
        anySourceTables
        (lawfulOrRandomTables keepingSourceTables)

-- | The tables of a case of 'prop_pairHoldsFillings': each part's, where it
-- may read.
holdingPairCaseTables
    :: ( (Char, AnyFoldSource, Either HoldingSource RandomFold)
       , ([Text], Text)
       )
    -> [String]
holdingPairCaseTables =
    pairCaseTablesWith
        anySourceTables
        (lawfulOrRandomTables holdingSourceTables)

-- | The tables of a pair's two parts, each where it may read, given each
-- part's tables by the separator and the pieces.
pairCaseTablesWith
    :: (Maybe Char -> [Text] -> firstSource -> [String])
    -> (Maybe Char -> [Text] -> secondSource -> [String])
    -> ((Char, firstSource, secondSource), ([Text], Text))
    -> [String]
pairCaseTablesWith
    firstTables
    secondTables
    ((separator, firstSource, secondSource), input) =
        labelTables
            "first"
            (firstTables (Just separator) (inputPieces input) firstSource)
            <> labelTables
                "second"
                (secondTables (Just separator) (inputPieces input) secondSource)

-- | The tables of a case of 'prop_wholeFoldKeepsFillings',
-- 'prop_wholeFoldHoldsFillings', 'prop_wholeFoldLaws' and
-- 'prop_wholeFoldShowsParser': the parser's, at each text the fold may
-- read and each prefix of one, which 'acceptingLonger' reads too.
wholeFoldCaseTables
    :: (RandomFunction Text (Either Text Text), ([Text], Text))
    -> [String]
wholeFoldCaseTables (parserFunction, input) =
    [ "the parser, by the text read: "
        <> randomTableOn
            parserFunction
            (allPrefixes (textsMayRead Nothing (inputPieces input)))
    ]

-- | The tables of a case of 'prop_listKeepsFillings': the item fold's,
-- where it may read.
keepingListCaseTables
    :: ((Char, HoldingSource), ([Text], Text)) -> [String]
keepingListCaseTables = listCaseTablesWith holdingSourceTables

-- | The tables of a case of 'prop_listNeedsHolding': the item fold's, where
-- it may read.
droppingListCaseTables
    :: ((Char, Either LawfulSource RandomFold), ([Text], Text)) -> [String]
droppingListCaseTables =
    listCaseTablesWith (lawfulOrRandomTables lawfulSourceTables)

-- | The tables of a case of 'prop_listFoldLaws': the item fold's, where it
-- may read.
listCaseTables :: ((Char, LawfulSource), ([Text], Text)) -> [String]
listCaseTables = listCaseTablesWith lawfulSourceTables

-- | The tables of a list's item fold, where it may read, given its source's
-- tables by the separator and the pieces. @source@ describes the item fold.
listCaseTablesWith
    :: (Maybe Char -> [Text] -> source -> [String])
    -> ((Char, source), ([Text], Text))
    -> [String]
listCaseTablesWith sourceTables ((separator, source), input) =
    sourceTables (Just separator) (inputPieces input) source

-- | The tables of a case of 'prop_orFoldLaws': each side's.
orCaseTables
    :: ((OrCombinator, LawfulSource, LawfulSource), ([Text], Text))
    -> [String]
orCaseTables ((_, leftSource, rightSource), input) =
    labelTables "left" (sideTables leftSource)
        <> labelTables "right" (sideTables rightSource)
  where
    -- A side's tables.
    sideTables :: LawfulSource -> [String]
    sideTables = lawfulSourceTables Nothing (inputPieces input)

-- | The tables of a case of 'prop_machineFoldLaws'.
machineCaseTables :: (RandomMachine Int, ([Text], Text)) -> [String]
machineCaseTables (machine, input) =
    machineTables (textsMayRead Nothing (inputPieces input)) machine

-- | The tables of a case of 'prop_lawfulFoldLaws'.
lawfulFoldCaseTables :: (RandomLawfulFold, ([Text], Text)) -> [String]
lawfulFoldCaseTables (lawfulFold, input) =
    lawfulFoldTables (textsMayRead Nothing (inputPieces input)) lawfulFold

-- | The tables of a case of a lawful source and fold input.
lawfulSourceCaseTables :: (LawfulSource, ([Text], Text)) -> [String]
lawfulSourceCaseTables (source, input) =
    lawfulSourceTables Nothing (inputPieces input) source

-- | The tables of a case of a keeping source and fold input.
keepingSourceCaseTables :: (KeepingSource, ([Text], Text)) -> [String]
keepingSourceCaseTables (source, input) =
    keepingSourceTables Nothing (inputPieces input) source

-- | The tables of a case of the holding families' properties: the
-- source's, where its fold may read the pieces.
holdingSourceCaseTables :: (HoldingSource, ([Text], Text)) -> [String]
holdingSourceCaseTables (source, input) =
    holdingSourceTables Nothing (inputPieces input) source

-- | The tables of a case of 'prop_numberedCopyFoldsAlike': both machines',
-- where each reads the text from its first state. The copy reads the
-- random machine elsewhere only off the visited states, so its table holds
-- the states where the copy is.
numberedCopyCaseTables
    :: (RandomMachine [Int], RandomMachine Int, ([Text], Text))
    -> [String]
numberedCopyCaseTables (machine, machineElsewhere, input) =
    labelTables "the machine" (machineTables textsRead machine)
        <> labelTables
            "the machine elsewhere"
            (machineTables textsRead machineElsewhere)
  where
    -- The texts the folds read.
    textsRead :: [Text]
    textsRead = textsMayRead Nothing (inputPieces input)

-- | The tables of a case of a mapped fold: the source's, and the map's at
-- the fillings its fold shows, given the fold of a source and the source's
-- tables by the separator and the pieces. @source@ describes the fold.
mappedCaseTablesWith
    :: (source -> FillingFold Text)
    -> (Maybe Char -> [Text] -> source -> [String])
    -> ((source, RandomFunction Text Text), ([Text], Text))
    -> [String]
mappedCaseTablesWith
    foldOfDrawn
    sourceTables
    ((source, mappingFunction), input) =
        sourceTables Nothing (inputPieces input) source
            <> fillingTables
                "the map"
                mappingFunction
                (fillingsShown (foldOfDrawn source) (inputPieces input))

-- | The tables of a case of 'prop_fmapKeepsHolding'.
mappedHoldingCaseTables
    :: ( (Either HoldingSource RandomFold, RandomFunction Text Text)
       , ([Text], Text)
       )
    -> [String]
mappedHoldingCaseTables =
    mappedCaseTablesWith
        foldOfAnyHolding
        (lawfulOrRandomTables holdingSourceTables)

-- | The tables of a case of any fold and its fold input: the source's.
anyCaseTables :: (AnyFoldSource, ([Text], Text)) -> [String]
anyCaseTables (source, input) =
    anySourceTables Nothing (inputPieces input) source

-- | The tables of a case of 'prop_fmapShowsMapped'.
mappedAnyCaseTables
    :: ((AnyFoldSource, RandomFunction Text Text), ([Text], Text))
    -> [String]
mappedAnyCaseTables = mappedCaseTablesWith foldOfAny anySourceTables

-- | The tables of a case of 'prop_fmapKeepsLaws'.
mappedLawfulCaseTables
    :: ((LawfulSource, RandomFunction Text Text), ([Text], Text))
    -> [String]
mappedLawfulCaseTables = mappedCaseTablesWith foldOfSource lawfulSourceTables

-- | The tables of a case of 'prop_fmapKeepsKeeping'.
mappedKeepingCaseTables
    :: ( (Either KeepingSource RandomFold, RandomFunction Text Text)
       , ([Text], Text)
       )
    -> [String]
mappedKeepingCaseTables =
    mappedCaseTablesWith
        foldOfAnyKeeping
        (lawfulOrRandomTables keepingSourceTables)

-- | The tables of a case of 'prop_orFoldCommutes': each side's, and the
-- first map's at the fillings either side shows.
orMappedCaseTables
    :: ( ( RandomFunction Text Text
         , RandomFunction Text Text
         , AnyFoldSource
         , AnyFoldSource
         )
       , ([Text], Text)
       )
    -> [String]
orMappedCaseTables ((mappingFunction, _, leftSource, rightSource), input) =
    labelTables "left" (anySourceTables Nothing pieces leftSource)
        <> labelTables "right" (anySourceTables Nothing pieces rightSource)
        <> fillingTables
            "the map"
            mappingFunction
            ( fillingsShown (foldOfAny leftSource) pieces
                <> fillingsShown (foldOfAny rightSource) pieces
            )
  where
    -- The pieces read.
    pieces :: [Text]
    pieces = inputPieces input

-- | The tables of a case of 'prop_eitherFoldCommutes': each side's, and
-- each side's map at the fillings that side shows.
eitherMappedCaseTables
    :: ( ( RandomFunction Text Text
         , RandomFunction Text Text
         , AnyFoldSource
         , AnyFoldSource
         )
       , ([Text], Text)
       )
    -> [String]
eitherMappedCaseTables
    ( (leftMappingFunction, rightMappingFunction, leftSource, rightSource)
        , input
        ) =
        labelTables "left" (anySourceTables Nothing pieces leftSource)
            <> labelTables "right" (anySourceTables Nothing pieces rightSource)
            <> fillingTables
                "the left map"
                leftMappingFunction
                (fillingsShown (foldOfAny leftSource) pieces)
            <> fillingTables
                "the right map"
                rightMappingFunction
                (fillingsShown (foldOfAny rightSource) pieces)
      where
        -- The pieces read.
        pieces :: [Text]
        pieces = inputPieces input

-- | The tables of a case of 'prop_pairFoldCommutes': each part's, where it
-- may read, and each part's map at the fillings that part's fold shows
-- there.
pairMappedCaseTables
    :: ( ( Char
         , RandomFunction Text Text
         , RandomFunction Text Text
         , AnyFoldSource
         , AnyFoldSource
         )
       , ([Text], Text)
       )
    -> [String]
pairMappedCaseTables
    ( ( separator
            , firstMappingFunction
            , secondMappingFunction
            , firstSource
            , secondSource
            )
        , input
        ) =
        pairCaseTablesWith
            anySourceTables
            anySourceTables
            ((separator, firstSource, secondSource), input)
            <> fillingTables
                "the first map"
                firstMappingFunction
                (fillingsAfterTexts (foldOfAny firstSource) textsRead)
            <> fillingTables
                "the second map"
                secondMappingFunction
                (fillingsAfterTexts (foldOfAny secondSource) textsRead)
      where
        -- The texts a part may read.
        textsRead :: [Text]
        textsRead = textsMayRead (Just separator) (inputPieces input)

-- | The tables of a case of 'prop_listFoldCommutes': the item fold's,
-- where it may read, and the map's at the fillings it shows there.
listMappedCaseTables
    :: ( (Char, RandomFunction Text Text, AnyFoldSource)
       , ([Text], Text)
       )
    -> [String]
listMappedCaseTables ((separator, mappingFunction, source), input) =
    anySourceTables (Just separator) pieces source
        <> fillingTables
            "the map"
            mappingFunction
            ( fillingsAfterTexts
                (foldOfAny source)
                (textsMayRead (Just separator) pieces)
            )
  where
    -- The pieces read.
    pieces :: [Text]
    pieces = inputPieces input

-- | The tables of a case of 'prop_validateCheckAfterMap': the source's, the
-- map's at the fillings its fold shows, and the check's at their maps.
checkAfterMapCaseTables
    :: ( ( AnyFoldSource
         , RandomFunction Text Text
         , RandomFunction Text (Either Text Text)
         )
       , ([Text], Text)
       )
    -> [String]
checkAfterMapCaseTables ((source, mappingFunction, checkFunction), input) =
    anySourceTables Nothing (inputPieces input) source
        <> fillingTables "the map" mappingFunction fillings
        <> fillingTables
            "the check"
            checkFunction
            (map (applyRandom mappingFunction) fillings)
  where
    -- The fillings the fold shows.
    fillings :: [Text]
    fillings = fillingsShown (foldOfAny source) (inputPieces input)

-- | The tables of a case of 'prop_validateMapAfterCheck': the source's, the
-- check's at the fillings its fold shows, and the map's at the fillings
-- the check gives.
mapAfterCheckCaseTables
    :: ( ( AnyFoldSource
         , RandomFunction Text Text
         , RandomFunction Text (Either Text Text)
         )
       , ([Text], Text)
       )
    -> [String]
mapAfterCheckCaseTables ((source, mappingFunction, checkFunction), input) =
    anySourceTables Nothing (inputPieces input) source
        <> fillingTables "the check" checkFunction fillings
        <> fillingTables
            "the map"
            mappingFunction
            [ checkedFilling
            | Right checkedFilling <- map (applyRandom checkFunction) fillings
            ]
  where
    -- The fillings the fold shows.
    fillings :: [Text]
    fillings = fillingsShown (foldOfAny source) (inputPieces input)

-- | Whether the map changes a filling the fold shows before any text or
-- after a piece: otherwise mapping it changes nothing to see.
mapChangesShown
    :: (Eq filling)
    => (filling -> filling)
    -> FillingFold filling
    -> [Text]
    -> Bool
mapChangesShown mapping holeFold pieces =
    any (\filling -> mapping filling /= filling) (fillingsShown holeFold pieces)

-- | Whether the map sends two different fillings the fold shows, before
-- any text or after a piece, to one: a map that isn't one-to-one there.
mapJoinsShown
    :: forall filling
     . (Eq filling)
    => (filling -> filling)
    -> FillingFold filling
    -> [Text]
    -> Bool
mapJoinsShown mapping holeFold pieces =
    length (nub (map mapping fillings)) < length (nub fillings)
  where
    -- The fillings shown.
    fillings :: [filling]
    fillings = fillingsShown holeFold pieces

-- | Two folds show the same outputs before any text and after each piece
-- that fold input reads, on its split and on every split listed beside
-- it, up to the given number of them ('forFoldSplits', each failure shown
-- with the tables the second argument gives).
prop_foldsShowAlike
    :: (Eq filling, Show filling)
    => Int
    -> (([Text], Text) -> [String])
    -> FillingFold filling
    -> FillingFold filling
    -> ([Text], Text)
    -> Property
prop_foldsShowAlike mostSplits tablesOn testedFold expectedFold input =
    forFoldSplits mostSplits tablesOn input $ \splitInput ->
        observePieces testedFold (inputPieces splitInput)
            === observePieces expectedFold (inputPieces splitInput)

-- | Mapping a function over a fold's fillings maps what the fold shows:
-- before any text and after each piece, its whole reading, when that is a
-- filling, and the value it has ended with are mapped, and its reasons and
-- the text it hands back stay as they are. Any fold, lawful or not, and any
-- function (@lem:fold-map@ in the metatheory, part 1).
prop_fmapShowsMapped
    :: ( (AnyFoldSource, RandomFunction Text Text)
       , ([Text], Text)
       )
    -> Property
prop_fmapShowsMapped ((source, mappingFunction), input@(DT.concat -> text, _)) =
    checkCoverage
        . anyFamilyCovers "the fold" source
        . cover 32 (endedAfter holeFold text) "ended"
        . cover 30 (rejectedAfter holeFold text) "rejected"
        . cover
            48
            (mapChangesShown mapping holeFold pieces)
            "the map changes a filling shown"
        . cover
            20
            (mapJoinsShown mapping holeFold pieces)
            "the map sends two fillings shown to one"
        $ forFoldSplits
            fewerSplitsChecked
            ( \splitInput ->
                mappedAnyCaseTables ((source, mappingFunction), splitInput)
            )
            input
            ( \splitInput ->
                observePieces (mapping <$> holeFold) (inputPieces splitInput)
                    === map
                        mappedObservation
                        (observePieces holeFold (inputPieces splitInput))
            )
  where
    -- The fold, and the map over its fillings.
    holeFold :: FillingFold Text
    holeFold = foldOfAny source
    mapping :: Text -> Text
    mapping = applyRandom mappingFunction

    -- The pieces the drawn split reads.
    pieces :: [Text]
    pieces = inputPieces input

    -- An observation with the map applied to its fillings.
    mappedObservation
        :: (Either Text Text, Maybe Text, Maybe (Text, Text))
        -> (Either Text Text, Maybe Text, Maybe (Text, Text))
    mappedObservation (soFar, rejected, ended) =
        (mapping <$> soFar, rejected, first mapping <$> ended)

-- | Mapping any function over a lawful fold's fillings, one-to-one or
-- not, gives a lawful fold (@lem:fold-map@ in the metatheory, part 2).
prop_fmapKeepsLaws
    :: ( (LawfulSource, RandomFunction Text Text)
       , ([Text], Text)
       )
    -> Property
prop_fmapKeepsLaws ((source, mappingFunction), input@(DT.concat -> text, _)) =
    checkCoverage
        . cover 16 (family == RandomFamily) "a random lawful fold"
        . cover 17 (family == DelimitedFamily) "a delimited fold"
        . cover 16 (family == MachineFamily) "a machine's fold"
        . cover 21 (endedAfter holeFold text) "ended"
        . cover
            11
            (mapJoinsShown mapping holeFold (inputPieces input))
            "the map sends two fillings shown to one"
        $ prop_foldLaws
            mostSplitsChecked
            ( \splitInput ->
                mappedLawfulCaseTables ((source, mappingFunction), splitInput)
            )
            (mapping <$> holeFold)
            input
  where
    -- The fold, its family, and the map over its fillings.
    holeFold :: FillingFold Text
    holeFold = foldOfSource source
    family :: SourceFamily
    family = sourceFamily source
    mapping :: Text -> Text
    mapping = applyRandom mappingFunction

-- | Mapping any function over the fillings of a fold that keeps its
-- fillings, lawful or not, gives a fold that keeps them (@lem:fold-map@ in
-- the metatheory, part 2).
prop_fmapKeepsKeeping
    :: ( (Either KeepingSource RandomFold, RandomFunction Text Text)
       , ([Text], Text)
       )
    -> Property
prop_fmapKeepsKeeping =
    fmapFillingsProperty
        foldOfAnyKeeping
        mappedKeepingCaseTables
        (prop_keepsFillingsCovered 17)

-- | Mapping any function over the fillings of a fold that holds its
-- fillings, lawful or not, gives a fold that holds them (@lem:fold-map@ in
-- the metatheory, part 2). Holding includes keeping, so both are checked.
prop_fmapKeepsHolding
    :: ( (Either HoldingSource RandomFold, RandomFunction Text Text)
       , ([Text], Text)
       )
    -> Property
prop_fmapKeepsHolding =
    fmapFillingsProperty foldOfAnyHolding mappedHoldingCaseTables holdsCovered
  where
    -- Holding and keeping, with the cover of the case where holding says
    -- more than keeping.
    holdsCovered :: FillingFold Text -> ([Text], Text) -> Property
    holdsCovered mappedFold input =
        readsOnAfterFillingCover 5 mappedFold input $
            prop_holdsFillingsCovered 25 mappedFold input
                .&&. prop_keepsFillings mappedFold input

-- | A promise about the fillings of a mapped fold, given the fold of a
-- source, the case's tables, and the promise's own check, with its covers,
-- at the mapped fold and the fold input. A mapped lawful fold is checked
-- against the fold laws too. A random fold need not be lawful, and mapped by
-- the identity it is lawful only when it already was, so its mapped fold is
-- checked against the first law only: what a random fold by the text read
-- shows depends on that text, not on how it was cut. @lawfulSource@
-- describes the lawful folds that make the promise.
fmapFillingsProperty
    :: forall lawfulSource
     . (Either lawfulSource RandomFold -> FillingFold Text)
    -> ( ( (Either lawfulSource RandomFold, RandomFunction Text Text)
         , ([Text], Text)
         )
         -> [String]
       )
    -> (FillingFold Text -> ([Text], Text) -> Property)
    -> ( (Either lawfulSource RandomFold, RandomFunction Text Text)
       , ([Text], Text)
       )
    -> Property
fmapFillingsProperty
    foldOfDrawn
    caseTables
    promiseCovered
    (caseSources@(source, mappingFunction), input) =
        checkCoverage
            . lawfulOrRandomCovers "the fold" source
            . cover 33 (endedAfter holeFold text) "ended"
            . cover
                13
                (mapJoinsShown mapping holeFold (inputPieces input))
                "the map sends two fillings shown to one"
            . cover
                2.4
                (isRight source && endsAfterFilling)
                "a random fold: a filling, then ended with more text to spare"
            $ promiseCovered mappedFold input
                .&&. lawsThatHold
                    fewerSplitsChecked
                    (\splitInput -> caseTables (caseSources, splitInput))
                    mappedFold
                    input
      where
        -- The fold, the map over its fillings, and the mapped fold.
        holeFold, mappedFold :: FillingFold Text
        holeFold = foldOfDrawn source
        mappedFold = mapping <$> holeFold
        mapping :: Text -> Text
        mapping = applyRandom mappingFunction

        -- The text the fold input cuts into pieces.
        text :: Text
        text = DT.concat (fst input)

        -- Whether the fold's whole reading of the text is a filling, and
        -- the fold, having read the more text too, has ended and hands
        -- back some of it.
        endsAfterFilling :: Bool
        endsAfterFilling =
            isRight (runFold holeFold text)
                && maybe
                    False
                    (not . DT.null . snd)
                    (fillingEnded (foldMore holeFold (text <> snd input)))

        -- The fold laws that hold for the source's kind of fold.
        lawsThatHold
            :: Int
            -> (([Text], Text) -> [String])
            -> FillingFold Text
            -> ([Text], Text)
            -> Property
        lawsThatHold = case source of
            Left _ -> prop_foldLaws
            Right _ -> prop_splitsShowAlike

-- | 'orFold' commutes with a map over the fillings: mapping over the
-- alternatives shows what the alternatives of the mapped folds show. Any
-- folds and any function (@lem:fold-map-commutes@ in the metatheory).
prop_orFoldCommutes
    :: ( ( RandomFunction Text Text
         , RandomFunction Text Text
         , AnyFoldSource
         , AnyFoldSource
         )
       , ([Text], Text)
       )
    -> Property
prop_orFoldCommutes
    (caseParameters@(mappingFunction, _, leftSource, rightSource), input) =
        checkCoverage
            . anyFamilyCovers "left" leftSource
            . anyFamilyCovers "right" rightSource
            . cover 17 (endedAfter alternatives text) "ended"
            . cover 17 (rejectedAfter alternatives text) "rejected"
            . cover
                4.3
                endsAtRightWithLeftFilling
                "ended at the right side's end, where the left shows a filling"
            . cover
                48
                (mapChangesShown mapping alternatives pieces)
                "the map changes a filling shown"
            $ prop_foldsShowAlike
                fewerSplitsChecked
                ( \splitInput ->
                    orMappedCaseTables (caseParameters, splitInput)
                )
                (mapping <$> alternatives)
                (orFold (mapping <$> leftFold) (mapping <$> rightFold))
                input
      where
        -- The text the fold input cuts into pieces.
        text :: Text
        text = DT.concat (fst input)

        -- The two folds, their alternatives, and the map over the fillings.
        leftFold, rightFold, alternatives :: FillingFold Text
        leftFold = foldOfAny leftSource
        rightFold = foldOfAny rightSource
        alternatives = orFold leftFold rightFold
        mapping :: Text -> Text
        mapping = applyRandom mappingFunction

        -- The pieces read.
        pieces :: [Text]
        pieces = inputPieces input

        -- Whether the alternatives end where the right fold ends and the
        -- left doesn't, at a text where the left fold shows a filling:
        -- there the end is settled with the left fold read again.
        endsAtRightWithLeftFilling :: Bool
        endsAtRightWithLeftFilling =
            case fillingEnded (foldMore alternatives text) of
                Just (_, handedBack) ->
                    handedBackAfter rightFold == Just handedBack
                        && handedBackAfter leftFold /= Just handedBack
                        && isRight
                            ( runFold
                                leftFold
                                (DT.dropEnd (DT.length handedBack) text)
                            )
                Nothing -> False

        -- The text a fold hands back, having read the text whole.
        handedBackAfter :: FillingFold Text -> Maybe Text
        handedBackAfter holeFold = snd <$> fillingEnded (foldMore holeFold text)

-- | 'eitherFold' commutes with maps over the fillings: mapping over its
-- 'Left' and 'Right' fillings shows what 'eitherFold' of the mapped folds
-- shows. Any folds and any functions (@lem:fold-map-commutes@ in the
-- metatheory).
prop_eitherFoldCommutes
    :: ( ( RandomFunction Text Text
         , RandomFunction Text Text
         , AnyFoldSource
         , AnyFoldSource
         )
       , ([Text], Text)
       )
    -> Property
prop_eitherFoldCommutes
    ( caseParameters@( leftMappingFunction
                        , rightMappingFunction
                        , leftSource
                        , rightSource
                        )
        , input@(DT.concat -> text, _)
        ) =
        checkCoverage
            . anyFamilyCovers "left" leftSource
            . anyFamilyCovers "right" rightSource
            . cover 18 (endedAfter eitherOf text) "ended"
            . cover 6 endsRight "ended with the right fold's filling"
            . cover 17 (rejectedAfter eitherOf text) "rejected"
            . cover
                48
                (mapChangesShown bothMappings eitherOf pieces)
                "the maps change a filling shown"
            $ prop_foldsShowAlike
                fewerSplitsChecked
                ( \splitInput ->
                    eitherMappedCaseTables (caseParameters, splitInput)
                )
                (bothMappings <$> eitherOf)
                ( eitherFold
                    (leftMapping <$> leftFold)
                    (rightMapping <$> rightFold)
                )
                input
      where
        -- The two folds, and their 'eitherFold'.
        leftFold, rightFold :: FillingFold Text
        leftFold = foldOfAny leftSource
        rightFold = foldOfAny rightSource
        eitherOf :: FillingFold (Either Text Text)
        eitherOf = eitherFold leftFold rightFold

        -- The maps over each side's fillings, and over both.
        leftMapping, rightMapping :: Text -> Text
        leftMapping = applyRandom leftMappingFunction
        rightMapping = applyRandom rightMappingFunction
        bothMappings :: Either Text Text -> Either Text Text
        bothMappings = bimap leftMapping rightMapping

        -- The pieces read.
        pieces :: [Text]
        pieces = inputPieces input

        -- Whether it has ended with a 'Right' filling, having read the
        -- text whole.
        endsRight :: Bool
        endsRight =
            maybe False (isRight . fst) (fillingEnded (foldMore eitherOf text))

-- | 'pairFold' commutes with maps over the fillings: mapping over the
-- pair's two parts shows what the pair of the mapped folds shows. Any
-- folds, any functions and any separator (@lem:fold-map-commutes@ in the
-- metatheory).
prop_pairFoldCommutes
    :: ( ( Char
         , RandomFunction Text Text
         , RandomFunction Text Text
         , AnyFoldSource
         , AnyFoldSource
         )
       , ([Text], Text)
       )
    -> Property
prop_pairFoldCommutes
    ( caseParameters@( separator
                        , firstMappingFunction
                        , secondMappingFunction
                        , firstSource
                        , secondSource
                        )
        , input@(DT.concat -> text, _)
        ) =
        checkCoverage
            . anyFamilyCovers "first" firstSource
            . anyFamilyCovers "second" secondSource
            . cover 38 (DT.elem separator text) "a separator in the text"
            . cover 3.3 (endedAfter pairOf text) "ended"
            . cover 46 (rejectedAfter pairOf text) "rejected"
            . cover
                4.7
                (mapChangesShown bothMappings pairOf pieces)
                "the maps change a pair shown"
            $ prop_foldsShowAlike
                fewerSplitsChecked
                ( \splitInput ->
                    pairMappedCaseTables (caseParameters, splitInput)
                )
                (bothMappings <$> pairOf)
                ( pairFold
                    separator
                    (firstMapping <$> firstFold)
                    (secondMapping <$> secondFold)
                )
                input
      where
        -- The two folds, and their pair.
        firstFold, secondFold :: FillingFold Text
        firstFold = foldOfAny firstSource
        secondFold = foldOfAny secondSource
        pairOf :: FillingFold (Text, Text)
        pairOf = pairFold separator firstFold secondFold

        -- The maps over each part's fillings, and over both.
        firstMapping, secondMapping :: Text -> Text
        firstMapping = applyRandom firstMappingFunction
        secondMapping = applyRandom secondMappingFunction
        bothMappings :: (Text, Text) -> (Text, Text)
        bothMappings = bimap firstMapping secondMapping

        -- The pieces read.
        pieces :: [Text]
        pieces = inputPieces input

-- | 'listFold' commutes with a map over the fillings: mapping over the
-- list's items shows what the list of the mapped fold shows. Any fold, any
-- function and any separator (@lem:fold-map-commutes@ in the metatheory).
prop_listFoldCommutes
    :: ( (Char, RandomFunction Text Text, AnyFoldSource)
       , ([Text], Text)
       )
    -> Property
prop_listFoldCommutes
    ( caseParameters@(separator, mappingFunction, source)
        , input@(DT.concat -> text, _)
        ) =
        checkCoverage
            . anyFamilyCovers "the item fold" source
            . cover 47 (DT.elem separator text) "more than one item"
            . cover 32 (endedAfter itemsFold text) "ended"
            . cover 30 (rejectedAfter itemsFold text) "rejected"
            . cover
                45
                (mapChangesShown (map mapping) itemsFold pieces)
                "the map changes a list shown"
            . cover
                2.3
                (any joinsItems (fillingsShown itemsFold pieces))
                "the map makes two different items of a list shown equal"
            $ prop_foldsShowAlike
                fewerSplitsChecked
                ( \splitInput ->
                    listMappedCaseTables (caseParameters, splitInput)
                )
                (map mapping <$> itemsFold)
                (listFold separator (mapping <$> itemFold))
                input
      where
        -- The item fold, and its list.
        itemFold :: FillingFold Text
        itemFold = foldOfAny source
        itemsFold :: FillingFold [Text]
        itemsFold = listFold separator itemFold

        -- The map over the items.
        mapping :: Text -> Text
        mapping = applyRandom mappingFunction

        -- Whether the map makes two different items of a list equal.
        joinsItems :: [Text] -> Bool
        joinsItems items = length (nub (map mapping items)) < length (nub items)

        -- The pieces read.
        pieces :: [Text]
        pieces = inputPieces input

-- | 'validateFold' commutes with a map over the fillings it checks: a check
-- after the map, over the fold, shows what the check shows over the mapped
-- fold. Any fold, any function and any check (@lem:fold-map-commutes@ in
-- the metatheory, the instance with no map after the check).
prop_validateCheckAfterMap
    :: ( ( AnyFoldSource
         , RandomFunction Text Text
         , RandomFunction Text (Either Text Text)
         )
       , ([Text], Text)
       )
    -> Property
prop_validateCheckAfterMap
    ( caseParameters@(source, mappingFunction, checkFunction)
        , input@(DT.concat -> text, _)
        ) =
        checkCoverage
            . anyFamilyCovers "the fold" source
            . cover 32 (endedAfter holeFold text) "the fold has ended"
            . cover 15 checkRejectsEnd "the check rejects an ended filling"
            . cover
                47
                (mapChangesShown mapping holeFold pieces)
                "the map changes a filling shown"
            $ prop_foldsShowAlike
                fewerSplitsChecked
                ( \splitInput ->
                    checkAfterMapCaseTables (caseParameters, splitInput)
                )
                (validateFold (check . mapping) holeFold)
                (validateFold check (mapping <$> holeFold))
                input
      where
        -- The fold, the map over its fillings, and the check.
        holeFold :: FillingFold Text
        holeFold = foldOfAny source
        mapping :: Text -> Text
        mapping = applyRandom mappingFunction
        check :: Text -> Either Text Text
        check = applyRandom checkFunction

        -- The pieces read.
        pieces :: [Text]
        pieces = inputPieces input

        -- Whether the fold has ended with a filling whose map the check
        -- rejects, having read the text whole.
        checkRejectsEnd :: Bool
        checkRejectsEnd =
            maybe
                False
                (isLeft . check . mapping . fst)
                (fillingEnded (foldMore holeFold text))

-- | 'validateFold' commutes with a map over the fillings the check gives: a
-- map after 'validateFold' shows what the map inside the check shows. Any
-- fold, any function and any check (@lem:fold-map-commutes@ in the
-- metatheory, the instance with no map before the check).
prop_validateMapAfterCheck
    :: ( ( AnyFoldSource
         , RandomFunction Text Text
         , RandomFunction Text (Either Text Text)
         )
       , ([Text], Text)
       )
    -> Property
prop_validateMapAfterCheck
    ( caseParameters@(source, mappingFunction, checkFunction)
        , input@(DT.concat -> text, _)
        ) =
        checkCoverage
            . anyFamilyCovers "the fold" source
            . cover 15 (endedAfter checked text) "ended"
            . cover 26 (rejectedAfter checked text) "rejected"
            . cover
                28
                (mapChangesShown mapping checked pieces)
                "the map changes a checked filling shown"
            $ prop_foldsShowAlike
                fewerSplitsChecked
                ( \splitInput ->
                    mapAfterCheckCaseTables (caseParameters, splitInput)
                )
                (mapping <$> checked)
                (validateFold (fmap mapping . check) holeFold)
                input
      where
        -- The fold, the check, and the checked fold.
        holeFold, checked :: FillingFold Text
        holeFold = foldOfAny source
        checked = validateFold check holeFold
        check :: Text -> Either Text Text
        check = applyRandom checkFunction

        -- The map over the checked fillings.
        mapping :: Text -> Text
        mapping = applyRandom mappingFunction

        -- The pieces read.
        pieces :: [Text]
        pieces = inputPieces input

-- | The fold reads what the oracle reads.
prop_oracle
    :: forall number
     . (Eq number, Show number)
    => FillingFold number
    -> (Text -> Maybe number)
    -> Text
    -> Property
prop_oracle numberFold expected text =
    checkCoverage
        . cover 6 (isJust expectedValue) "accepted"
        . cover 18 (isNothing expectedValue) "rejected"
        $ eitherToMaybe (runFold numberFold text) === expectedValue
  where
    expectedValue :: Maybe number
    expectedValue = expected text

-- | Where a fold has got to: still reading, ended with its filling and the
-- text it hands back, or rejected.
data Stop filling = Reads | EndsWith filling Text | Rejects
    deriving (Eq, Show)

-- | Where a fold has got to.
stopOf :: FillingFold filling -> Stop filling
stopOf holeFold = case (fillingRejected holeFold, fillingEnded holeFold) of
    (Just _, _) -> Rejects
    (Nothing, Just (value, handedBack)) -> EndsWith value handedBack
    (Nothing, Nothing) -> Reads

-- | Where a fold should stop, given its oracle and whether a text can still
-- be completed: it reads while the text can be; then it ends at the longest
-- prefix the oracle reads, or rejects when there is none.
longestStop
    :: forall filling
     . (Text -> Maybe filling)
    -> (Text -> Bool)
    -> Text
    -> Stop filling
longestStop expected isViable text
    | isViable text = Reads
    | otherwise = case readings of
        (value, handedBack) : _ -> EndsWith value handedBack
        [] -> Rejects
  where
    readings :: [(filling, Text)]
    readings =
        [ (value, DT.drop prefixLength text)
        | prefixLength <- [DT.length text, DT.length text - 1 .. 0]
        , Just value <- [expected (DT.take prefixLength text)]
        ]

-- | The fold stops as soon as no text that follows can make a filling, where
-- the expectation says.
prop_promptStop
    :: forall filling
     . (Eq filling, Show filling)
    => FillingFold filling
    -> (Text -> Stop filling)
    -> Text
    -> Property
prop_promptStop holeFold expectedStop text =
    checkCoverage
        . cover 6 (stop == Reads) "can still make a filling"
        . cover 3 (isEnd stop) "ends"
        $ stopOf (foldMore holeFold text) === stop
  where
    stop :: Stop filling
    stop = expectedStop text

    isEnd :: Stop filling -> Bool
    isEnd EndsWith{} = True
    isEnd _ = False

-- | A fold whose step fails loudly once it has stopped: a @z@ rejects it
-- when nothing was read before, and ends it otherwise.
test_stoppedSkipsStep :: UnitTest (Maybe Text, Maybe (Text, Text))
test_stoppedSkipsStep =
    UnitTest
        { test_output =
            ( fillingRejected (foldMore (foldMore loudFold "z") "more")
            , fillingEnded (foldMore (foldMore loudFold "az") "more")
            )
        , test_result = (Just "z", Just ("a", "zmore"))
        }
  where
    -- The fold, with the text read so far, or why it is rejected.
    loudFold :: FillingFold Text
    loudFold =
        foldFilling @(Either Text Text)
            readCharacter
            result
            rejection
            (Right "")

    -- A z rejects the text; a step after stopping fails loudly.
    readCharacter :: Either Text Text -> Char -> Either Text Text
    readCharacter (Left _) _ = error "stepped after stopping"
    readCharacter (Right _) 'z' = Left "z"
    readCharacter (Right textSoFar) character =
        Right (DT.snoc textSoFar character)

    -- The text read, once it isn't empty.
    result :: Either Text Text -> Either Text Text
    result (Right textSoFar)
        | DT.null textSoFar = Left "expecting a character"
    result reading = reading

    -- A state is rejected once a z has come.
    rejection :: Either Text Text -> Maybe Text
    rejection = either Just (const Nothing)

-- | The property, with most numbers longer than one block of 19 digits.
coversLongNumbers :: Integer -> Property -> Property
coversLongNumbers integer =
    checkCoverage
        . cover 30 (abs integer >= 10 ^ (19 :: Int)) "more than 19 digits"

-- | Reading what 'fillingToText' prints gives the filling back.
prop_instanceRoundTrip
    :: forall filling
     . (HoleFilling Text filling, Show filling)
    => filling
    -> Property
prop_instanceRoundTrip filling =
    runFold (instanceFold @filling) (fillingToText @Text filling)
        === Right filling

--------------------------------------------------------------------------------
-- Unit tests

test_intMessages :: UnitTest [Either Text Int]
test_intMessages =
    UnitTest
        { test_output =
            map
                (runFold (instanceFold @Int))
                [ ""
                , "-"
                , "x"
                , "12x"
                , "99999999999999999999"
                , DT.pack (show (minBound :: Int))
                ]
        , test_result =
            [ Left "expecting '-' or a digit"
            , Left "expecting a digit"
            , Left "unexpected 'x', expecting '-' or a digit"
            , Left "unexpected 'x', expecting a digit"
            , Left "out of range for Int"
            , Right minBound
            ]
        }

test_doubleMessages :: UnitTest [Either Text Double]
test_doubleMessages =
    UnitTest
        { test_output =
            map
                (runFold (instanceFold @Double))
                ["1.", ".5", "1e", "--1", "1.5e-3", "1E+2"]
        , test_result =
            [ Left "expecting a digit"
            , Left "unexpected '.', expecting '-' or a digit"
            , Left "expecting '+', '-' or a digit"
            , Left "unexpected '-', expecting a digit"
            , Right 1.5e-3
            , Right 100
            ]
        }

test_naturalMessages :: UnitTest [Either Text Natural]
test_naturalMessages =
    UnitTest
        { test_output = map (runFold naturalFold) ["", "-", "-1", "1x", "007"]
        , test_result =
            [ Left "expecting a digit"
            , Left "unexpected '-', expecting a digit"
            , Left "unexpected '-', expecting a digit"
            , Left "unexpected 'x', expecting a digit"
            , Right 7
            ]
        }

test_int8Messages :: UnitTest [Either Text Int8]
test_int8Messages =
    UnitTest
        { test_output =
            map (runFold (boundedFold @Int8)) ["-128", "-129", "127", "128"]
        , test_result =
            [ Right minBound
            , Left "out of range for Int8"
            , Right maxBound
            , Left "out of range for Int8"
            ]
        }

test_word8Messages :: UnitTest [Either Text Word8]
test_word8Messages =
    UnitTest
        { test_output = map (runFold (boundedFold @Word8)) ["255", "256", "-0"]
        , test_result =
            [ Right maxBound
            , Left "out of range for Word8"
            , Left "unexpected '-', expecting a digit"
            ]
        }

-- | 19, 20, 38 and 39 digits: a full block, one digit past it, two full
-- blocks, and one digit past them.
test_integerBlocks :: UnitTest [Either Text Integer]
test_integerBlocks =
    UnitTest
        { test_output = map (runFold integerFold . DT.show) numbers
        , test_result = map Right numbers
        }
  where
    numbers :: [Integer]
    numbers =
        [ 10 ^ (19 :: Int) - 1
        , negate (10 ^ (19 :: Int))
        , 10 ^ (38 :: Int) - 1
        , 10 ^ (38 :: Int) + 12345
        ]

-- | Leading zeros fill a block, but the number stays in range.
test_leadingZeros :: UnitTest [Either Text Word8]
test_leadingZeros =
    UnitTest
        { test_output =
            map
                (runFold (boundedFold @Word8))
                [DT.replicate 40 "0" <> "255", DT.replicate 40 "0" <> "256"]
        , test_result = [Right maxBound, Left "out of range for Word8"]
        }

test_keywordMessages :: UnitTest [Either Text Int]
test_keywordMessages =
    UnitTest
        { test_output =
            map
                (runFold (keywordFold [("day", 1), ("days", 2), ("week", 7)]))
                ["", "wk", "da", "day", "days", "dayx", "daysx"]
        , test_result =
            [ Left "expecting 'd' or 'w'"
            , Left "unexpected 'k', expecting 'e'"
            , Left "expecting 'y'"
            , Right 1
            , Right 2
            , Left "unexpected 'x', expecting 's' or the end"
            , Left "unexpected 'x', expecting the end"
            ]
        }

test_boolMessages :: UnitTest [Either Text Bool]
test_boolMessages =
    UnitTest
        { test_output = map (runFold (instanceFold @Bool)) ["True", "true"]
        , test_result =
            [Right True, Left "unexpected 't', expecting 'F' or 'T'"]
        }

test_charMessages :: UnitTest [Either Text Char]
test_charMessages =
    UnitTest
        { test_output = map (runFold charFold) ["", "a", "ab"]
        , test_result =
            [ Left "expecting a character"
            , Right 'a'
            , Left "unexpected 'b', expecting the end"
            ]
        }

test_spanMessages :: UnitTest [Either Text Text]
test_spanMessages =
    UnitTest
        { test_output =
            map (runFold (spanFold "a letter" isAlpha)) ["", "ab", "ab1"]
        , test_result =
            [ Left "expecting a letter"
            , Right "ab"
            , Left "unexpected '1', expecting a letter"
            ]
        }

test_firstWins :: UnitTest (Either Text Int)
test_firstWins =
    UnitTest
        { test_output = runFold (keywordFold [("a", 1), ("b", 2), ("a", 3)]) "a"
        , test_result = Right 1
        }

test_noKeywords :: UnitTest (Maybe Text)
test_noKeywords =
    UnitTest
        { test_output = fillingRejected (keywordFold ([] :: [(Text, Int)]))
        , test_result = Just "no words to read"
        }

test_leftCounts :: UnitTest (Either Text Natural)
test_leftCounts =
    UnitTest
        { test_output =
            runFold (orFold naturalFold (keywordFold numberWords)) "1"
        , test_result = Right 1
        }

-- | 'eitherFold' over a left fold that shows a filling and then rejects:
-- reading @1000,@, the right fold ends at @100@, where the left fold shows
-- the filling 100, so the left filling is the end's value.
test_validatedLeftCounts :: UnitTest (Maybe (Either Natural Int8, Text))
test_validatedLeftCounts =
    UnitTest
        { test_output =
            fillingEnded
                ( foldMore
                    ( eitherFold
                        (validateFold atMost100 naturalFold)
                        (boundedFold @Int8)
                    )
                    "1000,"
                )
        , test_result = Just (Left 100, "0,")
        }

-- | 'validateFold' doesn't keep its fillings (@lem:library-folds-keep@ in
-- the metatheory): it shows the filling 10 at @10@, but rejects at
-- @1000,@, where the inner fold ends with 1000, which the check rejects.
test_validateDropsFilling :: UnitTest (Either Text Natural, Maybe Text)
test_validateDropsFilling =
    UnitTest
        { test_output =
            ( runFold validated "10"
            , fillingRejected (foldMore validated "1000,")
            )
        , test_result = (Right 10, Just "above 100")
        }
  where
    -- The check that accepts at most 100, over 'naturalFold'.
    validated :: FillingFold Natural
    validated = validateFold atMost100 naturalFold

-- | 'pairFold' needs its second fold to keep its fillings
-- (@lem:library-folds-keep@ in the metatheory): with the second fold of
-- 'test_validateDropsFilling', the pair shows @(1,10)@ at @1;10@, but
-- rejects at @1;1000,@.
test_pairDropsFilling
    :: UnitTest (Either Text (Natural, Natural), Maybe Text)
test_pairDropsFilling =
    UnitTest
        { test_output =
            ( runFold pairOfParts "1;10"
            , fillingRejected (foldMore pairOfParts "1;1000,")
            )
        , test_result = (Right (1, 10), Just "above 100")
        }
  where
    -- A natural number, then a natural number of at most 100.
    pairOfParts :: FillingFold (Natural, Natural)
    pairOfParts =
        pairFold ';' naturalFold (validateFold atMost100 naturalFold)

-- | 'listFold' need not keep its fillings, even when its item fold does
-- (@lem:library-folds-keep@ in the metatheory): over 'decimalFold', it
-- shows @[5]@ at @5@, but rejects at @5.,@, where the item @5.@ is neither
-- a filling nor ended when the separator comes.
test_listDropsFilling :: UnitTest (Either Text [Rational], Maybe Text)
test_listDropsFilling =
    UnitTest
        { test_output =
            ( runFold decimalList "5"
            , fillingRejected (foldMore decimalList "5.,")
            )
        , test_result = (Right [5], Just "expecting a digit")
        }
  where
    -- Decimals, separated by commas.
    decimalList :: FillingFold [Rational]
    decimalList = listFold ',' decimalFold

-- | 'listFold' keeps its fillings over an item fold that shows a filling
-- until it ends only on texts without the separator (@lem:list-fold-keeps@
-- in the metatheory). 'decimalFold' shows a filling at @5@ and a reason at
-- @5.@. With @.@ as the separator no item holds one, so the list shows
-- @[5]@ at @5@, and at @5.@ it has neither rejected nor ended.
test_listKeepsDecimals
    :: UnitTest
        ( Either Text [Rational]
        , Maybe Text
        , Maybe ([Rational], Text)
        )
test_listKeepsDecimals =
    UnitTest
        { test_output =
            ( runFold decimalList "5"
            , fillingRejected (foldMore decimalList "5.")
            , fillingEnded (foldMore decimalList "5.")
            )
        , test_result = (Right [5], Nothing, Nothing)
        }
  where
    -- Decimals, separated by points.
    decimalList :: FillingFold [Rational]
    decimalList = listFold '.' decimalFold

-- | 'listFold' needs its item fold to be lawful, not only to hold its
-- fillings (@lem:list-fold-keeps@ in the metatheory): over
-- 'endsBeforeNonDigits', which holds its fillings but rejects after an
-- end, the list shows @[1]@ at @1@, but rejects at @1,a,b@, where the item
-- @a@ has ended and its fold reads @,b@ on.
test_listNeedsLawfulItems :: UnitTest (Either Text [Natural], Maybe Text)
test_listNeedsLawfulItems =
    UnitTest
        { test_output =
            ( runFold itemList "1"
            , fillingRejected (foldMore itemList "1,a,b")
            )
        , test_result = (Right [1], Just "read on after its end")
        }
  where
    -- Items of the unlawful fold, separated by commas.
    itemList :: FillingFold [Natural]
    itemList = listFold ',' endsBeforeNonDigits

-- | What a fold shows at a text, and at a longer one: its whole readings
-- at both, and its end at the longer one. A fold that holds its fillings
-- (@def:holds-fillings@ in the metatheory) and shows a filling at the
-- text has ended at the longer one or shows a filling there.
fillingThenReason
    :: forall filling
     . FillingFold filling
    -> Text
    -> Text
    -> FillingThenReason filling
fillingThenReason holeFold text longerText =
    ( runFold holeFold text
    , fillingSoFar afterLonger
    , fillingEnded afterLonger
    )
  where
    -- The fold, having read the longer text.
    afterLonger :: FillingFold filling
    afterLonger = foldMore holeFold longerText

-- | What 'fillingThenReason' gives: the whole reading at a text, the whole
-- reading at a longer text, and the end there, for a fold whose fillings
-- are of type @filling@.
type FillingThenReason filling =
    (Either Text filling, Either Text filling, Maybe (filling, Text))

-- | 'decimalFold' need not hold its fillings (@lem:library-folds-hold@ in
-- the metatheory): it shows 5 at @5@, but at @5.@ a reason, without an
-- end.
test_decimalNeedNotHold
    :: UnitTest (FillingThenReason Rational)
test_decimalNeedNotHold =
    UnitTest
        { test_output = fillingThenReason decimalFold "5" "5."
        , test_result = (Right 5, Left "expecting a digit", Nothing)
        }

-- | 'realFloatFold' need not hold its fillings (@lem:library-folds-hold@
-- in the metatheory): it shows 5 at @5@, but at @5.@ a reason, without an
-- end.
test_realFloatNeedNotHold
    :: UnitTest (FillingThenReason Double)
test_realFloatNeedNotHold =
    UnitTest
        { test_output = fillingThenReason (realFloatFold @Double) "5" "5."
        , test_result = (Right 5, Left "expecting a digit", Nothing)
        }

-- | 'clockFold' need not hold its fillings (@lem:library-folds-hold@ in
-- the metatheory): it shows 5 at @5@, but at @5:@ a reason, without an
-- end.
test_clockNeedNotHold
    :: UnitTest (FillingThenReason Natural)
test_clockNeedNotHold =
    UnitTest
        { test_output = fillingThenReason clockFold "5" "5:"
        , test_result = (Right 5, Left "expecting a digit from 0 to 5", Nothing)
        }

-- | 'keywordFold' need not hold its fillings when a text between two of
-- its words is not a word (@lem:library-folds-hold@ in the metatheory):
-- over @a@ and @abc@, it shows the first at @a@, but at @ab@ a reason,
-- without an end.
test_keywordNeedNotHold
    :: UnitTest (FillingThenReason Int)
test_keywordNeedNotHold =
    UnitTest
        { test_output =
            fillingThenReason (keywordFold [("a", 1), ("abc", 3)]) "a" "ab"
        , test_result = (Right 1, Left "expecting 'c'", Nothing)
        }

-- | 'wholeFold' need not hold its fillings when its parser rejects a text
-- that begins with one it accepts (@lem:library-folds-hold@ in the
-- metatheory): with 'naturalFold''s whole reading as the parser, it shows
-- 5 at @5@, but at @5a@ a reason, without an end.
test_wholeNeedNotHold
    :: UnitTest (FillingThenReason Natural)
test_wholeNeedNotHold =
    UnitTest
        { test_output =
            fillingThenReason (wholeFold (runFold naturalFold)) "5" "5a"
        , test_result =
            (Right 5, Left "unexpected 'a', expecting a digit", Nothing)
        }

-- | 'pairFold' need not hold its fillings when its second fold doesn't
-- (@lem:library-folds-hold@ in the metatheory): with 'decimalFold' second,
-- it shows @(1,5)@ at @1;5@, but at @1;5.@ a reason, without an end.
test_pairNeedNotHold
    :: UnitTest (FillingThenReason (Natural, Rational))
test_pairNeedNotHold =
    UnitTest
        { test_output =
            fillingThenReason
                (pairFold ';' naturalFold decimalFold)
                "1;5"
                "1;5."
        , test_result = (Right (1, 5), Left "expecting a digit", Nothing)
        }

-- | 'listFold' need not hold its fillings, even over an item fold that
-- holds them (@lem:library-folds-hold@ in the metatheory): over
-- 'naturalFold', it shows @[1]@ at @1@, but at @1,@ a reason, without an
-- end, as the item after the separator is empty.
test_listNeedNotHold
    :: UnitTest (FillingThenReason [Natural])
test_listNeedNotHold =
    UnitTest
        { test_output = fillingThenReason (listFold ',' naturalFold) "1" "1,"
        , test_result = (Right [1], Left "expecting a digit", Nothing)
        }

test_bothReasons :: UnitTest (Either Text Natural)
test_bothReasons =
    UnitTest
        { test_output = runFold (orFold naturalFold (keywordFold units)) "dx"
        , test_result =
            Left
                "unexpected 'd', expecting a digit; \
                \unexpected 'x', expecting 'a'"
        }

test_pairMessages :: UnitTest [Either Text (Natural, Natural)]
test_pairMessages =
    UnitTest
        { test_output =
            map
                (runFold (pairFold ' ' naturalFold (keywordFold units)))
                ["4 week", "4", " week", "4x week", "4 weeks"]
        , test_result =
            [ Right (4, 7)
            , Left "expecting ' '"
            , Left "expecting a digit"
            , Left "unexpected 'x', expecting a digit"
            , Left "unexpected 's', expecting the end"
            ]
        }

test_listMessages :: UnitTest [Either Text [Natural]]
test_listMessages =
    UnitTest
        { test_output =
            map (runFold (listFold ',' naturalFold)) ["1,2,3", "", "1,", "1,,3"]
        , test_result =
            [ Right [1, 2, 3]
            , Left "expecting a digit"
            , Left "expecting a digit"
            , Left "expecting a digit"
            ]
        }

test_decimalMessages :: UnitTest [Either Text Rational]
test_decimalMessages =
    UnitTest
        { test_output =
            map
                (runFold decimalFold)
                ["102.5", "-0.25", "007", "5.", ".5", "1e3", "-", longDecimal]
        , test_result =
            [ Right 102.5
            , Right (-0.25)
            , Right 7
            , Left "expecting a digit"
            , Left "unexpected '.', expecting '-' or a digit"
            , Left "unexpected 'e', expecting a digit or '.'"
            , Left "expecting a digit"
            , Right (12345678901234567890123 + 1 / 10 ^ (25 :: Int))
            ]
        }
  where
    -- 23 digits before the point and 25 after it, across three blocks.
    longDecimal :: Text
    longDecimal = "12345678901234567890123.0000000000000000000000001"

test_clockMessages :: UnitTest [Either Text Natural]
test_clockMessages =
    UnitTest
        { test_output =
            map
                (runFold clockFold)
                [ "1:30:05"
                , "90"
                , "0:05"
                , ""
                , "x"
                , "1x"
                , "1:60"
                , "1:3"
                , "1:300"
                , "1:30:05:00"
                ]
        , test_result =
            [ Right 5405
            , Right 90
            , Right 5
            , Left "expecting a digit"
            , Left "unexpected 'x', expecting a digit"
            , Left "unexpected 'x', expecting a digit or ':'"
            , Left "unexpected '6', expecting a digit from 0 to 5"
            , Left "expecting a digit"
            , Left "unexpected '0', expecting ':' or the end"
            , Left "unexpected ':', expecting the end"
            ]
        }
