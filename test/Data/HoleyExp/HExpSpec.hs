{-# LANGUAGE TypeApplications #-}

{- |
Module      : HExpSpec
Description : Testing spec for the holey expressions API
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

Various properties of the holey-expressions API.
-}
module Data.HoleyExp.HExpSpec (spec) where

{- FOURMOLU_DISABLE -}
import Control.Monad          (foldM,
                               mfilter)
import Data.Char              (isAlpha,
                               isAscii,
                               isDigit,
                               isSpace,
                               toLower,
                               toUpper)
import Data.HoleyExp.Text
import Data.List              (find,
                               findIndex,
                               group,
                               inits,
                               isSubsequenceOf,
                               nub,
                               sort,
                               stripPrefix,
                               tails,
                               transpose)
import Data.Maybe             (fromMaybe,
                               isJust,
                               isNothing,
                               listToMaybe,
                               mapMaybe)
import Data.Text              qualified as DT
import Data.Tuple             (swap)
import Numeric.Natural        (Natural)
import Test.QuickCheck.HExp   (atRandomSize,
                               genHoleIndex,
                               genInjectiveRenaming,
                               genLinear,
                               genLinearDelimited,
                               genPluggedHExp,
                               genReachable,
                               genSomePluggedHExp,
                               hasTopBitSet,
                               topBitIndex)
import Test.Helpers           (ForbiddenCharacters (..),
                               Kind (..),
                               KindChange (..),
                               MatchInputSource (..),
                               MatchRun (..),
                               PrefixEnd,
                               RandomChunksFold,
                               RandomMachine,
                               UnitTest (..),
                               agreeingUntilEnded,
                               changeKind,
                               chunkTexts,
                               delimitedFold,
                               delimitedFolds,
                               delimitedOrRandom,
                               delimiters,
                               describeRandomFold,
                               expParts,
                               feedAll,
                               feedPieces,
                               firstEmptyAmbiguous,
                               firstForbidden,
                               forbidNothing,
                               forbidZ,
                               genMatchRun,
                               genReachableRendering,
                               guardedFold,
                               hasEmptyRun,
                               hasPluggedHole,
                               holeChoiceTables,
                               holeDelimiter,
                               isEmptyPart,
                               kindOf,
                               machineFold,
                               machineStateRecurs,
                               machineTables,
                               markedOccurrences,
                               matchRunFolds,
                               matchRunResult,
                               matchRunTables,
                               occurrences,
                               parseTest,
                               prefixFoldOf,
                               prefixTestTables,
                               randomChunksFoldOf,
                               rejectForbidden,
                               rejectingAlways,
                               renameIndices,
                               runHasRandomFold,
                               schemaPieces,
                               shrinkForbidden,
                               shrinkMatchRun,
                               shrinkPart,
                               shrinkSchema,
                               testParseHExp,
                               test_case,
                               undelimitedHoles)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Arbitrary (arbitrary, shrink),
                               Gen,
                               NonNegative (..),
                               Property,
                               Testable (property),
                               checkCoverage,
                               choose,
                               classify,
                               conjoin,
                               counterexample,
                               cover,
                               elements,
                               forAll,
                               forAllShrink,
                               forAllShrinkShow,
                               frequency,
                               generate,
                               listOf,
                               oneof,
                               property,
                               scale,
                               shrinkList,
                               sized,
                               sublistOf,
                               suchThat,
                               suchThatMap,
                               total,
                               (.&&.),
                               (===))
import Test.QuickCheckHelpers (Check,
                               RandomFunction,
                               applyRandom,
                               atLeast,
                               covering,
                               everySplitChecked,
                               fewerSplitsChecked,
                               forDrawnAndListedSplits,
                               forSplitsToCheck,
                               genAlphabetOrAnyText,
                               genAnyText,
                               genBiasedText,
                               genRandomFunction,
                               genSplits,
                               genTextCharacter,
                               inThreeOrMorePieces,
                               inUnequalPieces,
                               isSurrogate,
                               mostSplitsChecked,
                               onSomeSplit,
                               showWithTables,
                               shrinkingStaysInside,
                               withAnEmptyPiece)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        describe "composition" $ do
            prop "associativity"
                $ checkCoverage
                $ forAll genReachableTriple prop_associativeCompose
            prop "identity"
                $ checkCoverage
                $ forAll genReachable prop_identityCompose
        describe "render" $ do
            prop "show parses back to it when every hole is plugged" $
                forAll genPluggedHExp prop_renderShow
            prop "FilledAsHole: Just iff no empty or filled holes" $
                forAll genSomePluggedHExp prop_renderFilledAsHole
            prop "FilledAsPlugged: Just iff no empty holes" $
                forAll genSomePluggedHExp prop_renderFilledAsPlugged
            prop "renderWith agrees with render (FilledAsHole)" $
                forAll genSomePluggedHExp (prop_renderWithAgrees FilledAsHole)
            prop "renderWith agrees with render (FilledAsPlugged)"
                $ forAll genSomePluggedHExp
                $ prop_renderWithAgrees FilledAsPlugged
        describe "hole kinds" $ do
            prop "each index has exactly one kind" $
                forAllPairs prop_kindsDisjoint
            prop "the right side decides a shared index" $
                forAllPairs prop_rightWins
            prop "the left side keeps an index the right lacks" $
                forAllPairs prop_leftSurvives
            prop "a plugged hole is a committed filled hole" $
                prop_pluggedCommit
            prop "allHoles is every index in the structure, each once" $
                forAll genReachable prop_allHoles
            prop "emptyHoles ascends" $
                forAll genReachable prop_emptyHolesAscend
        describe "equality" $ do
            prop "filling then emptying a hole changes nothing" $
                forAll genReachable prop_fillThenEmpty
            prop "emptying then refilling a hole changes nothing" $
                forAll genReachable prop_emptyThenRefill
        describe "normalize" $ do
            prop "normalize keeps the expression equal" $
                forAll genReachable prop_normalizeEqual
            prop "normalize leaves no two empty holes adjacent in a run" $
                forAll genReachable prop_normalizeNoEmptyRun
            prop "normalize drops exactly the empty holes after an empty hole" $
                forAll genReachable prop_normalizeDropsStretches
            prop "normalize is idempotent" $
                forAll genReachable prop_normalizeIdempotent
            prop "normalize resolves ambiguity and adds none" $
                forAll genNormalizeAmbiguityInput prop_normalizeAmbiguity
        describe "decompose" $ do
            prop "the expression after the first run keeps its hole kinds" $
                forAll genReachable prop_decomposeKinds
        describe "plugging" $ do
            prop "plugSome plugs exactly the empty holes its function fills" $
                forAll genReachable prop_plugSomePlugsChosen
            prop "plugSome agrees with plugAll when every hole gets a filling" $
                forAll genReachable prop_plugSomeAgreesWithPlugAll
            prop "plugAll plugs every empty hole or fails" $
                forAll genReachable prop_plugAllPlugsEveryOrFails
            prop "commitAll plugs exactly the filled holes" $
                forAll genReachable prop_commitAllPlugsFilled
        describe "incremental matching" $ do
            prop "each index has one kind along the way" $
                prop_matchKindsDisjoint
            prop "the schema view is the schema with holes filled" $
                prop_schemaViewShape
            prop "the schema view agrees with the prefix view" $
                prop_viewsAgree
            prop "every text fed to a fold is a suffix of a piece" $
                prop_fedTextsArePieceSuffixes
            prop "early failure agrees with a whole-text parse" $
                prop_earlyFailure
            prop "a rejection fails the match on its step" prop_rejectsOnItsStep
            prop "a rejecting fold fails the match at its hole" $
                prop_rejectingFold
            prop "a literal read in pieces" prop_literalInPieces
            prop "an empty hole read in pieces" prop_holeInPieces
        describe "schemas" $ do
            prop "repeatedHoles agrees with the hole occurrences" $
                forAll genReachable prop_repeatedOracle
            prop "genLinear is linear" $
                forAll genLinear prop_genLinear
            prop
                "ambiguousHoles agrees with the matcher"
                prop_ambiguousMatcher
            prop
                "a delimited schema matches with no ambiguous hole"
                prop_delimitedMatches
            prop "the matcher recovers fillings, however input is split" $
                prop_roundTrip
            prop "every proper prefix of an input is partial" $
                prop_prefixPartial
            prop "repeated holes of a composition" $
                forAllPairs prop_repeatedCompose
            prop "matching commutes with renaming" prop_matchRenamed
            prop
                "without ambiguous holes, == is a renaming and matches alike"
                prop_equalIsRenaming
            prop "genFilledInput is non-trivial" prop_filledInputNonTrivial
            prop
                "a cut filling ends where its delimiter starts"
                prop_cutEndsAtDelimiter
        describe "shrinking" $ do
            prop "a shrunk delimited input still gives back its fillings" $
                prop_shrunkDelimitedInput
            prop "a shrunk rejecting case still fails at its hole" $
                prop_shrunkRejectingCase
            prop "a shrunk ambiguous case still fails at its hole" $
                prop_shrunkAmbiguousCase
        describe "text types" $ do
            prop "the text laws hold at Text" $
                prop_textLaws
                    (arbitrary :: Gen Text)
                    [atLeast 45 "two non-empty texts" bothNonEmpty]
            prop "the text laws hold at String" $
                prop_textLaws
                    genStringWithSurrogates
                    [ atLeast 45 "two non-empty texts" bothNonEmpty
                    , atLeast 32 "holds a surrogate" holdsSurrogate
                    , atLeast 17 "holds no surrogate" (not . holdsSurrogate)
                    ]
        describe "showAST" $ do
            prop "showAST is total" $
                forAll genReachable prop_showASTTotal
    describe "Unit Tests:" $ do
        describe "Parsing:" $ do
            describe "Holes:" $ do
                test_case "no index" test_parseFail1
                test_case "negative index" test_parseFail2
                test_case "no opening paren" test_parseFail3
                test_case "no closing paren" test_parseFail4
                test_case "non-escaped paren" test_parseFail5
                test_case "non-escaped backslash" test_parseFail6
                test_case "filling in unit hole" test_parseFail7
                test_case "an index up to maxBound" test_parseIndexBounds
        describe "renderWith:" $ do
            test_case "an empty hole" test_renderWithEmpty
            test_case "a filled hole, in both modes" test_renderWithFilled
            test_case "the placeholder gets the index" test_renderWithIndex
            test_case "holes across runs, in order" test_renderWithAcrossRuns
        describe "Schemas:" $ do
            test_case "a plugged hole delimits" test_schemaPlugged
            test_case "an empty-text filled hole is skipped" test_schemaSkip
            test_case "one ambiguous hole in the middle" test_schemaMiddle
            test_case "two ambiguous holes, in order" test_schemaTwo
            test_case "repeats across kinds" test_schemaRepeats
            test_case "an empty run is one hole for ==, not the matcher" $
                test_eqMatchBoundary
            test_case "a later empty index is ambiguous for ==" $
                test_eqMatchLaterRepeat
        describe "Plugged holes:" $ do
            test_case "plugged gives one plugged hole" test_pluggedHole
            test_case "a plugged hole renders" test_pluggedRender
        describe "Plugging:" $ do
            test_case "plugSome gives its function the empty holes ascending" $
                test_plugSomeAscending
        describe "Composition:" $ do
            test_case "empty then filled" test_emptyThenFilled
            test_case "filled then empty" test_filledThenEmpty
            test_case "large indices keep their own kinds" $
                test_largeIndicesKeepKinds
            test_case "empty holes ascend, past the top bit" $
                test_emptyHolesAscend
        describe "Equality:" $ do
            test_case "hole order matters" test_eqOrder
            test_case "indices up to renaming" test_eqRename
            test_case "shared indices matter" test_eqSharing
            test_case "a repeated empty hole is one hole" test_eqRepeat
            test_case "consecutive empty holes are one" test_eqEmptyRun
            test_case "normalize reads a stretch of empty holes as one" $
                test_normalizeMatch
        describe "Decompose:" $ do
            test_case "the expression after the first run can be a chunk" $
                test_decomposeChunk
        describe "Incremental matching:" $ do
            test_case "a repeated index, same text" test_matchRepeatSame
            test_case "a repeated index, other text" test_matchRepeatOther
            test_case "a repeated index after a failure" test_matchRepeatPartial
            test_case "a repeated index as delimiter" test_matchRepeatDelim
            test_case "a rejected filling names hole 2" test_matchRejectSecond
            test_case "a rejected filling names hole 1" test_matchRejectFirst
            test_case "each hole has its own fold" test_matchFoldPerHole
            test_case "a hole with no fold fails when reached" $
                test_matchNoFoldForHole
            test_case "finished too early names no hole" test_matchEndEarly
            test_case "the schema view and the prefix view" $
                test_matchSchemaView
            test_case "a number hole stops at once on a letter" $
                test_matchRejectsAtOnce
        describe "The fold decides where its hole ends:" $ do
            test_case "a quoted name may hold the delimiter" test_quotedName
            test_case "the longest reading ends the hole" test_createEnds
            test_case "a complete hole that may read on is partial" $
                test_createPartial
            test_case "free text reads to the end" test_freeTextReadsOn
        describe "Cutting a filling before its delimiter:" $ do
            it "an occurrence that runs into the appended delimiter" $
                generate (genEndingBefore "aa" (pure "xa"))
                    `shouldReturn` "x"
            it "part of the delimiter is kept" $
                generate (genEndingBefore "ab" (pure "xa"))
                    `shouldReturn` "xa"
            it "the first occurrence decides" $
                generate (genEndingBefore "ab" (pure "xabyab"))
                    `shouldReturn` "x"
            it "the empty delimiter cuts nothing" $
                generate (genEndingBefore "" (pure "abc"))
                    `shouldReturn` "abc"
        describe "showAST:" $ do
            test_case "a chunk, escaped" test_showASTChunk
            test_case "every kind of hole" test_showASTKinds
            test_case "a run is shown unmerged" test_showASTRun

-- | Three public expressions, for a law over three operands.
genReachableTriple :: Gen (HExp Text Text, HExp Text Text, HExp Text Text)
genReachableTriple = (,,) <$> genReachable <*> genReachable <*> genReachable

-- | Composition is associative, up to '=='.
prop_associativeCompose
    :: (HExp Text Text, HExp Text Text, HExp Text Text) -> Property
prop_associativeCompose (first, second, third) =
    cover 35 sharedIndex "an index defined in two operands"
        . cover 10 (null (allHoles second)) "the middle operand has no hole"
        $ first +> (second +> third) === (first +> second) +> third
  where
    -- Whether two of the operands define a common index, so that the
    -- right one of them decides its kind.
    sharedIndex :: Bool
    sharedIndex =
        or
            [ any (`elem` allHoles right) (allHoles left)
            | (left, right) <- operandPairs
            ]

    -- Each pair of operands, the left one first.
    operandPairs :: [(HExp Text Text, HExp Text Text)]
    operandPairs = [(first, second), (second, third), (first, third)]

-- | 'mempty' is a unit of composition on both sides, up to '=='.
prop_identityCompose :: HExp Text Text -> Property
prop_identityCompose expression =
    cover 25 (hasPluggedHole expression) "has a plugged hole" $
        (mempty +> expression === expression)
            .&&. (expression +> mempty === expression)

prop_renderShow :: HExp Text Text -> Property
prop_renderShow e =
    agrees FilledAsHole .&&. agrees FilledAsPlugged
  where
    agrees :: FilledAs -> Property
    agrees m = expected m === Just (parseHExp (DT.pack (show e)))

    expected :: FilledAs -> Maybe (Either Text (HExp Text Text))
    expected m = Right . chunk <$> render m e

-- | Checks that both outcomes of 'render' are exercised.
coverRender :: Maybe Text -> Bool -> Property
coverRender r p =
    checkCoverage
        . cover 20 (isJust r) "renders"
        . cover 20 (isNothing r) "does not render"
        $ isJust r === p

prop_renderFilledAsHole :: HExp Text Text -> Property
prop_renderFilledAsHole e =
    coverRender (render FilledAsHole e) $
        null (emptyHoles e) && null (filledHoles e)

prop_renderFilledAsPlugged :: HExp Text Text -> Property
prop_renderFilledAsPlugged e =
    coverRender (render FilledAsPlugged e) $
        null (emptyHoles e)

-- | Where 'render' gives text, 'renderWith' gives the same text.
prop_renderWithAgrees :: FilledAs -> HExp Text Text -> Text -> Property
prop_renderWithAgrees m e x =
    checkCoverage
        . cover 20 (isJust r) "renders"
        $ maybe (property True) (renderWith m placeholder e ===) r
  where
    r :: Maybe Text
    r = render m e

    placeholder :: HoleIndex -> Text
    placeholder holeIndex = x <> DT.show holeIndex

-- | The program schema, with the given hole.
newProgram :: HExp Text Text -> HExp Text Text
newProgram h = "new " +> h +> " program"

test_renderWithEmpty :: UnitTest Text
test_renderWithEmpty =
    UnitTest
        { test_output = renderWith FilledAsHole (const "_") e
        , test_result = "new _ program"
        }
  where
    e :: HExp Text Text
    e = newProgram (empty 1)

test_renderWithFilled :: UnitTest (Text, Text)
test_renderWithFilled =
    UnitTest
        { test_output = (with FilledAsHole, with FilledAsPlugged)
        , test_result = ("new _ program", "new 4 week program")
        }
  where
    with :: FilledAs -> Text
    with m = renderWith m (const "_") (newProgram (filled 1 "4 week"))

test_renderWithIndex :: UnitTest Text
test_renderWithIndex =
    UnitTest
        { test_output = renderWith FilledAsHole placeholder e
        , test_result = "from $1 to $2"
        }
  where
    placeholder :: HoleIndex -> Text
    placeholder holeIndex = "$" <> DT.show holeIndex

    e :: HExp Text Text
    e = "from " +> empty 1 +> " to " +> empty 2

-- | 'renderWith' joins chunks and holes across runs in reading order,
-- with the placeholder for empty holes and, under 'FilledAsHole', filled
-- ones.
test_renderWithAcrossRuns :: UnitTest Text
test_renderWithAcrossRuns =
    UnitTest
        { test_output = renderWith FilledAsHole placeholder acrossRuns
        , test_result = "a<1><2>bp<4>"
        }
  where
    -- A hole's index in angle brackets.
    placeholder :: HoleIndex -> Text
    placeholder holeIndex = "<" <> DT.show holeIndex <> ">"

    -- Two runs: an empty and a filled hole, then a plugged and an empty
    -- hole.
    acrossRuns :: HExp Text Text
    acrossRuns =
        "a" +> empty 1 +> filled 2 "f" +> "b" +> plugged 3 "p" +> empty 4

-- | Runs a property over two reachable expressions, which often share an
-- index.
forAllPairs :: (HExp Text Text -> HExp Text Text -> Property) -> Property
forAllPairs pairProperty =
    forAll genReachable $ \expLeft ->
        forAll genReachable $ \expRight ->
            checkCoverage
                . cover 22 (sharesIndex expLeft expRight) "shared"
                . cover
                    12
                    (hasPluggedHole expLeft && hasPluggedHole expRight)
                    "both plugged"
                $ pairProperty expLeft expRight
  where
    -- Whether the two expressions have an index in common.
    sharesIndex :: HExp Text Text -> HExp Text Text -> Bool
    sharesIndex expLeft expRight =
        any (`elem` allHoles expLeft) (allHoles expRight)

prop_kindsDisjoint :: HExp Text Text -> HExp Text Text -> Property
prop_kindsDisjoint e1 e2 =
    disjointKinds e1 .&&. disjointKinds e2 .&&. disjointKinds (e1 +> e2)

prop_rightWins :: HExp Text Text -> HExp Text Text -> Property
prop_rightWins e1 e2 =
    conjoin [kindOf (e1 +> e2) i === kindOf e2 i | i <- allHoles e2]

prop_leftSurvives :: HExp Text Text -> HExp Text Text -> Property
prop_leftSurvives e1 e2 =
    conjoin
        [ kindOf (e1 +> e2) i === kindOf e1 i
        | i <- allHoles e1
        , i `notElem` allHoles e2
        ]

-- | A plugged hole is a committed filled hole, also after a reachable
-- expression that may share its index. The index is one of the
-- expression's, or any index ('genHoleIndex'): small, sized or near the
-- top bit.
prop_pluggedCommit :: Property
prop_pluggedCommit =
    forAll genReachable $ \expression ->
        forAll (genIndexFor expression) $ \holeIndex ->
            forAll (arbitrary :: Gen Text) $ \filling ->
                checkCoverage
                    . indexCovers expression holeIndex
                    $ commit (expression +> filled holeIndex filling) holeIndex
                        === Just (expression +> plugged holeIndex filling)
  where
    -- The minimums for the index: one the expression has, a fresh one, and
    -- one with its top bit set.
    indexCovers :: HExp Text Text -> HoleIndex -> Property -> Property
    indexCovers expression holeIndex =
        cover 24 (holeIndex `elem` allHoles expression) "an index it has"
            . cover 22 (holeIndex `notElem` allHoles expression) "a fresh index"
            . cover 10 (hasTopBitSet holeIndex) "a large index"

    -- One of the expression's indices, if it has one, or any index.
    genIndexFor :: HExp Text Text -> Gen HoleIndex
    genIndexFor expression =
        oneof (genHoleIndex : [elements holeIndices | not (null holeIndices)])
      where
        -- The expression's indices.
        holeIndices :: [HoleIndex]
        holeIndices = allHoles expression

-- | Every index in the structure, each once.
prop_allHoles :: HExp Text Text -> Property
prop_allHoles e =
    checkCoverage
        . cover 20 (length (allHoles e) >= 3) "3+ holes"
        $ sort (allHoles e) === sort (nub (occurrences e))
            .&&. nub (allHoles e) === allHoles e

-- | The empty holes come in strictly ascending order.
prop_emptyHolesAscend :: HExp Text Text -> Property
prop_emptyHolesAscend expr =
    checkCoverage
        . cover 22 (length emptyIndices >= 2) "2+ empty holes"
        $ counterexample (show emptyIndices)
        $ and (zipWith (<) emptyIndices (drop 1 emptyIndices))
  where
    emptyIndices :: [HoleIndex]
    emptyIndices = emptyHoles expr

-- | plugSome plugs exactly the chosen empty holes. The chosen indices come
-- from every hole, so that filled and plugged holes are offered too.
prop_plugSomePlugsChosen :: HExp Text Text -> Property
prop_plugSomePlugsChosen expression =
    forAll (genChosenFillings expression) $ \chosenFillings ->
        let chosenIndices :: [HoleIndex]
            chosenIndices = map fst chosenFillings

            pluggedNow :: [HoleIndex]
            pluggedNow = filter (`elem` chosenIndices) (emptyHoles expression)

            result :: HExp Text Text
            result =
                plugSome
                    expression
                    (\_ holeIndex -> lookup holeIndex chosenFillings)

            expectedPlug :: HoleIndex -> Maybe Text
            expectedPlug holeIndex
                | holeIndex `elem` pluggedNow = lookup holeIndex chosenFillings
                | otherwise = holePlug expression holeIndex
         in checkCoverage
                . cover 22 (not (null pluggedNow)) "some hole plugged"
                . cover
                    23
                    (length pluggedNow < length (emptyHoles expression))
                    "some empty hole left"
                . cover
                    38
                    (any (`notElem` emptyHoles expression) chosenIndices)
                    "a filled or plugged hole offered"
                $ emptyHoles result
                    === filter (`notElem` chosenIndices) (emptyHoles expression)
                    .&&. filledHoles result === filledHoles expression
                    .&&. pluggedHoles result
                        === sort (pluggedHoles expression <> pluggedNow)
                    .&&. map (holePlug result) (pluggedHoles result)
                        === map expectedPlug (pluggedHoles result)

-- | A random filling for each index.
genFillingsFor :: [HoleIndex] -> Gen [(HoleIndex, Text)]
genFillingsFor = traverse (\holeIndex -> (,) holeIndex <$> arbitrary)

-- | Some of an expression's holes, of every kind, each with a random
-- filling.
genChosenFillings :: HExp Text Text -> Gen [(HoleIndex, Text)]
genChosenFillings expression =
    sublistOf (allHoles expression) >>= genFillingsFor

-- | An expression's empty and filled holes, and each plugged hole with its
-- plug.
holeSummary
    :: HExp Text Text -> ([HoleIndex], [HoleIndex], [(HoleIndex, Maybe Text)])
holeSummary expression =
    ( emptyHoles expression
    , filledHoles expression
    , map
        (\holeIndex -> (holeIndex, holePlug expression holeIndex))
        (pluggedHoles expression)
    )

-- | With no filled holes and a filling for every index, plugAll succeeds
-- and agrees with plugSome.
prop_plugSomeAgreesWithPlugAll :: HExp Text Text -> Property
prop_plugSomeAgreesWithPlugAll expression =
    checkCoverage
        . cover 32 (not (null (emptyHoles committed))) "an empty hole to plug"
        $ plugAll committed fillingOf === Just (plugSome committed fillingOf)
  where
    committed :: HExp Text Text
    committed = commitAll expression

    fillingOf :: [HoleIndex] -> HoleIndex -> Maybe Text
    fillingOf _ holeIndex = Just (DT.show holeIndex)

-- | plugAll succeeds, plugging like plugSome, exactly when the expression
-- has no filled hole and the function gives every empty hole a filling.
prop_plugAllPlugsEveryOrFails :: HExp Text Text -> Property
prop_plugAllPlugsEveryOrFails expression =
    forAll (elements [expression, commitAll expression]) $ \base ->
        forAll (genPlugFillings base) $ \fillings ->
            let plugFunction :: [HoleIndex] -> HoleIndex -> Maybe Text
                plugFunction _ holeIndex = lookup holeIndex fillings

                hasFilledHole :: Bool
                hasFilledHole = not (null (filledHoles base))

                missingFilling :: Bool
                missingFilling =
                    any (`notElem` map fst fillings) (emptyHoles base)

                expected :: Maybe (HExp Text Text)
                expected
                    | hasFilledHole || missingFilling = Nothing
                    | otherwise = Just (plugSome base plugFunction)

                result :: Maybe (HExp Text Text)
                result = plugAll base plugFunction
             in checkCoverage
                    . cover
                        14
                        (isJust expected && not (null (emptyHoles base)))
                        "every empty hole plugged"
                    . cover
                        7
                        (not hasFilledHole && missingFilling)
                        "an empty hole without a filling"
                    . cover 17 hasFilledHole "a filled hole"
                    $ fmap holeSummary result === fmap holeSummary expected
                        .&&. result === expected
  where
    genPlugFillings :: HExp Text Text -> Gen [(HoleIndex, Text)]
    genPlugFillings base =
        oneof [genFillingsFor (allHoles base), genChosenFillings base]

-- | commitAll plugs every filled hole with its filling, and leaves the other
-- holes as they are.
prop_commitAllPlugsFilled :: HExp Text Text -> Property
prop_commitAllPlugsFilled expression =
    checkCoverage
        . cover
            32
            (not (null (filledHoles expression)))
            "a filled hole committed"
        $ emptyHoles committed === emptyHoles expression
            .&&. filledHoles committed === []
            .&&. pluggedHoles committed
                === sort (pluggedHoles expression <> filledHoles expression)
            .&&. map (holePlug committed) (filledHoles expression)
                === map (fillingInHole expression) (filledHoles expression)
            .&&. map (holePlug committed) (pluggedHoles expression)
                === map (holePlug expression) (pluggedHoles expression)
  where
    committed :: HExp Text Text
    committed = commitAll expression

test_plugSomeAscending :: UnitTest ([Maybe Text], [HoleIndex])
test_plugSomeAscending =
    UnitTest
        { test_output = (map (holePlug result) [1, 3], filledHoles result)
        , test_result = ([Just "[1,3]", Just "[1,3]"], [2])
        }
  where
    result :: HExp Text Text
    result =
        plugSome
            (empty 3 +> chunk "x" +> empty 1 +> filled 2 "f")
            (\emptyIndices _ -> Just (DT.show emptyIndices))

test_pluggedHole :: UnitTest ([HoleIndex], Maybe Text, [HoleIndex], [HoleIndex])
test_pluggedHole =
    UnitTest
        { test_output = (pluggedHoles e, holePlug e 1, emptyHoles e, filled')
        , test_result = ([1], Just "a", [], [])
        }
  where
    e :: HExp Text Text
    e = plugged 1 "a"

    filled' :: [HoleIndex]
    filled' = filledHoles e

test_pluggedRender :: UnitTest (Maybe Text)
test_pluggedRender =
    UnitTest
        { test_output = render FilledAsHole e
        , test_result = Just "xay"
        }
  where
    e :: HExp Text Text
    e = "x" +> plugged 1 "a" +> "y"

-- | The holes of index 1: empty indices, filled indices, and its filling.
holeView :: HExp Text Text -> ([HoleIndex], [HoleIndex], Maybe Text)
holeView e = (emptyHoles e, filledHoles e, fillingInHole e 1)

test_emptyThenFilled :: UnitTest ([HoleIndex], [HoleIndex], Maybe Text)
test_emptyThenFilled =
    UnitTest
        { test_output = holeView (empty 1 +> filled 1 "b")
        , test_result = ([], [1], Just "b")
        }

test_filledThenEmpty :: UnitTest ([HoleIndex], [HoleIndex], Maybe Text)
test_filledThenEmpty =
    UnitTest
        { test_output = holeView (filled 1 "a" +> empty 1)
        , test_result = ([1], [], Nothing)
        }

-- | Indices that collide, or turn into negative keys, under a key
-- conversion that wraps or drops bits.
test_largeIndicesKeepKinds
    :: UnitTest ([Maybe Text], [HoleIndex], Maybe [HoleIndex], String)
test_largeIndicesKeepKinds =
    UnitTest
        { test_output =
            ( map (fillingInHole boundaryExp) boundaryIndices
            , filledHoles boundaryExp
            , emptyHoles <$> update boundaryExp topBitIndex Nothing
            , show boundaryExp
            )
        , test_result =
            ( [Just "a", Just "b", Just "c"]
            , boundaryIndices
            , Just [topBitIndex]
            , "$0(a)$"
                <> show topBitIndex
                <> "(b)$"
                <> show (maxBound :: HoleIndex)
                <> "(c)"
            )
        }
  where
    boundaryIndices :: [HoleIndex]
    boundaryIndices = [0, topBitIndex, maxBound]

    boundaryExp :: HExp Text Text
    boundaryExp =
        filled 0 "a" +> filled topBitIndex "b" +> filled maxBound "c"

-- | Composed out of order, and across the top bit, where a conversion that
-- maps the indices to negative keys would list them first.
test_emptyHolesAscend :: UnitTest [HoleIndex]
test_emptyHolesAscend =
    UnitTest
        { test_output = emptyHoles composed
        , test_result = [0, 1, 2, topBitIndex, maxBound]
        }
  where
    composed :: HExp Text Text
    composed =
        empty 2 +> empty topBitIndex +> empty 0 +> empty maxBound +> empty 1

-- | Holds when no index has two kinds.
disjointKinds :: HExp Text Text -> Property
disjointKinds e = nub (allHoles e) === allHoles e

-- | Filling an empty hole, then emptying it, gives back the expression.
prop_fillThenEmpty :: HExp Text Text -> Property
prop_fillThenEmpty expression =
    forAll arbitrary $ \filling ->
        checkCoverage
            . cover 10 (not (null (emptyHoles expression))) "has empty holes"
            . cover 23 (hasPluggedHole expression) "has a plugged hole"
            $ conjoin
                [ ( update expression holeIndex (Just filling)
                        >>= \expFilled -> update expFilled holeIndex Nothing
                  )
                    === Just expression
                | holeIndex <- emptyHoles expression
                ]

-- | Emptying a filled hole, then refilling it with its filling, gives back
-- the expression.
prop_emptyThenRefill :: HExp Text Text -> Property
prop_emptyThenRefill expression =
    checkCoverage
        . cover 29 (not (null (filledHoles expression))) "has filled holes"
        . cover 23 (hasPluggedHole expression) "has a plugged hole"
        $ conjoin
            [ ( update expression holeIndex Nothing
                    >>= \expEmptied ->
                        update
                            expEmptied
                            holeIndex
                            (fillingInHole expression holeIndex)
              )
                === Just expression
            | holeIndex <- filledHoles expression
            ]

-- | What tells two expressions apart, indices included: their chunks,
-- their hole occurrences in order, and each index's kind and filling.
-- Unlike '==', it doesn't merge empty holes or rename indices.
type Shape =
    ( [Text]
    , [HoleIndex]
    , [HoleIndex]
    , [(HoleIndex, Maybe Text)]
    , [(HoleIndex, Maybe Text)]
    )

-- | The shape of an expression.
shapeOf :: HExp Text Text -> Shape
shapeOf expression =
    ( chunkTexts expression
    , occurrences expression
    , emptyHoles expression
    , [ (holeIndex, fillingInHole expression holeIndex)
      | holeIndex <- filledHoles expression
      ]
    , [ (holeIndex, holePlug expression holeIndex)
      | holeIndex <- pluggedHoles expression
      ]
    )

-- | Adds the coverage that every 'normalize' property needs: expressions
-- with a stretch of empty holes, which 'normalize' changes, beside those it
-- leaves alone.
coverNormalize :: HExp Text Text -> Property -> Property
coverNormalize expression =
    checkCoverage
        . cover 14 (hasEmptyRun expression) "two empty holes adjacent in a run"
        . cover 36 (not (hasEmptyRun expression)) "no two empty holes adjacent"

-- | 'normalize' keeps the expression equal.
prop_normalizeEqual :: HExp Text Text -> Property
prop_normalizeEqual expression =
    coverNormalize expression $ normalize expression === expression

-- | No two empty holes are adjacent in a run of 'normalize''s result.
prop_normalizeNoEmptyRun :: HExp Text Text -> Property
prop_normalizeNoEmptyRun expression =
    coverNormalize expression
        $ counterexample (show expNormalized)
        $ not (hasEmptyRun expNormalized)
  where
    -- The expression, normalized.
    expNormalized :: HExp Text Text
    expNormalized = normalize expression

-- | 'normalize' drops exactly the empty holes that come right after an
-- empty hole in their run, and the empty indices that no longer occur, and
-- changes nothing else. Compared by shape, against 'markedOccurrences',
-- which reads the structure: '==' rests on 'normalize', so it can't tell
-- a wrong merge.
prop_normalizeDropsStretches :: HExp Text Text -> Property
prop_normalizeDropsStretches expression =
    coverNormalize expression $
        shapeOf (normalize expression) === shapeExpected
  where
    -- The hole occurrences that remain.
    occurrencesKept :: [HoleIndex]
    occurrencesKept =
        [holeIndex | (holeIndex, False) <- markedOccurrences expression]

    -- The shape with those occurrences, and the empty indices among them.
    shapeExpected :: Shape
    shapeExpected = case shapeOf expression of
        (chunkList, _, emptyList, filledList, pluggedList) ->
            ( chunkList
            , occurrencesKept
            , filter (`elem` occurrencesKept) emptyList
            , filledList
            , pluggedList
            )

-- | 'normalize' is idempotent, compared by shape: '==' would hold
-- whatever the second 'normalize' did.
prop_normalizeIdempotent :: HExp Text Text -> Property
prop_normalizeIdempotent expression =
    coverNormalize expression $
        shapeOf (normalize expNormalized) === shapeOf expNormalized
  where
    -- The expression, normalized once.
    expNormalized :: HExp Text Text
    expNormalized = normalize expression

-- | Expressions for 'prop_normalizeAmbiguity': 'genReachable', and one
-- time in four 'genDroppedFirstRepeat', which 'genReachable' almost never
-- gives (about one sample in two thousand).
genNormalizeAmbiguityInput :: Gen (HExp Text Text)
genNormalizeAmbiguityInput =
    frequency [(3, genReachable), (1, genDroppedFirstRepeat)]

-- | Reachable parts around an empty index whose first occurrence comes
-- right after an empty hole in its run, so that 'normalize' drops it, and
-- whose later occurrence is followed by a hole whose text is the unit,
-- then an empty hole. After 'normalize' the later occurrence is the first,
-- with no delimiter. The parts and the indices are random, so the parts
-- can change the gadget's kinds, and indices can coincide.
genDroppedFirstRepeat :: Gen (HExp Text Text)
genDroppedFirstRepeat = do
    expBefore <- scale (`div` 3) genReachable
    expBetween <- scale (`div` 3) genReachable
    expAfter <- scale (`div` 3) genReachable
    leadIndex <- arbitrary
    repeatedIndex <- arbitrary
    unitIndex <- arbitrary
    lastIndex <- arbitrary
    unitHole <- elements [filled unitIndex "", plugged unitIndex ""]
    pure
        ( expBefore
            +> empty leadIndex
            +> empty repeatedIndex
            +> expBetween
            +> empty repeatedIndex
            +> unitHole
            +> empty lastIndex
            +> expAfter
        )

-- | 'normalize' adds no ambiguous hole, and may remove some: the ambiguous
-- holes of its result are a subsequence of the expression's. Over
-- 'genNormalizeAmbiguityInput': 'genReachable' almost never gives an empty
-- index whose first occurrence 'normalize' drops and whose later one is
-- ambiguous after it, where a list that skipped later occurrences of an
-- index would break the claim.
prop_normalizeAmbiguity :: HExp Text Text -> Property
prop_normalizeAmbiguity expression =
    coverNormalize expression
        . cover
            14
            (length ambiguousNormalized < length ambiguousBefore)
            "fewer ambiguous holes"
        . cover
            6
            (any (`elem` ambiguousNormalized) droppedFirstIndices)
            "a dropped first occurrence is ambiguous after normalize"
        . counterexample (show (ambiguousBefore, ambiguousNormalized))
        $ ambiguousNormalized `isSubsequenceOf` ambiguousBefore
  where
    -- The expression's ambiguous holes.
    ambiguousBefore :: [HoleIndex]
    ambiguousBefore = ambiguousHoles expression

    -- The ambiguous holes of the normalized expression.
    ambiguousNormalized :: [HoleIndex]
    ambiguousNormalized = ambiguousHoles (normalize expression)

    -- The indices whose first occurrence 'normalize' drops, and that occur
    -- again later.
    droppedFirstIndices :: [HoleIndex]
    droppedFirstIndices =
        [ holeIndex
        | (position, (holeIndex, isDropped)) <- zip [0 :: Int ..] marked
        , isDropped
        , holeIndex `notElem` map fst (take position marked)
        , holeIndex `elem` map fst (drop (position + 1) marked)
        ]

    -- The occurrences, each marked with whether 'normalize' drops it.
    marked :: [(HoleIndex, Bool)]
    marked = markedOccurrences expression

-- | Each hole of the expression after the first run has the kind it has in
-- the whole expression.
prop_decomposeKinds :: HExp Text Text -> Property
prop_decomposeKinds expression =
    checkCoverage
        . cover 22 laterHoles "holes after the first run"
        . cover 23 (hasPluggedHole expression) "has a plugged hole"
        $ case expression of
            Compose _ _ expAfterFirstRun ->
                conjoin
                    [ kindOf expAfterFirstRun holeIndex
                        === kindOf expression holeIndex
                    | holeIndex <- allHoles expAfterFirstRun
                    ]
            _ -> property True
  where
    -- Whether the expression has holes after its first run.
    laterHoles :: Bool
    laterHoles = case expression of
        Compose _ _ expAfterFirstRun -> not (null (allHoles expAfterFirstRun))
        _ -> False

-- | Each result of feeding the pieces in turn, then ending the input.
results :: IncResult Text Text -> [Text] -> [IncResult Text Text]
results r [] = [r, finishIncremental r]
results r (p : ps) = r : results (feedIncremental r p) ps

-- | Each result of matching the pieces in turn with each hole's fold, then
-- ending the input.
stepResults
    :: (HoleIndex -> FillingFold Text)
    -> HExp Text Text
    -> [Text]
    -> [IncResult Text Text]
stepResults holeFold schema pieces = case pieces of
    [] -> results (matchIncrementalWith schema holeFold "") []
    (firstPiece : laterPieces) ->
        results (matchIncrementalWith schema holeFold firstPiece) laterPieces

isDone :: IncResult Text Text -> Bool
isDone (IncDone _ _) = True
isDone _ = False

-- | Each index has one kind in both views of every result along a match:
-- after each piece, and after the finish. The schema is any reachable one,
-- its first empty hole ambiguous or not. The input, its pieces and the
-- folds are 'genMatchRun''s: a prefix of the schema's rendering then any
-- text, or any text, cut at random points, empty pieces included, each
-- hole read by its delimited fold or by any fold. An input with at most
-- 'fewerSplitsChecked' splits is also checked on every split 'allSplits'
-- lists. Every result is checked, so the run's own choice of finishing is
-- not used.
prop_matchKindsDisjoint :: Property
prop_matchKindsDisjoint =
    forAllShrinkShow
        genKindsRun
        shrinkMatchRun
        (showWithTables matchRunTables)
        $ \run ->
            let
                -- The schema matched.
                expSchema :: HExp Text Text
                expSchema = expRunSchema run

                -- The results after each piece of the split, then after the
                -- finish.
                matchResults :: [Text] -> [IncResult Text Text]
                matchResults pieces =
                    stepResults
                        ( matchRunFolds
                            (delimitedFolds forbidNothing expSchema)
                            run
                        )
                        expSchema
                        pieces
             in
                checkCoverage
                    . cover
                        11
                        (firstEmptyAmbiguous expSchema)
                        "the first empty hole is ambiguous"
                    . cover
                        13
                        (runHasRandomFold run)
                        "an empty hole has a random fold"
                    . cover
                        12
                        (runInputSource run == InputAnyText)
                        "the input is any text"
                    $ forDrawnAndListedSplits
                        fewerSplitsChecked
                        (runPieces run)
                        [ onSomeSplit 10 "matched" (any isDone . matchResults)
                        , inThreeOrMorePieces 40
                        , withAnEmptyPiece 41
                        , everySplitChecked 8
                        ]
                        ( \pieces ->
                            conjoin
                                [ disjointKinds (view result)
                                | result <- matchResults pieces
                                , view <- [incSchema, incPrefix]
                                ]
                        )
  where
    -- A reachable schema, and a match on it.
    genKindsRun :: Gen MatchRun
    genKindsRun = do
        (expSchema, _, renderedText) <- genReachableRendering
        genMatchRun expSchema renderedText

test_eqOrder :: UnitTest Bool
test_eqOrder =
    UnitTest
        { test_output = filled 1 "x" +> filled 2 "y" == xy
        , test_result = False
        }
  where
    xy :: HExp Text Text
    xy = filled 2 "y" +> filled 1 "x"

test_eqRename :: UnitTest Bool
test_eqRename =
    UnitTest
        { test_output = empty 1 == e2 && filled 1 "x" == filled 2 "x" +> e0
        , test_result = True
        }
  where
    e0, e2 :: HExp Text Text
    e0 = mempty
    e2 = empty 2

test_eqSharing :: UnitTest Bool
test_eqSharing =
    UnitTest
        { test_output = shared == empty 1 +> chunk "a" +> empty 2
        , test_result = False
        }
  where
    shared :: HExp Text Text
    shared = empty 1 +> chunk "a" +> empty 1

test_eqRepeat :: UnitTest Bool
test_eqRepeat =
    UnitTest
        { test_output = e1 == e1 +> e1
        , test_result = True
        }
  where
    e1 :: HExp Text Text
    e1 = empty 1

test_eqEmptyRun :: UnitTest Bool
test_eqEmptyRun =
    UnitTest
        { test_output = run == empty 1 +> filled 3 "x"
        , test_result = True
        }
  where
    run :: HExp Text Text
    run = empty 1 +> empty 2 +> filled 3 "x"

-- | The schema with the stretch of empty holes 2 and 3 fails as ambiguous
-- on @ax-zz@; its normalized form, '==' to it, reads @zz@ into hole 2.
test_normalizeMatch :: UnitTest (Maybe String, Maybe (String, Text))
test_normalizeMatch =
    UnitTest
        { test_output =
            ( failMsg (matchPieces expAmbiguousRun)
            , doneWith (matchPieces expNormalized)
            )
        , test_result =
            ( Just "ambiguous hole 2: followed by another empty hole"
            , Just ("a$1(x)-$2(zz)", "")
            )
        }
  where
    -- A schema whose holes 2 and 3 are adjacent and empty.
    expAmbiguousRun :: HExp Text Text
    expAmbiguousRun =
        chunk "a" +> empty 1 +> chunk "-" +> empty 2 +> empty 3

    -- The schema, normalized.
    expNormalized :: HExp Text Text
    expNormalized = normalize expAmbiguousRun

    -- The input, cut so that hole 2's text comes in two pieces.
    pieces :: [Text]
    pieces = ["a", "x-z", "z"]

    -- The pieces matched on a schema, each hole read up to its delimiter.
    matchPieces :: HExp Text Text -> IncResult Text Text
    matchPieces schema =
        feedAll (delimitedFolds forbidNothing schema) schema pieces

    -- The matched schema, shown, and the text after it, if done.
    doneWith :: IncResult Text Text -> Maybe (String, Text)
    doneWith (IncDone expMatched unreadText) =
        Just (show expMatched, unreadText)
    doneWith _ = Nothing

test_decomposeChunk :: UnitTest Bool
test_decomposeChunk =
    UnitTest
        { test_output = case e of
            Compose "a" _ (Chunk "b") -> True
            _ -> False
        , test_result = True
        }
  where
    e :: HExp Text Text
    e = chunk "a" +> empty 1 +> chunk "b"

-- | The schema @a$1b$1c@.
repeated :: HExp Text Text
repeated = chunk "a" +> empty 1 +> chunk "b" +> empty 1 +> chunk "c"

-- | The text of a finished match, if the whole input matched.
matched :: IncResult Text Text -> Maybe Text
matched (IncDone e "") = render FilledAsPlugged e
matched _ = Nothing

test_matchRepeatSame :: UnitTest (Maybe Text)
test_matchRepeatSame =
    UnitTest
        { test_output =
            matched . finishIncremental $
                matchIncrementalWith repeated (const digitsFold) "a1b1c"
        , test_result = Just "a1b1c"
        }

test_matchRepeatOther :: UnitTest (Maybe Text)
test_matchRepeatOther =
    UnitTest
        { test_output =
            matched . finishIncremental $
                matchIncrementalWith repeated (const digitsFold) "a1b2c"
        , test_result = Nothing
        }

test_matchRepeatPartial :: UnitTest ([HoleIndex], [HoleIndex])
test_matchRepeatPartial =
    UnitTest
        { test_output = (emptyHoles prefixView, filledHoles prefixView)
        , test_result = ([], [1])
        }
  where
    one :: Text -> Either Text Text
    one filling = if filling == "1" then Right filling else Left "not 1"

    prefixView :: HExp Text Text
    prefixView =
        incPrefix $
            matchIncrementalWith
                repeated
                (const (validateFold one digitsFold))
                "a1bx"

test_matchRepeatDelim :: UnitTest (Maybe Text)
test_matchRepeatDelim =
    UnitTest
        { test_output =
            matched . finishIncremental $
                matchIncrementalWith delimitedByRepeat byHole "a1bX1c"
        , test_result = Just "a1bX1c"
        }
  where
    delimitedByRepeat :: HExp Text Text
    delimitedByRepeat =
        chunk "a" +> empty 1 +> chunk "b" +> empty 2 +> empty 1 +> chunk "c"

    -- Hole 2 ends where the digits of hole 1 start.
    byHole :: HoleIndex -> FillingFold Text
    byHole hole = if hole == 1 then digitsFold else lettersFold

-- | The message of a failed match.
failMsg :: IncResult text filling -> Maybe String
failMsg (IncFail _ _ _ message) = Just message
failMsg _ = Nothing

-- | Whether some fold of the match ends before the finish: matching again
-- with the filling of every end marked changes the result before the
-- finish, its outcome or its views, since a scan goes on with an end's
-- filling and every later view holds it. Costs a second match.
foldEndsBeforeFinish
    :: (HoleIndex -> FillingFold Text) -> HExp Text Text -> [Text] -> Bool
foldEndsBeforeFinish holeFolds =
    resultsDiffer holeFolds (markEnds . holeFolds)
  where
    -- The fold with a mark after the filling of every end.
    markEnds :: FillingFold Text -> FillingFold Text
    markEnds =
        mapEnds (\_ (filling, handedBack) -> (filling <> "\x1", handedBack))

-- | Whether the two families of folds give different matches of the
-- pieces before the finish: another outcome or other views. Costs two
-- matches.
resultsDiffer
    :: (HoleIndex -> FillingFold Text)
    -> (HoleIndex -> FillingFold Text)
    -> HExp Text Text
    -> [Text]
    -> Bool
resultsDiffer firstFolds secondFolds expSchema pieces =
    resultShown firstFolds /= resultShown secondFolds
  where
    -- The outcome and the views of the match before the finish.
    resultShown :: (HoleIndex -> FillingFold Text) -> (Outcome, Text, Text)
    resultShown matchFolds =
        ( outcome unfinished
        , showAST (incSchema unfinished)
        , showAST (incPrefix unfinished)
        )
      where
        -- The match of the pieces, not finished.
        unfinished :: IncResult Text Text
        unfinished = feedPieces matchFolds expSchema pieces

-- | The fold, with each end changed by the function, given the chunks
-- read so far, last first. Every other output is the fold's. Reading a
-- chunk costs O(1) more than the fold's own reading. @filling@ is the
-- type of the fillings.
mapEnds
    :: forall filling
     . ([Text] -> (filling, Text) -> (filling, Text))
    -> FillingFold filling
    -> FillingFold filling
mapEnds changeEnd = afterChunks []
  where
    -- The fold, having read the chunks, last first.
    afterChunks :: [Text] -> FillingFold filling -> FillingFold filling
    afterChunks chunksRead holeFold =
        holeFold
            { fillingEnded = changeEnd chunksRead <$> fillingEnded holeFold
            , foldMore = \chunkRead ->
                afterChunks
                    (chunkRead : chunksRead)
                    (foldMore holeFold chunkRead)
            }

-- | Whether a match failed at a fold's rejection: only that message starts
-- with the word @hole@.
failsAtRejection :: IncResult text filling -> Bool
failsAtRejection =
    maybe False (DT.isPrefixOf "hole " . DT.pack) . failMsg

-- | Each index of @agreeingIndices@ read by a fold that agrees with its
-- delimited fold until they end, and is its random fold in @afterEnd@
-- wherever else the two may differ ('agreeingUntilEnded'); every other
-- index read by its delimited fold or by its random fold in @otherFolds@,
-- if it has one. Choosing a fold costs O(n) for n indices agreeing.
agreeingAt
    :: [HoleIndex]
    -> RandomFunction HoleIndex RandomChunksFold
    -> RandomFunction HoleIndex (Maybe RandomChunksFold)
    -> (HoleIndex -> FillingFold Text)
    -> HoleIndex
    -> FillingFold Text
agreeingAt agreeingIndices afterEnd otherFolds delimitedHoleFolds index
    | index `elem` agreeingIndices =
        agreeingUntilEnded afterEnd delimitedHoleFolds index
    | otherwise =
        delimitedOrRandom
            delimitedHoleFolds
            (fmap randomChunksFoldOf <$> otherFolds)
            index

-- | Whether a filled or plugged hole of the schema is read by a random
-- fold in @otherFolds@: a fold the match never calls.
randomAtLiteralHole
    :: RandomFunction HoleIndex (Maybe RandomChunksFold)
    -> HExp Text Text
    -> Bool
randomAtLiteralHole otherFolds expSchema =
    randomAtSomeHole
        (filter (`notElem` emptyHoles expSchema) (allHoles expSchema))
        otherFolds

-- | Whether one of the holes is read by a random fold in @randomFolds@.
-- @randomFold@ is the type of the random folds. Costs one call of the
-- random function per hole, up to the first with a fold.
randomAtSomeHole
    :: [HoleIndex] -> RandomFunction HoleIndex (Maybe randomFold) -> Bool
randomAtSomeHole holes randomFolds =
    any (isJust . applyRandom randomFolds) holes

-- | A schema with two holes, each followed by a literal.
twoHoles :: HExp Text Text
twoHoles = "a" +> empty 1 +> "b" +> empty 2 +> "c"

-- | A filling parser that rejects only @x@.
bad :: Text -> Either Text Text
bad t = if t == "x" then Left "bad" else Right t

-- | Each hole of 'twoHoles' up to its delimiter, checked by 'bad'.
badInTwoHoles :: HoleIndex -> FillingFold Text
badInTwoHoles = validateFold bad . delimitedFolds forbidNothing twoHoles

test_matchRejectSecond :: UnitTest (Maybe String)
test_matchRejectSecond =
    UnitTest
        { test_output =
            failMsg $
                matchIncrementalWith twoHoles badInTwoHoles "a1bxc"
        , test_result = Just "hole 2: bad"
        }

test_matchRejectFirst :: UnitTest (Maybe String)
test_matchRejectFirst =
    UnitTest
        { test_output =
            failMsg $
                matchIncrementalWith twoHoles badInTwoHoles "axb1c"
        , test_result = Just "hole 1: bad"
        }

-- | Hole 2 rejects a @z@; every other hole takes any text.
rejectZInHole2 :: HoleIndex -> FillingFold Text
rejectZInHole2 hole =
    delimitedFolds
        (if hole == 2 then forbidZ else forbidNothing)
        twoHoles
        hole

test_matchFoldPerHole :: UnitTest (Bool, Maybe String)
test_matchFoldPerHole =
    UnitTest
        { test_output =
            ( isDone (matchIncrementalWith twoHoles rejectZInHole2 "azbac")
            , failMsg (matchIncrementalWith twoHoles rejectZInHole2 "aabzc")
            )
        , test_result = (True, Just "hole 2: z")
        }

test_matchNoFoldForHole :: UnitTest (Maybe String)
test_matchNoFoldForHole =
    UnitTest
        { test_output =
            failMsg (matchIncrementalWith twoHoles noFoldForHole2 "a1b")
        , test_result = Just "hole 2: no fold"
        }
  where
    noFoldForHole2 :: HoleIndex -> FillingFold Text
    noFoldForHole2 hole =
        if hole == 2
            then rejectedFold "no fold"
            else delimitedFolds forbidNothing twoHoles hole

test_matchEndEarly :: UnitTest (Maybe String, Maybe String)
test_matchEndEarly =
    UnitTest
        { test_output = (failMsg cutShort, failMsg (finishIncremental cutShort))
        , test_result =
            (Nothing, Just "unexpected end of input, expecting \"c\"")
        }
  where
    cutShort :: IncResult Text Text
    cutShort =
        matchIncrementalWith
            twoHoles
            (delimitedFolds forbidNothing twoHoles)
            "a1bx"

-- | The outcome and both views of matching @find $1() -name $2()@.
test_matchSchemaView :: UnitTest [(Outcome, String, String)]
test_matchSchemaView =
    UnitTest
        { test_output =
            map
                views
                [ run "fi"
                , run "find test"
                , run "find test -na"
                , run "find test -name foo"
                , finishIncremental (run "find test")
                , run "fx"
                ]
        , test_result =
            [ (OPartial, "find $1() -name $2()", "fi")
            , (OPartial, "find $1(test) -name $2()", "find $1(test)")
            , (OPartial, "find $1(test) -name $2()", "find $1(test) -na")
            ,
                ( OPartial
                , "find $1(test) -name $2(foo)"
                , "find $1(test) -name $2(foo)"
                )
            , (OFail "", "find $1(test) -name $2()", "find $1(test)")
            , (OFail "fx", "find $1() -name $2()", "")
            ]
        }
  where
    findSchema :: HExp Text Text
    findSchema = "find " +> empty 1 +> " -name " +> empty 2

    run :: Text -> IncResult Text Text
    run = matchIncrementalWith findSchema (const wordFold)

    views :: IncResult Text Text -> (Outcome, String, String)
    views result =
        (outcome result, show (incSchema result), show (incPrefix result))

-- | When the delimited folds of a match case reject a forbidden
-- character.
data RejectionTiming
    = -- | As soon as the fold reads it ('delimitedFolds').
      RejectsEarly
    | -- | At the filling's end ('validateFold' with 'rejectForbidden').
      RejectsAtEnd
    deriving (Eq, Show)

-- | A case of the match views properties. A record, so that no two fields
-- of one type can be swapped.
data MatchCase = MatchCase
    { matchRun :: MatchRun
    -- ^ The match: its schema, input, folds and finish.
    , matchSource :: RenderingSource
    -- ^ Where the schema and its rendering come from.
    , matchForbidden :: ForbiddenCharacters
    -- ^ The characters the delimited folds forbid.
    , matchRejection :: RejectionTiming
    -- ^ When the delimited folds reject.
    }
    deriving (Show)

-- | A schema from 'genSchemaRendering' (delimited, its empty holes repeated
-- or not; with an ambiguous hole; or any reachable one), and a match on
-- it ('genMatchRun'): any input cut anywhere, empty pieces included, each
-- hole read by any fold or by its delimited fold, finished or not. The
-- forbidden characters are random: half the time any, drawn often from the
-- schema's literals and the fillings, and half the time none that a
-- filling holds. The delimited folds reject early or at the filling's end.
genMatch :: Gen MatchCase
genMatch = do
    (source, (expSchema, fillings, renderedText)) <- genSchemaRendering
    run <- genMatchRun expSchema renderedText
    -- Forbidden characters, ambiguous holes and any text all fail most
    -- matches early. The forbidden characters outside the fillings are a
    -- branch where matches fill holes and stay partial often enough to
    -- cover.
    forbidden <-
        oneof
            [ genForbiddenOver (forbiddenPool expSchema fillings)
            , genForbiddenOutside expSchema (map snd fillings)
            ]
    timing <- elements [RejectsEarly, RejectsAtEnd]
    pure
        MatchCase
            { matchRun = run
            , matchSource = source
            , matchForbidden = forbidden
            , matchRejection = timing
            }

-- | Smaller match cases: the match shrunk ('shrinkMatchRun'), whose schema
-- then comes from no source but any reachable one, or the forbidden
-- characters.
shrinkMatchCase :: MatchCase -> [MatchCase]
shrinkMatchCase matchCase =
    [ matchCase{matchRun = runShrunk, matchSource = FromReachable}
    | runShrunk <- shrinkMatchRun (matchRun matchCase)
    ]
        <> [ matchCase{matchForbidden = forbidden}
           | forbidden <- shrinkForbidden (matchForbidden matchCase)
           ]

-- | The case's result: its run, with the delimited folds forbidding the
-- case's characters at the case's timing.
matchCaseResult :: MatchCase -> IncResult Text Text
matchCaseResult matchCase =
    matchRunResult timedDelimited (matchRun matchCase)
  where
    -- The schema matched.
    expSchema :: HExp Text Text
    expSchema = expRunSchema (matchRun matchCase)

    -- The characters the delimited folds forbid.
    forbidden :: ForbiddenCharacters
    forbidden = matchForbidden matchCase

    -- The delimited folds, rejecting a forbidden character as soon as they
    -- read it, or at the filling's end.
    timedDelimited :: HoleIndex -> FillingFold Text
    timedDelimited = case matchRejection matchCase of
        RejectsEarly -> delimitedFolds forbidden expSchema
        RejectsAtEnd ->
            validateFold (rejectForbidden forbidden)
                . delimitedFolds forbidNothing expSchema

-- | The table of a match case's choice of fold for each hole.
matchCaseTables :: MatchCase -> [String]
matchCaseTables = matchRunTables . matchRun

-- | A claim about the result of a match case, shared by both views
-- properties: checked on the case's drawn split and on every split
-- listed beside it, up to the given number of them
-- ('forDrawnAndListedSplits'), each failure shown with
-- its result. The covers of the case's own dimensions ('matchCaseCovers')
-- and of its splits must reach their minimums, and so must each check
-- given, on the result of some split.
forMatchCaseSplits
    :: (Testable claim)
    => Int
    -> MatchCase
    -> [Check (IncResult Text Text)]
    -> (IncResult Text Text -> claim)
    -> Property
forMatchCaseSplits mostSplits matchCase resultChecks claimOnResult =
    matchCaseCovers matchCase $
        forDrawnAndListedSplits
            mostSplits
            (runPieces run)
            ( [ inThreeOrMorePieces 40
              , inUnequalPieces 36
              , withAnEmptyPiece 35
              , everySplitChecked 6
              ]
                <> map onSomeResult resultChecks
            )
            ( \pieces ->
                counterexample
                    (show (resultOn pieces))
                    (claimOnResult (resultOn pieces))
            )
  where
    -- The case's match.
    run :: MatchRun
    run = matchRun matchCase

    -- The case's result, its input cut into the pieces given.
    resultOn :: [Text] -> IncResult Text Text
    resultOn pieces =
        matchCaseResult matchCase{matchRun = run{runPieces = pieces}}

    -- The check, made on the result of some split.
    onSomeResult :: Check (IncResult Text Text) -> Check [[Text]]
    onSomeResult (minimumPercent, label, holdsOnResult) =
        onSomeSplit minimumPercent label (holdsOnResult . resultOn)

-- | The covers of a match case's own dimensions, shared by both views
-- properties ('forMatchCaseSplits').
matchCaseCovers :: MatchCase -> Property -> Property
matchCaseCovers matchCase =
    cover 15 (matchSource matchCase == FromDelimited) "a delimited schema"
        . cover
            15
            (matchSource matchCase == FromAmbiguous)
            "an ambiguous schema"
        . cover 15 (matchSource matchCase == FromReachable) "a reachable schema"
        . cover
            12
            (runInputSource run == InputAnyText)
            "the input is any text"
        . cover 19 (runHasRandomFold run) "an empty hole has a random fold"
        . cover
            16
            (forbiddenWithTiming RejectsEarly)
            "rejects early, the input holds a forbidden character"
        . cover
            16
            (forbiddenWithTiming RejectsAtEnd)
            "rejects at the end, the input holds a forbidden character"
  where
    -- The case's match.
    run :: MatchRun
    run = matchRun matchCase

    -- Whether the delimited folds reject with this timing, and the input
    -- holds a forbidden character.
    forbiddenWithTiming :: RejectionTiming -> Bool
    forbiddenWithTiming timing =
        matchRejection matchCase == timing
            && isJust
                ( firstForbidden
                    (matchForbidden matchCase)
                    (DT.concat (runPieces run))
                )

-- | The text and the kind of each hole: equal only for the same expression.
shape :: HExp Text Text -> (String, [(HoleIndex, Kind)])
shape expr =
    (show expr, [(index, kindOf expr index) | index <- sort (allHoles expr)])

-- | The schema view is the schema with holes filled: emptying again, in the
-- schema view, the holes the match filled gives back the schema. It holds
-- for every case of 'genMatch': any reachable schema, any input cut
-- anywhere, empty pieces included, finished or not, and any fold for each
-- hole. An input with at most 'fewerSplitsChecked' splits is also checked
-- on every split 'allSplits' lists.
prop_schemaViewShape :: Property
prop_schemaViewShape =
    checkCoverage
        ( forAllShrinkShow
            genMatch
            shrinkMatchCase
            (showWithTables matchCaseTables)
            $ \matchCase ->
                let
                    -- The schema matched.
                    expSchema :: HExp Text Text
                    expSchema = expRunSchema (matchRun matchCase)

                    -- The schema's empty holes that the result's schema view
                    -- has filled.
                    filledByMatch :: IncResult Text Text -> [HoleIndex]
                    filledByMatch result =
                        filter
                            (`elem` filledHoles (incSchema result))
                            (emptyHoles expSchema)
                 in
                    forMatchCaseSplits
                        fewerSplitsChecked
                        matchCase
                        [ atLeast
                            11
                            "a hole filled by the match"
                            (not . null . filledByMatch)
                        , atLeast 6 "partial" ((== OPartial) . outcome)
                        , atLeast 37 "failed" (isJust . failMsg)
                        ]
                        ( \result ->
                            ( shape
                                <$> foldM
                                    emptyAgain
                                    (incSchema result)
                                    (filledByMatch result)
                            )
                                === Just (shape expSchema)
                        )
        )
  where
    -- The expression with the hole emptied again.
    emptyAgain :: HExp Text Text -> HoleIndex -> Maybe (HExp Text Text)
    emptyAgain expSoFar index = update expSoFar index Nothing

-- | The schema view agrees with the prefix view: every hole of the prefix
-- view has the same kind in the schema view. It holds for every case of
-- 'genMatch': any reachable schema, any input cut anywhere, empty pieces
-- included, finished or not, and any fold for each hole. An input with at
-- most 'mostSplitsChecked' splits is also checked on every split
-- 'allSplits' lists.
prop_viewsAgree :: Property
prop_viewsAgree =
    checkCoverage
        ( forAllShrinkShow
            genMatch
            shrinkMatchCase
            (showWithTables matchCaseTables)
            $ \matchCase ->
                forMatchCaseSplits
                    mostSplitsChecked
                    matchCase
                    [ atLeast
                        18
                        "the prefix fills a hole"
                        (not . null . filledHoles . incPrefix)
                    ]
                    ( \result ->
                        conjoin
                            [ kindOf (incSchema result) index
                                === kindOf (incPrefix result) index
                            | index <- allHoles (incPrefix result)
                            ]
                    )
        )

-- | The text of a schema with every empty hole given the empty filling.
emptyFilled :: HExp Text Text -> Text
emptyFilled = renderWith FilledAsPlugged (const "")

-- | The text of a schema with each empty hole given its filling (the empty
-- text if it has none).
renderedWith :: [(HoleIndex, Text)] -> HExp Text Text -> Text
renderedWith fillings =
    renderWith
        FilledAsPlugged
        (\hole -> fromMaybe "" (lookup hole fillings))

-- | The matcher's message for an ambiguous hole.
ambiguousMsg :: HoleIndex -> String
ambiguousMsg i =
    "ambiguous hole " <> show i <> ": followed by another empty hole"

-- | The matcher's message for a hole index the props leave undefined.
undefinedMsg :: HoleIndex -> String
undefinedMsg hole = "undefined hole index " <> show hole

-- | The matcher's message for a hole whose fold rejected with a reason.
rejectedMsg :: HoleIndex -> Text -> String
rejectedMsg hole reason = "hole " <> show hole <> ": " <> DT.unpack reason

-- | The fillings of the given holes after a complete match.
fillingsOf :: [HoleIndex] -> IncResult Text Text -> Maybe [Text]
fillingsOf is (IncDone e "") = traverse (fillingInHole e) is
fillingsOf _ _ = Nothing

-- | What a schema renders before the occurrence of the empty hole
-- @hole@, with each empty hole there given its filling (the empty text if
-- it has none): the input a match reads before it reaches @hole@.
renderedBefore :: HExp Text Text -> [(HoleIndex, Text)] -> HoleIndex -> Text
renderedBefore expSchema fillings hole =
    DT.concat
        (map pieceText (takeWhile (/= Left hole) (schemaPieces expSchema)))
  where
    -- A piece's text: a literal's own, an empty hole's filling.
    pieceText :: Either HoleIndex Text -> Text
    pieceText (Left emptyIndex) = fromMaybe "" (lookup emptyIndex fillings)
    pieceText (Right literalText) = literalText

-- | Match a schema, each hole read up to its delimiter.
matchDelimited :: HExp Text Text -> Text -> IncResult Text Text
matchDelimited schema =
    matchIncrementalWith schema (delimitedFolds forbidNothing schema)

-- | Digits, letters, and characters other than spaces.
digitsFold, lettersFold, wordFold :: FillingFold Text
digitsFold = spanFold "a digit" isDigit
lettersFold = spanFold "a letter" isAlpha
wordFold = spanFold "a non-space" (not . isSpace)

-- | The first occurrence of the delimiter in @f <> d@ is right after @f@,
-- so the matcher ends the filling exactly there.
endsAt :: Text -> Text -> Bool
endsAt d f =
    DT.null d || DT.length (fst (DT.breakOn d (f <> d))) == DT.length f

-- | The non-empty proper prefixes of a text.
prefixes :: Text -> [Text]
prefixes d = [DT.take k d | k <- [1 .. DT.length d - 1]]

-- | The characters fillings favour: the schema's literals' own, each
-- once, so that a filling may hold part of a delimiter.
fillingAlphabet :: HExp Text Text -> Text
fillingAlphabet expSchema = DT.pack (nub (DT.unpack (emptyFilled expSchema)))

-- | Draws a text and cuts it before the first occurrence of the delimiter
-- in the text followed by the delimiter. The result is a prefix of the
-- drawn text, and the delimiter first occurs right after it ('endsAt'):
-- the result followed by the delimiter is a prefix of the text followed
-- by the delimiter, so an earlier occurrence there would have been
-- earlier in the text too. An empty delimiter cuts nothing. Never fails.
-- One draw, and one 'DT.breakOn': O(n + m) for a text of n and a
-- delimiter of m characters, O(n × m) in its rare bad cases.
genEndingBefore :: Text -> Gen Text -> Gen Text
genEndingBefore delimiterText genCandidate = cutBefore <$> genCandidate
  where
    -- The candidate up to the delimiter's first occurrence in the
    -- candidate followed by the delimiter.
    cutBefore :: Text -> Text
    cutBefore candidateText
        -- 'DT.breakOn' throws on an empty pattern.
        | DT.null delimiterText = candidateText
        | otherwise =
            fst (DT.breakOn delimiterText (candidateText <> delimiterText))

-- | A filling of any characters, half of them drawn from the pool given
-- ('genBiasedText'), that ends where the delimiter given starts
-- ('genEndingBefore'). It sometimes ends in part of the delimiter, which
-- the matcher must hold back and then give back to the filling.
genFillingEndingAt :: Text -> Text -> Gen Text
genFillingEndingAt characterPool delimiterText =
    genEndingBefore delimiterText candidate
  where
    -- Characters of any kind, half of them the pool's, now and then
    -- followed by part of the delimiter.
    candidate :: Gen Text
    candidate = do
        base <- genBiasedText characterPool
        end <-
            frequency $
                (2, pure "") : [(1, part) | DT.length delimiterText > 1]
        pure (base <> end)

    -- A non-empty proper prefix of the delimiter.
    part :: Gen Text
    part = elements (prefixes delimiterText)

-- | A filling for each of the given empty holes of the schema, ending
-- where the hole's delimiter starts ('genFillingEndingAt').
genFillings :: HExp Text Text -> [HoleIndex] -> Gen [(HoleIndex, Text)]
genFillings expSchema =
    traverse
        ( \hole ->
            (,) hole
                <$> genFillingEndingAt
                    (fillingAlphabet expSchema)
                    (holeDelimiter expSchema hole)
        )

-- | A delimited schema, fillings for its empty holes, and the schema's
-- text with them. Fillings use the literals' own characters, so they may
-- hold part of a delimiter, but each ends where its delimiter starts.
genFilledInput :: Gen (HExp Text Text, [(HoleIndex, Text)], Text)
genFilledInput = do
    expSchema <- genLinearDelimited
    fillings <- genFillings expSchema (map fst (delimiters expSchema))
    pure (expSchema, fillings, renderedWith fillings expSchema)

-- | Smaller schemas with fillings: the schema shrunk ('shrinkSchema'),
-- keeping the fillings of the empty holes it still has, or one filling
-- shrunk. Each filling still ends where its hole's delimiter starts
-- ('endsAt').
shrinkFilledSchema
    :: (HExp Text Text, [(HoleIndex, Text)])
    -> [(HExp Text Text, [(HoleIndex, Text)])]
shrinkFilledSchema (expSchema, fillings) =
    -- One of the schema and of each filling in turn: a large schema has
    -- thousands of candidates, and a long filling may be all that is left
    -- to shrink.
    filter fillingsEnd . concat . transpose $
        withSchemaShrunk : withFillingShrunk
  where
    -- The candidates with a smaller schema.
    withSchemaShrunk :: [(HExp Text Text, [(HoleIndex, Text)])]
    withSchemaShrunk =
        [ (expShrunk, filter ((`elem` emptyKept) . fst) fillings)
        | expShrunk <- shrinkSchema expSchema
        , let
            -- The empty holes the smaller schema still has.
            emptyKept :: [HoleIndex]
            emptyKept = emptyHoles expShrunk
        ]

    -- For each filling, the candidates with that one smaller.
    withFillingShrunk :: [[(HExp Text Text, [(HoleIndex, Text)])]]
    withFillingShrunk =
        [ [ (expSchema, fillingsBefore <> ((hole, shorter) : fillingsAfter))
          | shorter <- shrink filling
          ]
        | (fillingsBefore, (hole, filling) : fillingsAfter) <-
            zip (inits fillings) (tails fillings)
        ]

    -- Whether each filling ends where its hole's delimiter starts.
    fillingsEnd :: (HExp Text Text, [(HoleIndex, Text)]) -> Bool
    fillingsEnd (expCandidate, candidateFillings) =
        all
            ( \(hole, filling) ->
                maybe True (`endsAt` filling) (lookup hole holeDelimiters)
            )
            candidateFillings
      where
        -- Each empty hole's delimiter, found in one pass for all fillings.
        holeDelimiters :: [(HoleIndex, Text)]
        holeDelimiters = delimiters expCandidate

-- | The empty holes before the first occurrence of the empty hole given, in
-- order: those a match reads before it.
emptyHolesBefore :: HExp Text Text -> HoleIndex -> [HoleIndex]
emptyHolesBefore expSchema hole =
    [ holeBefore
    | Left holeBefore <- takeWhile (/= Left hole) (schemaPieces expSchema)
    ]

-- | Smaller schemas with fillings ('shrinkFilledSchema') whose match still
-- reaches the hole given: it is still an empty hole, and each empty hole
-- before it is delimited and has its filling. Only those fillings are kept.
shrinkUpToHole
    :: HoleIndex
    -> (HExp Text Text, [(HoleIndex, Text)])
    -> [(HExp Text Text, [(HoleIndex, Text)])]
shrinkUpToHole hole schemaAndFillings =
    [ (expShrunk, filter ((`elem` holesBefore) . fst) fillings)
    | (expShrunk, fillings) <- shrinkFilledSchema schemaAndFillings
    , hole `elem` emptyHoles expShrunk
    , let
        -- The empty holes the match reads first.
        holesBefore :: [HoleIndex]
        holesBefore = emptyHolesBefore expShrunk hole

        -- The holes a match can't tell the end of.
        holesUndelimited :: [HoleIndex]
        holesUndelimited = undelimitedHoles expShrunk
    , all (`elem` map fst fillings) holesBefore
    , all (`notElem` holesUndelimited) holesBefore
    ]

-- | A renaming of the given occurrences, in order: each one after the
-- first, now and then, takes the index of an earlier one that keeps its
-- own.
genRenaming :: [HoleIndex] -> Gen [(HoleIndex, HoleIndex)]
genRenaming = renamingFrom []
  where
    -- The renaming of the later occurrences, after the earlier ones that
    -- keep their index.
    renamingFrom :: [HoleIndex] -> [HoleIndex] -> Gen [(HoleIndex, HoleIndex)]
    renamingFrom _ [] = pure []
    renamingFrom earlierIndices (index : laterIndices)
        | null earlierIndices = renamingFrom [index] laterIndices
        | otherwise = do
            target <-
                frequency
                    [ (1, pure Nothing)
                    , (1, Just <$> elements earlierIndices)
                    ]
            case target of
                Nothing -> renamingFrom (index : earlierIndices) laterIndices
                Just earlierIndex ->
                    ((index, earlierIndex) :)
                        <$> renamingFrom earlierIndices laterIndices

-- | A delimited schema with some empty holes repeated: each empty hole
-- after the first may take the index of an earlier one. The schema stays
-- delimited, and every delimiter stays as it was: in a delimited schema,
-- the search for a delimiter never reaches an empty hole, so it never
-- sees an index that changed.
genRepeatedEmpty :: HExp Text Text -> Gen (HExp Text Text)
genRepeatedEmpty schema = do
    renaming <- genRenaming (filter isEmptyHole (occurrences schema))
    pure (rename (\index -> fromMaybe index (lookup index renaming)) schema)
  where
    -- Whether the hole is empty in the schema.
    isEmptyHole :: HoleIndex -> Bool
    isEmptyHole index = kindOf schema index == KEmpty

-- | A schema with some filled and plugged holes repeated: each filled
-- hole after the first may take the index of an earlier filled one, and
-- each plugged hole that of an earlier plugged one. The later
-- occurrence's filling then holds for both, as '+>' keeps the right
-- operand's. Empty holes keep their indices, so no empty index repeats
-- that didn't.
genRepeatedLiteral :: HExp Text Text -> Gen (HExp Text Text)
genRepeatedLiteral expSchema = do
    renamingFilled <- genRenaming (filter isFilledHole holesInOrder)
    renamingPlugged <- genRenaming (filter isPluggedHole holesInOrder)
    let
        -- Both renamings: no index is in both, as each keeps one kind.
        renaming :: [(HoleIndex, HoleIndex)]
        renaming = renamingFilled <> renamingPlugged
    pure
        (rename (\index -> fromMaybe index (lookup index renaming)) expSchema)
  where
    -- The schema's holes, in reading order.
    holesInOrder :: [HoleIndex]
    holesInOrder = occurrences expSchema

    -- Whether the hole is filled in the schema.
    isFilledHole :: HoleIndex -> Bool
    isFilledHole hole = case kindOf expSchema hole of
        KFilled _ -> True
        _ -> False

    -- Whether the hole is plugged in the schema.
    isPluggedHole :: HoleIndex -> Bool
    isPluggedHole hole = case kindOf expSchema hole of
        KPlugged _ -> True
        _ -> False

-- | A schema with an ambiguous hole, its first ambiguous hole, a filling
-- for each empty hole before that hole, ending where its delimiter
-- starts, and what the schema renders before that hole with them. The
-- schema is 'genLinear''s, or half the time the same with filled and
-- plugged holes repeated ('genRepeatedLiteral'), so no empty index
-- repeats.
genAmbiguousInput
    :: Gen (HExp Text Text, HoleIndex, [(HoleIndex, Text)], Text)
genAmbiguousInput = do
    (expSchema, firstAmbiguous) <-
        genLinearOrRepeated `suchThatMap` withFirstAmbiguous
    fillings <-
        genFillings expSchema (emptyHolesBefore expSchema firstAmbiguous)
    pure
        ( expSchema
        , firstAmbiguous
        , fillings
        , renderedBefore expSchema fillings firstAmbiguous
        )
  where
    -- A linear schema, or half the time the same with filled and plugged
    -- holes repeated.
    genLinearOrRepeated :: Gen (HExp Text Text)
    genLinearOrRepeated = do
        expLinear <- genLinear
        oneof [pure expLinear, genRepeatedLiteral expLinear]

    -- The schema with its first ambiguous hole, if it has one.
    withFirstAmbiguous :: HExp Text Text -> Maybe (HExp Text Text, HoleIndex)
    withFirstAmbiguous expCandidate =
        (,) expCandidate <$> listToMaybe (ambiguousHoles expCandidate)

-- | A delimited schema: 'genLinearDelimited', or half the time the same
-- with some empty holes repeated ('genRepeatedEmpty').
genDelimitedSchema :: Gen (HExp Text Text)
genDelimitedSchema = do
    schemaLinear <- genLinearDelimited
    oneof [pure schemaLinear, genRepeatedEmpty schemaLinear]

-- | 'genFilledInput', or half the time the same with some empty holes
-- repeated ('genRepeatedEmpty'): the schema, the filling of each empty
-- index, and the schema's text with them. A repeated index keeps the
-- filling of its first occurrence, which ends where that occurrence's
-- delimiter starts; its later occurrences render the same filling.
genDelimitedInput :: Gen (HExp Text Text, [(HoleIndex, Text)], Text)
genDelimitedInput = do
    (schemaLinear, fillingsLinear, inputLinear) <- genFilledInput
    oneof
        [ pure (schemaLinear, fillingsLinear, inputLinear)
        , repeatedFrom schemaLinear fillingsLinear
        ]
  where
    -- The schema with some empty holes repeated, the fillings of the
    -- indices it keeps, and its text.
    repeatedFrom
        :: HExp Text Text
        -> [(HoleIndex, Text)]
        -> Gen (HExp Text Text, [(HoleIndex, Text)], Text)
    repeatedFrom schemaLinear fillingsLinear = do
        schemaRepeated <- genRepeatedEmpty schemaLinear
        let fillingsKept :: [(HoleIndex, Text)]
            fillingsKept =
                filter
                    ((`elem` emptyHoles schemaRepeated) . fst)
                    fillingsLinear
        pure
            ( schemaRepeated
            , fillingsKept
            , renderedWith fillingsKept schemaRepeated
            )

-- | Smaller cases of 'genDelimitedInput': the schema and its fillings shrunk
-- ('shrinkFilledSchema') while no hole is undelimited, and the text rendered
-- again.
shrinkDelimitedInput
    :: (HExp Text Text, [(HoleIndex, Text)], Text)
    -> [(HExp Text Text, [(HoleIndex, Text)], Text)]
shrinkDelimitedInput (expSchema, fillings, _) =
    [ (expShrunk, fillingsShrunk, renderedWith fillingsShrunk expShrunk)
    | (expShrunk, fillingsShrunk) <- shrinkFilledSchema (expSchema, fillings)
    , null (undelimitedHoles expShrunk)
    ]

-- | 'shrinkDelimitedInput' stays inside its properties' domain: a case
-- reached by shrinking still matches, and gives back its fillings.
prop_shrunkDelimitedInput :: Property
prop_shrunkDelimitedInput =
    shrinkingStaysInside
        genDelimitedInput
        shrinkDelimitedInput
        show
        [ atLeast 35 "2+ empty holes" $
            \(_, fillings, _) -> length fillings >= 2
        , atLeast 40 "a non-empty filling" $
            \(_, fillings, _) -> any (not . DT.null . snd) fillings
        , atLeast 18 "a repeated empty hole" $
            \(expSchema, _, _) ->
                any (`elem` repeatedHoles expSchema) (emptyHoles expSchema)
        ]
        ( \(expSchema, fillings, inputText) ->
            fillingsOf
                (map fst fillings)
                (finishIncremental (matchDelimited expSchema inputText))
                === Just (map snd fillings)
        )

-- | Forbidden characters that occur in none of the fillings, drawn half
-- the time from the schema's literals (its delimiters among them): a
-- delimited fold that forbids them still reads each filling, since the
-- text it knows to be filling is always a prefix of the filling.
genForbiddenOutside :: HExp Text Text -> [Text] -> Gen ForbiddenCharacters
genForbiddenOutside schema fillingTexts =
    forbiddenOutside fillingTexts
        <$> genForbiddenOver (DT.unpack (emptyFilled schema))

-- | The forbidden characters that none of the fillings given holds.
forbiddenOutside :: [Text] -> ForbiddenCharacters -> ForbiddenCharacters
forbiddenOutside fillingTexts (ForbiddenCharacters forbiddenText) =
    ForbiddenCharacters (DT.filter outsideFillings forbiddenText)
  where
    -- Whether no filling holds the character.
    outsideFillings :: Char -> Bool
    outsideFillings character = not (any (DT.elem character) fillingTexts)

-- | The characters given, and those QuickCheck shrinks characters to, but for
-- any that a filling holds: so that a filling often shrinks to a forbidden
-- character, which a shrinker must then stop forbidding.
alsoForbidShrunk
    :: [(HoleIndex, Text)] -> ForbiddenCharacters -> ForbiddenCharacters
alsoForbidShrunk fillings (ForbiddenCharacters forbiddenText) =
    forbiddenOutside
        (map snd fillings)
        (ForbiddenCharacters (forbiddenText <> "abcABC123 \n"))

-- | Whether no character is forbidden.
forbidsNothing :: ForbiddenCharacters -> Bool
forbidsNothing (ForbiddenCharacters forbiddenText) = DT.null forbiddenText

-- | Forbidden characters, each drawn by 'genBiasedTo' from the pool, as
-- many as the size allows; none at all now and then.
genForbiddenOver :: String -> Gen ForbiddenCharacters
genForbiddenOver pool =
    ForbiddenCharacters <$> genBiasedText (DT.pack pool)

-- | The characters forbidden sets are drawn from half the time: the
-- schema's literals and the fillings, so that fillings often hold a
-- forbidden character.
forbiddenPool :: HExp Text Text -> [(HoleIndex, Text)] -> String
forbiddenPool schema fillings =
    DT.unpack (emptyFilled schema <> DT.concat (map snd fillings))

-- | 'genFilledInput' is non-trivial: it often gives two or more empty
-- holes, a long filling, a filling that holds its delimiter's first
-- character, and one that ends in part of its delimiter.
prop_filledInputNonTrivial :: Property
prop_filledInputNonTrivial =
    forAll genFilledInput $ \(expSchema, fillings, _) ->
        let
            -- Each filling, with its hole's delimiter.
            delimitedFillings :: [(Text, Text)]
            delimitedFillings =
                [ (delimiterText, filling)
                | (hole, filling) <- fillings
                , Just delimiterText <- [lookup hole (delimiters expSchema)]
                ]
         in
            checkCoverage
                . cover 50 (length fillings >= 2) "2+ empty holes"
                . cover
                    20
                    (any ((>= 4) . DT.length . snd) delimitedFillings)
                    "a long filling"
                . cover
                    20
                    (any startsInside delimitedFillings)
                    "a filling holds a delimiter start"
                . cover
                    10
                    (any heldBack delimitedFillings)
                    "a filling ends in part of a delimiter"
                $ property True
  where
    -- The filling holds the delimiter's first character.
    startsInside :: (Text, Text) -> Bool
    startsInside (delimiterText, filling) =
        not (DT.null delimiterText)
            && DT.take 1 delimiterText `DT.isInfixOf` filling

    -- The filling ends with a proper prefix of its delimiter.
    heldBack :: (Text, Text) -> Bool
    heldBack (delimiterText, filling) =
        any (`DT.isSuffixOf` filling) (prefixes delimiterText)

-- | A case of 'prop_cutEndsAtDelimiter'. A record, so that no two fields
-- of one type can be swapped.
data CutCase = CutCase
    { cutDelimiter :: Text
    -- ^ The delimiter the text is cut before.
    , cutDrawn :: Text
    -- ^ The text drawn.
    , cutResult :: Text
    -- ^ What 'genEndingBefore' keeps of the drawn text.
    }
    deriving (Show)

-- | A delimiter, a text, and what 'genEndingBefore' keeps of the text.
-- Half the delimiters are over the alphabet @ab@, so that they overlap
-- themselves (@aa@, @aba@); the rest are of any characters. The text's
-- characters are half the time the delimiter's own, so that it holds the
-- delimiter or parts of it; half the texts end in a proper prefix of the
-- delimiter, which only the delimiter appended to the text completes.
-- Every length grows with QuickCheck's size, and the empty delimiter and
-- the empty text are included.
genCutCase :: Gen CutCase
genCutCase = do
    delimiterText <- genAlphabetOrAnyText "ab"
    baseText <- genBiasedText delimiterText
    endText <-
        frequency $
            (1, pure "")
                : [ (1, elements (prefixes delimiterText))
                  | DT.length delimiterText > 1
                  ]
    let
        -- The text drawn: the base, then the ending.
        drawnText :: Text
        drawnText = baseText <> endText
    CutCase delimiterText drawnText
        <$> genEndingBefore delimiterText (pure drawnText)

-- | The cut keeps a prefix of the text drawn, and the delimiter first
-- occurs right after what it keeps ('endsAt'), for any delimiter and any
-- text.
prop_cutEndsAtDelimiter :: Property
prop_cutEndsAtDelimiter =
    forAll genCutCase $ \cutCase ->
        covering
            [ atLeast 3.5 "the cut shortens the text" cutShortens
            , atLeast 25 "the text ends in part of the delimiter" endsInPart
            , atLeast 2.5 "the empty delimiter" (DT.null . cutDelimiter)
            , atLeast 1.2 "a non-empty text cut to empty" cutToEmpty
            , atLeast 1 "the occurrence runs into the delimiter" runsInto
            ]
            cutCase
            $ cutResult cutCase `DT.isPrefixOf` cutDrawn cutCase
                .&&. endsAt (cutDelimiter cutCase) (cutResult cutCase)
  where
    -- The cut keeps less than the text drawn.
    cutShortens :: CutCase -> Bool
    cutShortens cutCase =
        DT.length (cutResult cutCase) < DT.length (cutDrawn cutCase)

    -- The text drawn ends in a proper prefix of the delimiter.
    endsInPart :: CutCase -> Bool
    endsInPart cutCase =
        any
            (`DT.isSuffixOf` cutDrawn cutCase)
            (prefixes (cutDelimiter cutCase))

    -- The text drawn is not empty, and the cut keeps none of it.
    cutToEmpty :: CutCase -> Bool
    cutToEmpty cutCase =
        not (DT.null (cutDrawn cutCase)) && DT.null (cutResult cutCase)

    -- The cut shortens the text, though the delimiter doesn't occur in
    -- it: the first occurrence starts in the text and ends in the
    -- delimiter appended.
    runsInto :: CutCase -> Bool
    runsInto cutCase =
        cutShortens cutCase
            && not (cutDelimiter cutCase `DT.isInfixOf` cutDrawn cutCase)

-- | Where a schema and its rendering come from ('genSchemaRendering').
data RenderingSource
    = -- | A delimited schema, its empty holes repeated or not, rendered with
      -- its fillings.
      FromDelimited
    | -- | A schema with an ambiguous hole, rendered up to that hole.
      FromAmbiguous
    | -- | Any schema the public API builds, rendered with random fillings.
      FromReachable
    deriving (Eq, Show)

-- | A schema, the filling of each empty hole the rendering holds, and the
-- rendering, from one of three sources, a third each: a delimited schema,
-- its empty holes repeated or not, rendered with its fillings
-- ('genDelimitedInput'); a schema with an ambiguous hole, rendered up to
-- that hole; or any schema the public API builds, rendered with random
-- fillings ('genReachableRendering').
genSchemaRendering
    :: Gen (RenderingSource, (HExp Text Text, [(HoleIndex, Text)], Text))
genSchemaRendering =
    oneof
        [ (,) FromDelimited <$> genDelimitedInput
        , (,) FromAmbiguous <$> genAmbiguousRendering
        , (,) FromReachable <$> genReachableRendering
        ]
  where
    -- A schema with an ambiguous hole, the filling of each empty hole
    -- before it, and what the schema renders before that hole with them.
    genAmbiguousRendering :: Gen (HExp Text Text, [(HoleIndex, Text)], Text)
    genAmbiguousRendering =
        ( \(expSchema, _, fillings, textBefore) ->
            (expSchema, fillings, textBefore)
        )
            <$> genAmbiguousInput

-- | How a fold's end hands back: how much of the end of the delimiter,
-- then which text read and how much of its end. Each count is taken
-- modulo what there is to take, so every choice is a suffix of the
-- delimiter followed by a suffix of a text read. A record, so that the
-- three counts can't be swapped.
data HandBackChoice = HandBackChoice
    { delimiterSuffixLength :: NonNegative Int
    -- ^ How many characters of the end of the delimiter.
    , fedTextPosition :: NonNegative Int
    -- ^ Which text read, counted from the last.
    , fedSuffixLength :: NonNegative Int
    -- ^ How many characters of the end of that text.
    }
    deriving (Show)

-- | Each count drawn by QuickCheck's 'arbitrary', so that it grows with
-- the size.
instance Arbitrary HandBackChoice where
    arbitrary :: Gen HandBackChoice
    arbitrary = HandBackChoice <$> arbitrary <*> arbitrary <*> arbitrary

-- | A case of 'prop_fedTextsArePieceSuffixes'. A record, so that no two
-- fields of one type can be swapped.
data FedSuffixCase = FedSuffixCase
    { expFedSuffixSchema :: HExp Text Text
    -- ^ The schema matched.
    , fedSuffixSource :: RenderingSource
    -- ^ Where the input comes from.
    , fedSuffixFillings :: [(HoleIndex, Text)]
    -- ^ The text the input holds at each empty index, for the covers.
    , fedSuffixPieces :: [Text]
    -- ^ The input, what the schema renders with the fillings, then any
    -- text, cut at random points, empty pieces included.
    , fedSuffixForbidden :: ForbiddenCharacters
    -- ^ The characters the delimited folds forbid.
    , fedSuffixHoleFolds
        :: RandomFunction
            HoleIndex
            ( Maybe
                ( Maybe RandomChunksFold
                , RandomFunction [Text] HandBackChoice
                )
            )
    -- ^ Each index's fold: with 'Nothing', its delimited fold; with
    -- @Just (randomFold, handBackChoices)@, the delimited fold, or the
    -- random fold if there is one, with every hand-back re-chosen by the
    -- chunks read.
    }
    deriving (Show)

-- | Smaller fed-suffix cases: the schema, the pieces or the forbidden
-- characters shrunk, each on its own. The input of a case with a smaller
-- schema or other pieces is no rendering any more, so it has no fillings.
shrinkFedSuffixCase :: FedSuffixCase -> [FedSuffixCase]
shrinkFedSuffixCase fedSuffixCase =
    [ anyInputCase{expFedSuffixSchema = expShrunk}
    | expShrunk <- shrinkSchema (expFedSuffixSchema fedSuffixCase)
    ]
        <> [ anyInputCase{fedSuffixPieces = pieces}
           | pieces <- shrink (fedSuffixPieces fedSuffixCase)
           ]
        <> [ fedSuffixCase{fedSuffixForbidden = forbidden}
           | forbidden <- shrinkForbidden (fedSuffixForbidden fedSuffixCase)
           ]
  where
    -- The case, with any schema and any input.
    anyInputCase :: FedSuffixCase
    anyInputCase =
        fedSuffixCase{fedSuffixSource = FromReachable, fedSuffixFillings = []}

-- | Every fed text is a suffix of a piece: every text the matcher feeds a
-- fold is empty or a suffix of one piece. Each index is read by any fold
-- that hands back fed suffixes of its first delimiter: whenever it ends
-- while reading on, it hands back a suffix of that delimiter, then a
-- suffix of one of the texts it was fed. The fold is the delimited fold,
-- forbidding random characters; or it, or a random fold whose other
-- outputs are anything, with every hand-back re-chosen at random among
-- those. Nothing is asked of a fold before it is fed: a random fold may
-- have ended already, handing back any text, biased to start with part of
-- the delimiter. Every fold is guarded so that it rejects with
-- 'pieceGuardReason' when fed any other text. After each piece, and after
-- the finish, the guarded match is 'alike' the unguarded one, with the
-- same message. A matcher that re-read the filling so far, joined pieces
-- before feeding them, or went on from a fold's end before feeding it,
-- would feed other texts. The schema is delimited, ambiguous, or any
-- reachable one; the input is a rendering of it followed by any text, cut
-- anywhere, empty pieces included. An input with at most
-- 'mostSplitsChecked' splits is also checked on every split 'allSplits'
-- lists.
prop_fedTextsArePieceSuffixes :: Property
prop_fedTextsArePieceSuffixes =
    checkCoverage $
        forAllShrink genFedSuffixCase shrinkFedSuffixCase sameWhenGuarded
  where
    -- A schema, an input for it in pieces, and the forbidden characters.
    genFedSuffixCase :: Gen FedSuffixCase
    genFedSuffixCase = do
        (source, (expSchema, fillings, renderedText)) <- genSchemaRendering
        textAfter <- arbitrary
        let
            -- What the schema renders, then any text.
            inputText :: Text
            inputText = renderedText <> textAfter
        pieces <-
            frequency
                [(1, genSplits inputText), (1, genShortPieces inputText)]
        forbidden <-
            ForbiddenCharacters <$> genBiasedText inputText
        -- Mostly the delimited fold, whose matches get furthest. A fold
        -- with re-chosen hand-backs is the delimited one half the time,
        -- not QuickCheck's quarter, so that its ends come where a match
        -- goes on from them.
        holeFolds <-
            genRandomFunction
                ( frequency
                    [ (2, pure Nothing)
                    ,
                        ( 1
                        , curry Just
                            <$> frequency
                                [(1, pure Nothing), (1, Just <$> arbitrary)]
                            <*> arbitrary
                        )
                    ]
                )
        pure
            FedSuffixCase
                { expFedSuffixSchema = expSchema
                , fedSuffixSource = source
                , fedSuffixFillings = fillings
                , fedSuffixPieces = pieces
                , fedSuffixForbidden = forbidden
                , fedSuffixHoleFolds = holeFolds
                }

    -- The text cut into non-empty pieces, each length drawn anew at a
    -- random size ('atRandomSize'): mostly short pieces, so that fillings
    -- and delimiters span several, but any length up to the size.
    genShortPieces :: Text -> Gen [Text]
    genShortPieces text
        | DT.null text = pure []
        | otherwise = do
            pieceLength <-
                atRandomSize (sized (\size -> choose (1, max 1 size)))
            (DT.take pieceLength text :)
                <$> genShortPieces (DT.drop pieceLength text)

    -- After each piece, and after the finish, the guarded match is alike
    -- the unguarded one.
    sameWhenGuarded :: FedSuffixCase -> Property
    sameWhenGuarded
        FedSuffixCase
            { expFedSuffixSchema = expSchema
            , fedSuffixSource = source
            , fedSuffixFillings = fillings
            , fedSuffixPieces = pieces
            , fedSuffixForbidden = forbidden
            , fedSuffixHoleFolds = holeFolds
            } =
            cover 15 (source == FromDelimited) "a delimited schema"
                . cover 15 (source == FromAmbiguous) "an ambiguous schema"
                . cover 15 (source == FromReachable) "a reachable schema"
                . cover
                    28
                    (randomAtSomeHole (emptyHoles expSchema) randomFolds)
                    "a random fold reads an empty hole"
                . cover
                    27
                    (randomAtLiteralHole randomFolds expSchema)
                    "a random fold at a filled or plugged hole"
                . cover
                    10
                    (any endedBeforeFed (emptyHoles expSchema))
                    "a random fold has ended before it is fed"
                $ forDrawnAndListedSplits
                    mostSplitsChecked
                    pieces
                    [ onSomeSplit 35 "a filling spans a cut" fillingSpansCut
                    , onSomeSplit
                        35
                        "a fold starts inside a piece"
                        foldStartsMidPiece
                    , onSomeSplit 30 "a delimiter spans a cut" delimiterSpansCut
                    , withAnEmptyPiece 14
                    , onSomeSplit 28 "a fold rejects" rejectsSomewhere
                    , onSomeSplit
                        8
                        "the match is done"
                        (isDone . plainFinished)
                    , inThreeOrMorePieces 45
                    , everySplitChecked 3
                    , onSomeSplit
                        3
                        "a re-chosen hand-back changes the match"
                        (resultsDiffer plainFolds baseFolds expSchema)
                    ]
                    alikeOnSplit
          where
            -- The whole input.
            inputText :: Text
            inputText = DT.concat pieces

            -- Each index's random fold, if it has one.
            randomFolds :: RandomFunction HoleIndex (Maybe RandomChunksFold)
            randomFolds = (>>= fst) <$> holeFolds

            -- Whether the index's random fold has ended, without
            -- rejecting, before it is fed: a scan that looked at a fold
            -- before feeding it would go on from that end.
            endedBeforeFed :: HoleIndex -> Bool
            endedBeforeFed index =
                maybe
                    False
                    ( \randomFold ->
                        let
                            -- The random fold, before it reads anything.
                            freshFold :: FillingFold Text
                            freshFold = randomChunksFoldOf randomFold
                         in
                            isNothing (fillingRejected freshFold)
                                && isJust (fillingEnded freshFold)
                    )
                    (applyRandom randomFolds index)

            -- Each index read by the delimited fold of its first
            -- delimiter, or by its random fold, before any hand-back is
            -- re-chosen.
            baseFolds :: HoleIndex -> FillingFold Text
            baseFolds =
                delimitedOrRandom
                    (delimitedFolds forbidden expSchema)
                    (fmap randomChunksFoldOf <$> randomFolds)

            -- Each index read by its base fold, with every hand-back
            -- re-chosen where the case says so.
            plainFolds :: HoleIndex -> FillingFold Text
            plainFolds index =
                maybe
                    id
                    (handingBackFedSuffixes index . snd)
                    (applyRandom holeFolds index)
                    (baseFolds index)

            -- The fold, with the hand-back of each end re-chosen by the
            -- random choice at the chunks read. After a text read: a
            -- suffix of the index's delimiter, then a suffix of one of the
            -- texts read. Before any: a suffix of the delimiter, then the
            -- fold's own hand-back. An end costs O(k + n) more, for k
            -- chunks read and n characters taken.
            handingBackFedSuffixes
                :: HoleIndex
                -> RandomFunction [Text] HandBackChoice
                -> FillingFold Text
                -> FillingFold Text
            handingBackFedSuffixes index handBackChoices =
                mapEnds
                    ( \chunksRead (filling, handedBack) ->
                        (filling, handBackAfter chunksRead handedBack)
                    )
              where
                -- The hand-back of an end after the chunks read, last
                -- first, given the fold's own. Before any text, nothing is
                -- asked of a fold, so any text will do: the fold's own,
                -- after a random suffix of the delimiter, so that it may
                -- pass the literal and reach the next hole. After a text,
                -- the random choice's.
                handBackAfter :: [Text] -> Text -> Text
                handBackAfter [] handedBack =
                    delimiterPart (applyRandom handBackChoices [])
                        <> handedBack
                handBackAfter chunksRead _ =
                    chosenHandBack
                        (applyRandom handBackChoices chunksRead)
                        chunksRead

                -- The suffix of the delimiter that the choice picks.
                delimiterPart :: HandBackChoice -> Text
                delimiterPart
                    HandBackChoice
                        { delimiterSuffixLength = NonNegative delimiterCount
                        } =
                        DT.takeEnd
                            (delimiterCount `mod` (DT.length delimiterText + 1))
                            delimiterText

                -- The index's delimiter.
                delimiterText :: Text
                delimiterText = holeDelimiter expSchema index

                -- What the choice hands back, from the chunks read, last
                -- first.
                chosenHandBack :: HandBackChoice -> [Text] -> Text
                chosenHandBack
                    handBackChoice@HandBackChoice
                        { fedTextPosition = NonNegative position
                        , fedSuffixLength = NonNegative suffixCount
                        }
                    chunksRead =
                        delimiterPart handBackChoice
                            <> DT.takeEnd
                                (suffixCount `mod` (DT.length fedText + 1))
                                fedText
                      where
                        -- The text read that the choice picks, or the empty
                        -- text if none is.
                        fedText :: Text
                        fedText =
                            fromMaybe
                                ""
                                (listToMaybe (drop textsSkipped chunksRead))

                        -- How many texts read, from the last, come before
                        -- the one picked.
                        textsSkipped :: Int
                        textsSkipped = position `mod` max 1 (length chunksRead)

            -- After each piece of the split, and after the finish, the
            -- guarded match is alike the unguarded one.
            alikeOnSplit :: [Text] -> Property
            alikeOnSplit splitPieces =
                conjoin
                    ( zipWith
                        alikeWithMessage
                        ( stepResults
                            (guardedFolds splitPieces)
                            expSchema
                            splitPieces
                        )
                        (stepResults plainFolds expSchema splitPieces)
                    )

            -- The same folds, each rejecting when fed a text that ends no
            -- piece of the split.
            guardedFolds :: [Text] -> HoleIndex -> FillingFold Text
            guardedFolds splitPieces =
                guardedFold (isPieceSuffix splitPieces) pieceGuardReason
                    . plainFolds

            -- The unguarded match of the split, finished.
            plainFinished :: [Text] -> IncResult Text Text
            plainFinished = feedAll plainFolds expSchema

            -- Where each empty index's first filling starts and ends, and
            -- where its delimiter ends, in the input.
            fillingPositions :: [(Int, Int, Int)]
            fillingPositions = fillingSpans expSchema fillings

            -- The positions inside the input where one piece of the split
            -- ends and the next starts.
            innerCuts :: [Text] -> [Int]
            innerCuts splitPieces =
                filter
                    (\cut -> cut > 0 && cut < DT.length inputText)
                    (scanl1 (+) (map DT.length splitPieces))

            -- Whether a cut of the split falls strictly between the two
            -- positions.
            cutBetween :: [Text] -> Int -> Int -> Bool
            cutBetween splitPieces fromPosition toPosition =
                any
                    (\cut -> fromPosition < cut && cut < toPosition)
                    (innerCuts splitPieces)

            -- A filling spans a cut of the split, so its fold is fed
            -- several pieces.
            fillingSpansCut :: [Text] -> Bool
            fillingSpansCut splitPieces =
                any
                    ( \(fillingStart, fillingEnd, _) ->
                        cutBetween splitPieces fillingStart fillingEnd
                    )
                    fillingPositions

            -- A filling starts inside a piece of the split, so its fold
            -- starts on a proper suffix of it.
            foldStartsMidPiece :: [Text] -> Bool
            foldStartsMidPiece splitPieces =
                any
                    ( \(fillingStart, _, _) ->
                        fillingStart > 0
                            && fillingStart < DT.length inputText
                            && fillingStart `notElem` innerCuts splitPieces
                    )
                    fillingPositions

            -- A delimiter spans a cut of the split, so its start is held
            -- back, then handed back.
            delimiterSpansCut :: [Text] -> Bool
            delimiterSpansCut splitPieces =
                any
                    ( \(_, delimiterStart, delimiterEnd) ->
                        cutBetween splitPieces delimiterStart delimiterEnd
                    )
                    fillingPositions

            -- The unguarded match of the split fails at a fold's rejection.
            rejectsSomewhere :: [Text] -> Bool
            rejectsSomewhere = failsAtRejection . plainFinished

    -- The same outcome and views, and the same message.
    alikeWithMessage :: IncResult Text Text -> IncResult Text Text -> Property
    alikeWithMessage guardedResult plainResult =
        alike guardedResult plainResult
            .&&. failMsg guardedResult === failMsg plainResult

    -- Whether the text is empty or a suffix of one of the pieces.
    isPieceSuffix :: [Text] -> Text -> Bool
    isPieceSuffix pieces fedText =
        DT.null fedText || any (fedText `DT.isSuffixOf`) pieces

    -- The guard's reason: two characters or more, so no delimited fold
    -- gives it.
    pieceGuardReason :: Text
    pieceGuardReason = "fed a text that ends no piece"

    -- Where each empty index's first filling starts and ends, and where
    -- its delimiter ends, in what the schema renders with the fillings.
    fillingSpans :: HExp Text Text -> [(HoleIndex, Text)] -> [(Int, Int, Int)]
    fillingSpans expSchema fillings =
        [ (fillingStart, fillingEnd, fillingEnd + DT.length delimiterText)
        | ((isFirst, fillingStart, fillingEnd), (_, delimiterText)) <-
            zip
                (occurrencesFrom 0 [] (schemaPieces expSchema))
                (delimiters expSchema)
        , isFirst
        ]
      where
        -- Each occurrence of an empty hole, from the position on, past the
        -- indices already seen: whether it is the first, and where its
        -- filling starts and ends.
        occurrencesFrom
            :: Int
            -> [HoleIndex]
            -> [Either HoleIndex Text]
            -> [(Bool, Int, Int)]
        occurrencesFrom position seenHoles schemaParts = case schemaParts of
            [] -> []
            Right literalText : laterParts ->
                occurrencesFrom
                    (position + DT.length literalText)
                    seenHoles
                    laterParts
            Left hole : laterParts ->
                let
                    -- Where the hole's filling ends.
                    fillingEnd :: Int
                    fillingEnd =
                        position
                            + DT.length (fromMaybe "" (lookup hole fillings))
                 in
                    (hole `notElem` seenHoles, position, fillingEnd)
                        : occurrencesFrom
                            fillingEnd
                            (hole : seenHoles)
                            laterParts

-- | Early and late rejection fail alike: on a delimited schema matched
-- against its text with fillings that end where their delimiters start,
-- cut into non-empty pieces, with any forbidden characters, the delimited
-- fold that rejects a filling as soon as it reads a forbidden character
-- fails the match with the same message as the delimited fold that checks
-- its filling only at its end ('validateFold' with 'rejectForbidden'), or
-- neither fails; and the early one fails after no later piece. The
-- forbidden characters are drawn half the time from the schema's literals
-- and the fillings, so that fillings and delimiters often hold one. An
-- input of at most 18 characters is checked in every split
-- into non-empty pieces, a longer one in a random split.
prop_earlyFailure :: Property
prop_earlyFailure = forAll genFilledInput $ \(schema, fillings, inputText) ->
    forAll (genForbiddenOver (forbiddenPool schema fillings)) $ \forbidden ->
        let
            -- Each empty hole read by the fold that rejects early.
            early :: HoleIndex -> FillingFold Text
            early = delimitedFolds forbidden schema

            -- Each empty hole read by the fold that checks its filling at
            -- its end.
            atItsEnd :: HoleIndex -> FillingFold Text
            atItsEnd =
                validateFold (rejectForbidden forbidden)
                    . delimitedFolds forbidNothing schema

            -- The count of results, after each piece and then at the end
            -- of input, before the first that fails, on the pieces.
            firstFailure
                :: (HoleIndex -> FillingFold Text) -> [Text] -> Int
            firstFailure holeFolds pieces =
                fromMaybe maxBound . findIndex (isJust . failMsg) $
                    stepResults holeFolds schema pieces

            -- Both folds fail alike on the pieces, the early one no later.
            failsAlike :: [Text] -> Property
            failsAlike pieces =
                failMsg (feedAll early schema pieces)
                    === failMsg (feedAll atItsEnd schema pieces)
                    .&&. firstFailure early pieces
                        <= firstFailure atItsEnd pieces

            -- Whether a filling holds a forbidden character.
            fillingHoldsForbidden :: Bool
            fillingHoldsForbidden =
                any (isJust . firstForbidden forbidden . snd) fillings
         in
            checkCoverage
                . cover
                    42
                    fillingHoldsForbidden
                    "a filling holds a forbidden character"
                . cover
                    40
                    (forbidsDelimiter schema forbidden)
                    "a delimiter character forbidden"
                . cover 2.5 (forbidsNothing forbidden) "nothing forbidden"
                $ forSplitsToCheck
                    mostSplitsChecked
                    inputText
                    [ inThreeOrMorePieces 44
                    , inUnequalPieces 43
                    , everySplitChecked 3
                    ]
                    failsAlike

-- | A case of 'prop_rejectingFold'. A record, so that no two fields of one
-- type can be swapped.
data RejectingCase = RejectingCase
    { expRejecting :: HExp Text Text
    -- ^ The schema matched.
    , rejectedHole :: HoleIndex
    -- ^ The empty hole whose fold rejects, at its first occurrence.
    , rejectionReason :: Text
    -- ^ The reason that hole's fold rejects with.
    , rejectingFold :: Maybe RandomChunksFold
    -- ^ That hole's fold: 'rejectedFold' ('Nothing'), or a random fold of
    -- the chunks read made to reject ('rejectingAlways').
    , rejectingFillings :: [(HoleIndex, Text)]
    -- ^ The filling of each empty index before the rejected hole.
    , rejectingTextAfter :: Text
    -- ^ The input after what the schema renders before the hole.
    , rejectingForbidden :: ForbiddenCharacters
    -- ^ The characters the delimited folds before the hole forbid.
    , rejectingLaterFolds :: RandomFunction HoleIndex (Maybe RandomChunksFold)
    -- ^ The fold of every other index: the delimited one ('Nothing'), or a
    -- random fold.
    , rejectingAfterEnd :: RandomFunction HoleIndex RandomChunksFold
    -- ^ For each empty index before the rejected hole, the random fold its
    -- fold shows where it may differ from the delimited one: before the
    -- first text read, and past a rejection or an end.
    }
    deriving (Show)

-- | The table of a rejecting case's choice of fold for each hole.
rejectingCaseTables :: RejectingCase -> [String]
rejectingCaseTables rejectingCase =
    holeChoiceTables
        (describeRandomFold <$> rejectingLaterFolds rejectingCase)
        (expRejecting rejectingCase)

-- | A schema with a filling for each empty hole it may reject at, a
-- rejected hole among those, the fillings before it, any input from
-- there on, and the folds.
genRejectingCase :: Gen RejectingCase
genRejectingCase = do
    (expSchema, fillings) <- oneof [genFromDelimited, genFromAmbiguous]
    hole <- elements (map fst fillings)
    let
        -- The fillings of the empty indices whose first occurrence comes
        -- before the hole.
        fillingsBefore :: [(HoleIndex, Text)]
        fillingsBefore =
            filter
                ((`elem` emptyHolesBefore expSchema hole) . fst)
                fillings
    textAfter <- arbitrary
    forbidden <- genForbiddenOutside expSchema (map snd fillingsBefore)
    reason <- arbitrary
    holeFold <- oneof [pure Nothing, Just <$> arbitrary]
    laterFolds <- arbitrary
    afterEnd <- arbitrary
    pure
        RejectingCase
            { expRejecting = expSchema
            , rejectedHole = hole
            , rejectionReason = reason
            , rejectingFold = holeFold
            , rejectingFillings = fillingsBefore
            , rejectingTextAfter = textAfter
            , rejectingForbidden = forbidden
            , rejectingLaterFolds = laterFolds
            , rejectingAfterEnd = afterEnd
            }
  where
    -- A delimited schema, its empty holes repeated or not, with at least
    -- one empty hole, and the filling of each empty index.
    genFromDelimited :: Gen (HExp Text Text, [(HoleIndex, Text)])
    genFromDelimited =
        ( (\(expSchema, fillings, _) -> (expSchema, fillings))
            <$> genDelimitedInput
        )
            `suchThat` (not . null . snd)

    -- A schema with an ambiguous hole and an empty hole before it, and
    -- the filling of each empty hole before the first ambiguous one.
    genFromAmbiguous :: Gen (HExp Text Text, [(HoleIndex, Text)])
    genFromAmbiguous =
        ( (\(expSchema, _, fillings, _) -> (expSchema, fillings))
            <$> genAmbiguousInput
        )
            `suchThat` (not . null . snd)

-- | Smaller rejecting cases: the schema and its fillings shrunk
-- ('shrinkUpToHole') while the rejected hole stays delimited, or the text
-- after, the reason or the forbidden characters shrunk. The delimited folds
-- still forbid no character that a filling holds.
shrinkRejectingCase :: RejectingCase -> [RejectingCase]
shrinkRejectingCase rejectingCase =
    [ rejectingCase
        { expRejecting = expShrunk
        , rejectingFillings = fillings
        , rejectingForbidden =
            forbiddenOutside
                (map snd fillings)
                (rejectingForbidden rejectingCase)
        }
    | (expShrunk, fillings) <-
        shrinkUpToHole
            (rejectedHole rejectingCase)
            (expRejecting rejectingCase, rejectingFillings rejectingCase)
    , rejectedHole rejectingCase `notElem` undelimitedHoles expShrunk
    ]
        <> [ rejectingCase{rejectingTextAfter = textAfter}
           | textAfter <- shrink (rejectingTextAfter rejectingCase)
           ]
        <> [ rejectingCase{rejectionReason = reason}
           | reason <- shrink (rejectionReason rejectingCase)
           ]
        <> [ rejectingCase{rejectingForbidden = forbidden}
           | forbidden <-
                forbiddenOutside (map snd (rejectingFillings rejectingCase))
                    <$> shrinkForbidden (rejectingForbidden rejectingCase)
           ]

-- | A rejecting case's input: what the schema renders before the rejected
-- hole, then the text after.
rejectingInput :: RejectingCase -> Text
rejectingInput rejectingCase =
    renderedBefore
        (expRejecting rejectingCase)
        (rejectingFillings rejectingCase)
        (rejectedHole rejectingCase)
        <> rejectingTextAfter rejectingCase

-- | A rejecting case's folds: the rejected hole read by its rejecting fold,
-- each empty hole before it by a fold that agrees with its delimited fold
-- until they end, and every other hole by its delimited or its random fold.
rejectingCaseFolds :: RejectingCase -> HoleIndex -> FillingFold Text
rejectingCaseFolds rejectingCase index
    | index == rejectedHole rejectingCase =
        maybe
            (rejectedFold (rejectionReason rejectingCase))
            ( rejectingAlways (rejectionReason rejectingCase)
                . randomChunksFoldOf
            )
            (rejectingFold rejectingCase)
    | otherwise =
        agreeingAt
            (map fst (rejectingFillings rejectingCase))
            (rejectingAfterEnd rejectingCase)
            (rejectingLaterFolds rejectingCase)
            ( delimitedFolds
                (rejectingForbidden rejectingCase)
                (expRejecting rejectingCase)
            )
            index

-- | The matcher's message for a rejecting case's hole.
rejectingMessage :: RejectingCase -> String
rejectingMessage rejectingCase =
    rejectedMsg (rejectedHole rejectingCase) (rejectionReason rejectingCase)

-- | 'shrinkRejectingCase' stays inside its property's domain: a case reached
-- by shrinking still fails at its rejected hole, for its reason.
prop_shrunkRejectingCase :: Property
prop_shrunkRejectingCase =
    shrinkingStaysInside
        (oneof [genRejectingCase, forbidsShrunk <$> genRejectingCase])
        shrinkRejectingCase
        (showWithTables rejectingCaseTables)
        [ atLeast 30 "a filling before the hole" $
            any (not . DT.null . snd) . rejectingFillings
        , atLeast 45 "a forbidden character" $
            not . forbidsNothing . rejectingForbidden
        ]
        ( \rejectingCase ->
            failMsg
                ( feedPieces
                    (rejectingCaseFolds rejectingCase)
                    (expRejecting rejectingCase)
                    [rejectingInput rejectingCase]
                )
                === Just (rejectingMessage rejectingCase)
        )
  where
    -- The case, also forbidding the characters fillings shrink to.
    forbidsShrunk :: RejectingCase -> RejectingCase
    forbidsShrunk rejectingCase =
        rejectingCase
            { rejectingForbidden =
                alsoForbidShrunk
                    (rejectingFillings rejectingCase)
                    (rejectingForbidden rejectingCase)
            }

-- | A rejecting fold fails the match at its hole. Take an empty hole of a
-- schema, at its first occurrence, with no ambiguous hole up to it, whose
-- fold rejects with a reason whatever it reads: 'rejectedFold', or a fold
-- whose other outputs are random. Each empty hole before it has a filling
-- that ends where its delimiter starts, and is read by a fold that agrees,
-- until they end, with the delimited fold of its delimiter, and is random
-- wherever else the two may differ ('agreeingAt'); the delimited folds
-- forbid random characters that no such filling holds. Every other hole is
-- read by the delimited fold or by a random fold, lawful or not: the match
-- never calls its fold. Then any input that starts with what the schema
-- renders before the hole, cut into non-empty pieces, fails with that
-- hole's rejection before any finish, and so does
-- its finish. Half the schemas are delimited, their empty holes repeated
-- or not; half have ambiguous holes after the rejected one. With no
-- rejecting fold, the match recovers the fillings ('prop_roundTrip'). An
-- input of at most 18 characters is checked in every split
-- into non-empty pieces, a longer one in a random split.
prop_rejectingFold :: Property
prop_rejectingFold =
    checkCoverage
        ( forAllShrinkShow
            genRejectingCase
            shrinkRejectingCase
            (showWithTables rejectingCaseTables)
            failsAtRejected
        )
  where
    -- The match of the input fails with the rejected hole's message,
    -- before the finish and after it, on every split checked.
    failsAtRejected :: RejectingCase -> Property
    failsAtRejected
        rejectingCase@RejectingCase
            { expRejecting = expSchema
            , rejectedHole = hole
            , rejectionReason = reason
            , rejectingFold = holeFold
            , rejectingFillings = fillingsBefore
            , rejectingTextAfter = textAfter
            , rejectingForbidden = forbidden
            , rejectingLaterFolds = laterFolds
            } =
            cover 10 repeatedEmpty "a repeated empty index"
                . cover 22 ambiguousAfter "an ambiguous hole after it"
                . cover 30 (not (null fillingsBefore)) "an empty hole before it"
                . cover 45 (not (DT.null textAfter)) "text after"
                . cover 40 randomLater "a random fold at a later empty hole"
                . cover 25 (isJust holeFold) "a random rejecting fold"
                . cover 2 (DT.null reason) "an empty reason"
                . cover 45 (DT.length reason >= 2) "a reason of 2+ characters"
                . cover
                    40
                    (forbidsDelimiter expSchema forbidden)
                    "forbids a delimiter"
                $ forSplitsToCheck
                    mostSplitsChecked
                    inputText
                    [ inThreeOrMorePieces 40
                    , inUnequalPieces 40
                    , atLeast
                        23
                        "a random rejecting fold and 2+ pieces"
                        ( \splitsToCheck ->
                            isJust holeFold
                                && any ((>= 2) . length) splitsToCheck
                        )
                    , onSomeSplit
                        32
                        "a fold ends before the finish"
                        (foldEndsBeforeFinish caseFolds expSchema)
                    , everySplitChecked 5
                    ]
                    failsOnPieces
          where
            -- The case's input.
            inputText :: Text
            inputText = rejectingInput rejectingCase

            -- The match of the pieces fails with the hole's message, before
            -- the finish and after it.
            failsOnPieces :: [Text] -> Property
            failsOnPieces pieces =
                failMsg matchResult === Just expectedMessage
                    .&&. failMsg (finishIncremental matchResult)
                        === Just expectedMessage
              where
                -- The match of the pieces, not finished.
                matchResult :: IncResult Text Text
                matchResult = feedPieces caseFolds expSchema pieces

            -- The case's folds.
            caseFolds :: HoleIndex -> FillingFold Text
            caseFolds = rejectingCaseFolds rejectingCase

            -- The matcher's message for the rejected hole.
            expectedMessage :: String
            expectedMessage = rejectingMessage rejectingCase

            -- Whether some empty index occurs more than once.
            repeatedEmpty :: Bool
            repeatedEmpty =
                any (`elem` repeatedHoles expSchema) (emptyHoles expSchema)

            -- Whether the schema has an ambiguous hole, which comes after
            -- the rejected one.
            ambiguousAfter :: Bool
            ambiguousAfter = not (null (ambiguousHoles expSchema))

            -- Whether an empty index after the rejected hole has a random
            -- fold.
            randomLater :: Bool
            randomLater =
                randomAtSomeHole
                    ( filter
                        (`notElem` (hole : map fst fillingsBefore))
                        (emptyHoles expSchema)
                    )
                    laterFolds

-- | A one-hole match: the text before the hole, the text after it, which
-- ends its filling, and the characters its fold rejects. A record, so that
-- none can be passed as another.
data RejectionSetting = RejectionSetting
    { openingText :: Text
    -- ^ The text before the hole, read by the schema's literal.
    , closingText :: Text
    -- ^ The text after the hole: the hole fold's delimiter.
    , forbiddenCharacters :: ForbiddenCharacters
    -- ^ The characters the hole's fold rejects.
    }
    deriving (Show)

-- | The setting's schema: the opening text, an empty hole 1, then the
-- closing text.
settingSchema :: RejectionSetting -> HExp Text Text
settingSchema setting =
    chunk (openingText setting) +> empty 1 +> chunk (closingText setting)

-- | The setting's hole fold: the tests' delimited fold, ending at the
-- closing text and rejecting the forbidden characters.
settingFold :: RejectionSetting -> FillingFold Text
settingFold setting =
    delimitedFold (forbiddenCharacters setting) (closingText setting)

-- | The setting's forbidden characters, as a text.
forbiddenTextOf :: RejectionSetting -> Text
forbiddenTextOf setting = case forbiddenCharacters setting of
    ForbiddenCharacters forbiddenText -> forbiddenText

-- | Whether a text holds one of the setting's forbidden characters.
holdsForbidden :: RejectionSetting -> Text -> Bool
holdsForbidden setting = DT.any (`DT.elem` forbiddenTextOf setting)

-- | Whether the text read holds a forbidden character past the opening
-- text.
holdsForbiddenPast :: RejectionSetting -> Text -> Bool
holdsForbiddenPast setting textRead =
    holdsForbidden setting (DT.drop (DT.length (openingText setting)) textRead)

-- | A setting the rejection lemmas allow, every length growing with
-- QuickCheck's size: any forbidden characters, and opening and closing
-- texts of any length, each sometimes empty. The opening text draws on the
-- forbidden characters as often as on any character, since both lemmas
-- allow them there. Half the closing texts hold none of them, as the
-- lemma on each step needs; the other half draw on them as the opening
-- text does, which only the lemma at the end of input allows.
genRejectionSetting :: Gen RejectionSetting
genRejectionSetting = do
    forbiddenText <- genAnyText
    closing <-
        oneof
            [ DT.pack
                <$> listOf
                    ( genTextCharacter
                        `suchThat` (`notElemText` forbiddenText)
                    )
            , genBiasedText forbiddenText
            ]
    opening <- genBiasedText forbiddenText
    pure (RejectionSetting opening closing (ForbiddenCharacters forbiddenText))
  where
    -- Whether a character is not in a text.
    notElemText :: Char -> Text -> Bool
    notElemText character = not . DT.elem character

-- | A filling for the setting, of any length, that ends where the closing
-- text starts ('genEndingBefore'). Each character is drawn, by weight,
-- from the forbidden characters, so that rejections are common; from the
-- closing text, so that the filling holds parts of the delimiter; from
-- the opening text; or from any character.
genBracketFilling :: RejectionSetting -> Gen Text
genBracketFilling setting =
    genEndingBefore
        (closingText setting)
        (DT.pack <$> listOf (frequency characterBranches))
  where
    -- The weighted ways to draw a character.
    characterBranches :: [(Int, Gen Char)]
    characterBranches =
        (2, genTextCharacter)
            : [ (2, elements pool)
              | pool <-
                    map
                        DT.unpack
                        [ forbiddenTextOf setting
                        , closingText setting
                        , openingText setting
                        ]
              , not (null pool)
              ]

-- | The failures along the match of a setting's input, the filling given,
-- read in the given pieces. At the end of input, the result has failed
-- exactly when the filling holds a forbidden character. When the closing
-- text holds none, each result after a piece has also failed exactly when
-- the text read past the opening text holds one, so the first failure is
-- on the first step that brings one. A forbidden character in the closing
-- text can be rejected a step late: with the opening @<@, the closing
-- @z>@, @z@ forbidden and the filling @az@, the pieces @<az@ and @z>@ give
-- a partial result after @<az@, since the last @z@ may start the closing
-- text.
rejectionSteps :: RejectionSetting -> Text -> [Text] -> Property
rejectionSteps setting fillingText pieces =
    conjoin $
        (endFailures === [holdsForbidden setting fillingText])
            : [ stepFailures === expectedStepFailures
                    .&&. findIndex id failures
                        === findIndex id (expectedStepFailures <> endFailures)
              | not (holdsForbidden setting (closingText setting))
              ]
  where
    -- Whether each result has failed: after each piece, then at the end of
    -- input.
    failures :: [Bool]
    failures =
        map (isJust . failMsg) $
            stepResults
                (const (settingFold setting))
                (settingSchema setting)
                pieces

    -- Whether each result after a piece has failed, and whether the end of
    -- input's has.
    stepFailures, endFailures :: [Bool]
    (stepFailures, endFailures) = splitAt (length textsRead) failures

    -- Whether each result after a piece should have failed, by the text
    -- read (the empty text, with no pieces).
    expectedStepFailures :: [Bool]
    expectedStepFailures = map (holdsForbiddenPast setting) textsRead

    -- The text read after each piece; the empty text, with no pieces.
    textsRead :: [Text]
    textsRead
        | null pieces = [""]
        | otherwise = drop 1 (scanl (<>) "" pieces)

-- | A rejection fails the match on the very step that reads it, and the
-- match stays failed: fed any first pieces of its input, the match has
-- failed exactly when the text read past the opening text holds a
-- forbidden character, if the closing text holds none. At the end of
-- input, the match has failed exactly when the filling holds one, whatever
-- the closing text holds. The settings are any the rejection lemmas allow
-- ('genRejectionSetting'), and 'rejectionSteps' says what is checked.
-- An input of at most 18 characters is checked in every
-- split into non-empty pieces, a longer one in a random split.
prop_rejectsOnItsStep :: Property
prop_rejectsOnItsStep =
    forAll genRejectionSetting $ \setting ->
        forAll (genBracketFilling setting) $ \fillingText ->
            let inputText :: Text
                inputText =
                    openingText setting <> fillingText <> closingText setting
             in checkCoverage
                    . cover
                        42
                        (holdsForbidden setting fillingText)
                        "the filling holds a forbidden character"
                    . cover
                        45
                        (DT.length (closingText setting) >= 2)
                        "a closing text of 2+ characters"
                    . cover
                        40
                        (DT.length (closingText setting) >= 5)
                        "a closing text of 5+ characters"
                    . cover
                        2
                        (DT.null (closingText setting))
                        "no closing text"
                    . cover
                        22
                        (holdsForbidden setting (closingText setting))
                        "the closing text holds a forbidden character"
                    . cover
                        43
                        (holdsForbidden setting (openingText setting))
                        "the opening text holds a forbidden character"
                    . cover
                        2
                        (DT.null (openingText setting))
                        "no opening text"
                    . cover
                        2
                        (DT.null (forbiddenTextOf setting))
                        "no forbidden characters"
                    . cover
                        47
                        (DT.any (not . isAscii) inputText)
                        "a character outside ASCII"
                    . cover
                        30
                        (DT.length inputText >= 50)
                        "an input of 50+ characters"
                    $ forSplitsToCheck
                        mostSplitsChecked
                        inputText
                        [ inThreeOrMorePieces 46
                        , atLeast
                            21
                            "a step after the first forbidden character"
                            (any (stepAfterForbidden setting))
                        , atLeast
                            41
                            "a piece ends in a start of the closing text"
                            (any (endsInClosingStart setting))
                        , everySplitChecked 6
                        ]
                        (rejectionSteps setting fillingText)
  where
    -- A forbidden character comes past the opening text before the last
    -- piece, so that a later result must stay failed. Counted only where
    -- the steps are checked: when the closing text holds no forbidden
    -- character.
    stepAfterForbidden :: RejectionSetting -> [Text] -> Bool
    stepAfterForbidden setting pieces =
        not (holdsForbidden setting (closingText setting))
            && holdsForbiddenPast
                setting
                (DT.concat (take (length pieces - 1) pieces))

    -- A piece other than the last ends, past the opening text, in a
    -- non-empty proper prefix of the closing text, which the fold holds
    -- back.
    endsInClosingStart :: RejectionSetting -> [Text] -> Bool
    endsInClosingStart setting pieces =
        or
            [ any (`DT.isSuffixOf` textRead) (prefixes (closingText setting))
            | textRead <- textsBeforeLast
            , DT.length textRead > DT.length (openingText setting)
            ]
      where
        -- The text read after each piece but the last.
        textsBeforeLast :: [Text]
        textsBeforeLast = scanl1 (<>) (take (length pieces - 1) pieces)

-- | How the hole of "an empty hole read in pieces" is read.
data ScanFold
    = -- | The tests' delimited fold: the characters it rejects, and its
      -- delimiter.
      ScanDelimited ForbiddenCharacters Text
    | -- | A fold from a random machine ('foldFilling') over 'Int' states,
      -- whose filling is the state, shown as text.
      ScanMachine (RandomMachine Int)
    | -- | The tests' prefix fold ('prefixFoldOf'): it ends at the first
      -- prefix of the text read that the test accepts, so it can end
      -- handing back nothing.
      ScanPrefix (RandomFunction Text PrefixEnd)
    deriving (Show)

-- | The fold a 'ScanFold' stands for.
scanFoldOf :: ScanFold -> FillingFold Text
scanFoldOf (ScanDelimited forbidden delimiterText) =
    delimitedFold forbidden delimiterText
scanFoldOf (ScanPrefix prefixTest) = prefixFoldOf prefixTest
scanFoldOf (ScanMachine machine) = DT.show <$> machineFold machine

-- | The tables of a scan case's random functions, at every prefix of the
-- text its hole reads. A delimited fold has none.
scanTables :: ScanCase -> Text -> [String]
scanTables scanCase body = case scanFold scanCase of
    ScanDelimited _ _ -> []
    ScanMachine machine -> machineTables [body] machine
    ScanPrefix prefixTest -> prefixTestTables [body] prefixTest

-- | A case of "an empty hole read in pieces": the text before the hole, and
-- how the hole is read.
data ScanCase = ScanCase
    { scanOpening :: Text
    -- ^ The text before the hole, read by the schema's literal.
    , scanFold :: ScanFold
    -- ^ How the hole is read.
    }
    deriving (Show)

-- | The index of a case's hole.
scanHole :: HoleIndex
scanHole = 1

-- | The case's schema: the opening text, then the empty hole 'scanHole'
-- that ends it. The match after the filling is then done, with the text
-- the fold handed back left over, so that the continuation shows that text
-- whole.
scanSchema :: ScanCase -> HExp Text Text
scanSchema scanCase = chunk (scanOpening scanCase) +> empty scanHole

-- | A case, every length growing with QuickCheck's size: a third each with
-- the delimited fold of a setting the rejection lemmas allow, with a random
-- machine, and with a prefix fold of a random test, the last two after any
-- opening text.
genScanCase :: Gen ScanCase
genScanCase =
    oneof
        [ fromSetting <$> genRejectionSetting
        , ScanCase <$> genAnyText <*> (ScanMachine <$> arbitrary)
        , ScanCase <$> genAnyText <*> (ScanPrefix <$> arbitrary)
        ]
  where
    -- The setting's opening text, and its delimited fold.
    fromSetting :: RejectionSetting -> ScanCase
    fromSetting setting =
        ScanCase
            (openingText setting)
            ( ScanDelimited
                (forbiddenCharacters setting)
                (closingText setting)
            )

-- | Smaller scan cases: the opening text shrunk, or a delimited fold's
-- forbidden characters or delimiter. A random machine or test is kept.
shrinkScanCase :: ScanCase -> [ScanCase]
shrinkScanCase scanCase =
    [ scanCase{scanOpening = opening}
    | opening <- shrink (scanOpening scanCase)
    ]
        <> [ scanCase{scanFold = foldShrunk}
           | foldShrunk <- shrinkFold (scanFold scanCase)
           ]
  where
    -- A smaller delimited fold.
    shrinkFold :: ScanFold -> [ScanFold]
    shrinkFold (ScanDelimited forbidden delimiterText) =
        ((`ScanDelimited` delimiterText) <$> shrinkForbidden forbidden)
            <> (ScanDelimited forbidden <$> shrink delimiterText)
    shrinkFold (ScanMachine _) = []
    shrinkFold (ScanPrefix _) = []

-- | The input past the opening text, of any length. For the delimited fold,
-- each character is drawn from the forbidden characters, the delimiter's,
-- or any character, and half the inputs hold the whole delimiter, so that
-- the fold ends; for a machine or a prefix fold, any characters.
genScanBody :: ScanCase -> Gen Text
genScanBody scanCase = case scanFold scanCase of
    ScanDelimited (ForbiddenCharacters forbiddenText) delimiterText -> do
        beforeDelimiter <- listOf (frequency (branchesFor forbiddenText))
        middle <- elements ["", delimiterText]
        afterDelimiter <- listOf (frequency (branchesFor forbiddenText))
        pure (DT.pack beforeDelimiter <> middle <> DT.pack afterDelimiter)
      where
        -- The weighted ways to draw a character.
        branchesFor :: Text -> [(Int, Gen Char)]
        branchesFor forbidden =
            (2, genTextCharacter)
                : [ (2, elements pool)
                  | pool <- map DT.unpack [forbidden, delimiterText]
                  , not (null pool)
                  ]
    ScanMachine _ -> genAnyText
    ScanPrefix _ -> genAnyText

-- | Where the hole's fold first rejects or ends.
data ScanStop
    = -- | The fold rejects, for this reason.
      StopRejected Text
    | -- | The fold ends, handing back this text.
      StopEnded Text
    deriving (Show)

-- | What a case's match gives on each prefix of its input, by length,
-- computed once and shared by every split: the match on the prefix in one
-- piece, and how the hole's fold has stopped having read the prefix past
-- the opening text. A prefix that ends inside the opening text gives the
-- fold nothing to read.
data ScanTables = ScanTables
    { joinedResults :: [IncResult Text Text]
    -- ^ The match on each prefix, from the empty one.
    , foldStops :: [Maybe ScanStop]
    -- ^ How the fold has stopped after each prefix, from the empty one.
    }

-- | The tables of a case's input. Each is lazy, so an entry is computed
-- once, when a split first needs it.
scanTablesOf :: ScanCase -> Text -> ScanTables
scanTablesOf scanCase inputText =
    ScanTables
        { joinedResults = map (joinedOn . prefixOf) prefixLengths
        , foldStops = map (stopOn . prefixOf) prefixLengths
        }
  where
    -- The length of every prefix, from the empty one to the whole input.
    prefixLengths :: [Int]
    prefixLengths = [0 .. DT.length inputText]

    -- The prefix of a length.
    prefixOf :: Int -> Text
    prefixOf prefixLength = DT.take prefixLength inputText

    -- The match on a prefix in one piece.
    joinedOn :: Text -> IncResult Text Text
    joinedOn prefix =
        matchIncrementalWith (scanSchema scanCase) (const holeFold) prefix

    -- How the fold has stopped, having read the prefix past the opening.
    stopOn :: Text -> Maybe ScanStop
    stopOn prefix
        | DT.length prefix < openingLength = Nothing
        | otherwise =
            case (fillingRejected foldNow, fillingEnded foldNow) of
                (Just reason, _) -> Just (StopRejected reason)
                (Nothing, Just (_, handedBack)) -> Just (StopEnded handedBack)
                (Nothing, Nothing) -> Nothing
      where
        -- The fold, having read the prefix past the opening.
        foldNow :: FillingFold Text
        foldNow = foldMore holeFold (DT.drop openingLength prefix)

    -- The length of the opening text.
    openingLength :: Int
    openingLength = DT.length (scanOpening scanCase)

    -- The case's fold.
    holeFold :: FillingFold Text
    holeFold = scanFoldOf (scanFold scanCase)

-- | The first piece after which the hole's fold, having read all the text
-- past the opening text, has rejected or ended, counted from 1, and how.
firstScanStop :: ScanTables -> [Text] -> Maybe (Int, ScanStop)
firstScanStop tables pieces =
    listToMaybe
        [ (count, scanStop)
        | (count, prefixLength) <-
            zip [1 ..] (drop 1 (scanl (+) 0 (map DT.length pieces)))
        , Just scanStop <- take 1 (drop prefixLength (foldStops tables))
        ]

-- | The results of a case's input read in the given pieces, after each
-- piece and at the end of input, against the results of the pieces up to
-- that point joined into one. They are alike, with the same failure
-- message, except past a rejection: the fold rejects after the piece where
-- it first rejects, so every later result is the one the pieces up to that
-- piece give, joined. That result fails naming the hole and the reason,
-- with all the text the fold read, from the end of the opening text, as
-- the text left unread.
scanSteps :: ScanCase -> ScanTables -> [Text] -> Property
scanSteps scanCase tables pieces =
    length actualResults === length expectedResults
        .&&. conjoin (zipWith sameResult actualResults expectedResults)
        .&&. rejectionNamed
  where
    -- Where the fold rejects, the result after that piece: its outcome
    -- and message are the hole's rejection of all the text read.
    rejectionNamed :: Property
    rejectionNamed = case firstScanStop tables pieces of
        Just (stopCount, StopRejected reason) ->
            map
                (\result -> (outcome result, failMsg result))
                (take 1 (drop (stopCount - 1) actualResults))
                === [
                        ( OFail (fillingRead stopCount)
                        , Just
                            ( "hole "
                                <> show scanHole
                                <> ": "
                                <> DT.unpack reason
                            )
                        )
                    ]
        _ -> property True

    -- The text the fold has read after the first pieces: all of it past
    -- the opening text.
    fillingRead :: Int -> Text
    fillingRead count =
        DT.drop
            (DT.length (scanOpening scanCase))
            (DT.concat (take count pieces))

    -- The match's results in pieces: after each piece, then at the end.
    actualResults :: [IncResult Text Text]
    actualResults =
        stepResults
            (const (scanFoldOf (scanFold scanCase)))
            (scanSchema scanCase)
            pieces

    -- What each result should be.
    expectedResults :: [IncResult Text Text]
    expectedResults
        | null pieces = [joinedAfter 0, finishIncremental (joinedAfter 0)]
        | otherwise =
            map (joinedAfter . upToRejection) [1 .. length pieces]
                <> [finishIncremental (joinedAfter lastCount)]

    -- The pieces up to a count, but no further than the first rejection.
    upToRejection :: Int -> Int
    upToRejection count = case firstScanStop tables pieces of
        Just (stopCount, StopRejected _) -> min count stopCount
        _ -> count

    -- The count of pieces whose joined text the end of input is like.
    lastCount :: Int
    lastCount = upToRejection (length pieces)

    -- The match on the first pieces joined into one, from the table; the
    -- match itself for a prefix past the table, which no split reaches.
    joinedAfter :: Int -> IncResult Text Text
    joinedAfter count = case drop prefixLength (joinedResults tables) of
        (joined : _) -> joined
        [] ->
            matchIncrementalWith
                (scanSchema scanCase)
                (const (scanFoldOf (scanFold scanCase)))
                (DT.concat (take count pieces))
      where
        -- The length of the first pieces.
        prefixLength :: Int
        prefixLength = sum (map DT.length (take count pieces))

    -- Alike, and with the same failure message.
    sameResult :: IncResult Text Text -> IncResult Text Text -> Property
    sameResult actual expected =
        alike actual expected .&&. failMsg actual === failMsg expected

-- | An empty hole read in pieces: over any split of its input, the match
-- gives the results the text read up to each piece gives in one piece,
-- until the hole's fold first rejects; from then on it has failed as the
-- pieces up to that rejection give, joined, naming the hole and all the
-- text the fold read. So a fold that ends hands the match after its
-- filling the same text, whatever the pieces, and a fold still reading at
-- the end of input ends its filling there. The folds are the delimited
-- fold, with any delimiter and forbidden characters; folds from random
-- machines, lawful if every fold of a machine is, as the metatheory
-- conjectures; and the tests' prefix fold with a random test, which can
-- end handing back nothing, lawful as the metatheory conjectures too. An
-- input of at most 14 characters is checked in every
-- split into non-empty pieces, a longer one in a random split.
prop_holeInPieces :: Property
prop_holeInPieces =
    forAllShrink genScanCase shrinkScanCase $ \scanCase ->
        forAllShrinkShow
            (genScanBody scanCase)
            shrink
            (showWithTables (scanTables scanCase))
            $ \body ->
                let inputText :: Text
                    inputText = scanOpening scanCase <> body
                 in checkSplits scanCase inputText
  where
    -- The splits checked of a case's input, each against the joined
    -- results, with the coverage of the cases they reach.
    checkSplits :: ScanCase -> Text -> Property
    checkSplits scanCase inputText =
        checkCoverage
            . cover 16 (isMachine (scanFold scanCase)) "a random machine"
            . cover
                4
                machineStateRecursInBody
                "a machine's state recurs before it stops"
            . cover 16 (isPrefixFold (scanFold scanCase)) "a prefix fold"
            . cover
                47
                (DT.any (not . isAscii) inputText)
                "a character outside ASCII"
            . cover
                25
                (DT.length inputText >= 50)
                "an input of 50+ characters"
            $ forSplitsToCheck
                fewerSplitsChecked
                inputText
                [ someSplitStops 24 "the fold ends" (const isEnded)
                , someSplitStops 17 "the fold rejects" (const isRejected)
                , someSplitStops
                    9
                    "the fold reads on to the end"
                    (const isNothing)
                , someSplitStops
                    14
                    "the fold hands back 2+ characters"
                    (const (handsBackAtLeast 2))
                , atLeast
                    20
                    "the scan starts on nothing"
                    (any (startsOnNothing openingLength))
                , someSplitStops
                    1.5
                    "hands back text from an earlier piece"
                    handsBackEarlierText
                , someSplitStops
                    6
                    "the fold rejects after a piece it read on"
                    (rejectsLater openingLength)
                , someSplitStops
                    5
                    "the fold hands back nothing"
                    (const handsBackNothing)
                , everySplitChecked 6
                ]
                (scanSteps scanCase tables)
      where
        -- What the input's prefixes give, shared by every split.
        tables :: ScanTables
        tables = scanTablesOf scanCase inputText

        -- A check that on some split checked, the fold stops as the test
        -- says, given the split and how the fold stops on it.
        someSplitStops
            :: Double
            -> String
            -> ([Text] -> Maybe (Int, ScanStop) -> Bool)
            -> Check [[Text]]
        someSplitStops minimumPercent label stopsAsTested =
            onSomeSplit
                minimumPercent
                label
                (\pieces -> stopsAsTested pieces (firstScanStop tables pieces))

        -- The length of the opening text.
        openingLength :: Int
        openingLength = DT.length (scanOpening scanCase)

        -- Whether the fold is a random machine's that, reading the input
        -- past the opening text, meets one state twice before it stops.
        machineStateRecursInBody :: Bool
        machineStateRecursInBody = case scanFold scanCase of
            ScanMachine machine ->
                machineStateRecurs machine (DT.drop openingLength inputText)
            ScanDelimited{} -> False
            ScanPrefix{} -> False

    -- Whether the fold ends.
    isEnded :: Maybe (Int, ScanStop) -> Bool
    isEnded (Just (_, StopEnded _)) = True
    isEnded _ = False

    -- Whether the fold rejects.
    isRejected :: Maybe (Int, ScanStop) -> Bool
    isRejected (Just (_, StopRejected _)) = True
    isRejected _ = False

    -- Whether the fold ends handing back at least so many characters.
    handsBackAtLeast :: Int -> Maybe (Int, ScanStop) -> Bool
    handsBackAtLeast count (Just (_, StopEnded handedBack)) =
        DT.length handedBack >= count
    handsBackAtLeast _ _ = False

    -- Whether a piece ends where the opening text, of the given non-zero
    -- length, does, so that the scan starts on nothing.
    startsOnNothing :: Int -> [Text] -> Bool
    startsOnNothing openingLength pieces =
        openingLength > 0
            && openingLength `elem` scanl1 (+) (map DT.length pieces)

    -- Whether the fold ends handing back more than the last piece it read.
    handsBackEarlierText :: [Text] -> Maybe (Int, ScanStop) -> Bool
    handsBackEarlierText pieces (Just (stopCount, StopEnded handedBack)) =
        DT.length handedBack
            > DT.length (DT.concat (take 1 (drop (stopCount - 1) pieces)))
    handsBackEarlierText _ _ = False

    -- Whether the fold rejects after a later piece than the one that ends
    -- the opening text, of the given length, so after reading on.
    rejectsLater :: Int -> [Text] -> Maybe (Int, ScanStop) -> Bool
    rejectsLater openingLength pieces (Just (stopCount, StopRejected _)) =
        stopCount >= 2
            && DT.length (DT.concat (take (stopCount - 1) pieces))
                >= openingLength
    rejectsLater _ _ _ = False

    -- Whether the fold is a random machine's.
    isMachine :: ScanFold -> Bool
    isMachine ScanMachine{} = True
    isMachine ScanDelimited{} = False
    isMachine ScanPrefix{} = False

    -- Whether the fold is a prefix fold.
    isPrefixFold :: ScanFold -> Bool
    isPrefixFold ScanPrefix{} = True
    isPrefixFold ScanDelimited{} = False
    isPrefixFold ScanMachine{} = False

    -- Whether the fold ends handing back nothing: it ends at a piece's end.
    handsBackNothing :: Maybe (Int, ScanStop) -> Bool
    handsBackNothing (Just (_, StopEnded handedBack)) = DT.null handedBack
    handsBackNothing _ = False

-- | A literal read in pieces. Where the input starts with the literal, or
-- stops inside it, the result is the one the whole input gives. Where the
-- input breaks the literal, the match fails at the first piece that breaks
-- it, with that piece unread, the prefix view of the text read before it,
-- and the part of the literal still wanted then. An input of at most
-- 18 characters is checked in every split into non-empty
-- pieces, a longer one in a random split.
prop_literalInPieces :: Property
prop_literalInPieces = forAll genLiteralInput $ \(literal, inputText) ->
    let
        -- The schema: the literal alone.
        schema :: HExp Text Text
        schema = chunk literal

        -- The text read before the first piece that breaks the literal,
        -- and that piece: the text read up to its end neither starts the
        -- literal nor starts with it.
        breakingOn :: [Text] -> Maybe (Text, Text)
        breakingOn pieces =
            find (breaksLiteral . uncurry (<>)) $
                zip (scanl (<>) "" pieces) pieces

        -- Whether the text read neither starts the literal nor starts with
        -- it.
        breaksLiteral :: Text -> Bool
        breaksLiteral readText =
            not
                ( readText `DT.isPrefixOf` literal
                    || literal `DT.isPrefixOf` readText
                )

        -- Whether the input starts with the literal.
        literalRead :: Bool
        literalRead = literal `DT.isPrefixOf` inputText

        -- Whether the input breaks the literal. A text read that breaks it
        -- still breaks it once longer, so then some piece breaks it,
        -- however the input is split.
        inputBreaks :: Bool
        inputBreaks = breaksLiteral inputText

        -- The part of the literal still wanted after the text read.
        wantedAfter :: Text -> Text
        wantedAfter readText = DT.drop (DT.length readText) literal

        -- The result each case calls for on the pieces: the literal read,
        -- a piece that breaks it, or the input stopping inside it.
        expectedOn :: [Text] -> Property
        expectedOn pieces
            | literalRead =
                outcome matchResult
                    === ODone (DT.drop (DT.length literal) inputText)
                    .&&. incSchema matchResult === schema
            | Just (readBefore, breakingPiece) <- breakingOn pieces =
                outcome matchResult === OFail breakingPiece
                    .&&. incPrefix matchResult === chunk readBefore
                    .&&. failMsg matchResult
                        === Just ("expected " <> show (wantedAfter readBefore))
            | otherwise =
                outcome matchResult === OPartial
                    .&&. incPrefix matchResult === chunk inputText
                    .&&. outcome finished === OFail ""
                    .&&. failMsg finished
                        === Just
                            ( "unexpected end of input, expecting "
                                <> show (wantedAfter inputText)
                            )
          where
            -- No hole: the fold is never asked for.
            matchResult :: IncResult Text Text
            matchResult = feedPieces (const textFold) schema pieces

            -- The result once the input ends.
            finished :: IncResult Text Text
            finished = finishIncremental matchResult

        -- Whether the input first differs from the literal at the literal's
        -- own character in another case.
        breaksByCase :: Bool
        breaksByCase =
            case find (uncurry (/=)) (DT.zip literal inputText) of
                Just (literalCharacter, inputCharacter) ->
                    toLower literalCharacter == toLower inputCharacter
                Nothing -> False

        -- Whether the first piece that breaks the literal is the given
        -- one, the first or a later one, on some split checked.
        failsAtPiece :: (Text -> Bool) -> [[Text]] -> Bool
        failsAtPiece readBeforeIs =
            any (maybe False (readBeforeIs . fst) . breakingOn)
     in
        covering
            [ atLeast 38 "a literal longer than 6 characters" $
                \(literalText, _, _, _) -> DT.length literalText > 6
            , atLeast 24 "a literal character other than a and b" $
                \(literalText, _, _, _) ->
                    DT.any (`notElem` ['a', 'b']) literalText
            , atLeast 5.5 "broken by a character in another case" $
                \(_, _, _, isByCase) -> isByCase
            , atLeast 20 "the literal is read" $ \(_, isRead, _, _) -> isRead
            , atLeast 8 "partial" $ \(_, isRead, breaks, _) ->
                not isRead && not breaks
            ]
            (literal, literalRead, inputBreaks, breaksByCase)
            $ forSplitsToCheck
                mostSplitsChecked
                inputText
                [ atLeast 9 "failed at the first piece" $
                    failsAtPiece DT.null
                , atLeast 18 "failed at a later piece" $
                    failsAtPiece (not . DT.null)
                , everySplitChecked 15
                ]
                expectedOn
  where
    -- A literal of any characters, over @ab@ half the time so that its
    -- characters repeat, and input that reads all of it with more text
    -- after, stops inside it, or breaks it with a wrong character, now and
    -- then the literal's own in another case, followed by more text.
    -- Every length grows with the size.
    genLiteralInput :: Gen (Text, Text)
    genLiteralInput = do
        literal <- genAlphabetOrAnyText "ab"
        cutAt <- choose (0, DT.length literal)
        moreText <- genAlphabetOrAnyText "ab"
        -- Not the literal's character at the cut, so that a cut inside the
        -- literal breaks it there.
        wrongCharacter <- case DT.uncons (DT.drop cutAt literal) of
            Just (atCut, _) ->
                let
                    -- The character at the cut in another case, when it
                    -- has one: a matcher that ignored case would read it,
                    -- and a random character is one only by rare chance.
                    otherCases :: String
                    otherCases =
                        filter (/= atCut) [toUpper atCut, toLower atCut]
                 in
                    oneof $
                        [ elements (filter (/= atCut) "abx")
                        , genTextCharacter `suchThat` (/= atCut)
                        ]
                            <> [elements otherCases | not (null otherCases)]
            Nothing -> oneof [elements "abx", genTextCharacter]
        let
            -- The literal up to the cut.
            beforeCut :: Text
            beforeCut = DT.take cutAt literal
        inputText <-
            frequency
                [ (1, pure (literal <> moreText))
                , (1, pure beforeCut)
                , (2, pure (beforeCut <> DT.cons wrongCharacter moreText))
                ]
        pure (literal, inputText)

-- | A number hole stops on the step that reads a character no number has:
-- after a digit it ends there, and the literal after it fails; with no
-- digit, it rejects.
test_matchRejectsAtOnce :: UnitTest (Bool, Maybe String, Maybe String)
test_matchRejectsAtOnce =
    UnitTest
        { test_output =
            ( outcome afterDigit == OPartial
            , failMsg afterLetter
            , failMsg (matchIncremental numberSchema "n=x")
            )
        , test_result =
            ( True
            , Just "expected \";\""
            , Just "hole 1: unexpected 'x', expecting '-' or a digit"
            )
        }
  where
    -- A schema with one number hole between two literals.
    numberSchema :: HExp Text Int
    numberSchema = "n=" +> empty 1 +> ";"

    -- The match after a digit of the number, and after a letter then.
    afterDigit, afterLetter :: IncResult Text Int
    afterDigit = matchIncremental numberSchema "n=1"
    afterLetter = feedIncremental afterDigit "x"

-- | 'repeatedHoles' is every index that occurs more than once, in
-- ascending order.
prop_repeatedOracle :: HExp Text Text -> Property
prop_repeatedOracle expression =
    checkCoverage
        . cover 10 (not (null repeatedIndices)) "has a repeat"
        . cover 6 repeatedPlugged "a plugged index repeats"
        $ repeatedIndices
            === [ holeIndex
                | (holeIndex : _ : _) <- group (sort (occurrences expression))
                ]
  where
    -- The repeated indices, as 'repeatedHoles' gives them.
    repeatedIndices :: [HoleIndex]
    repeatedIndices = repeatedHoles expression

    -- Whether a plugged index occurs more than once.
    repeatedPlugged :: Bool
    repeatedPlugged = any (`elem` repeatedIndices) (pluggedHoles expression)

prop_genLinear :: HExp Text Text -> Property
prop_genLinear e = nub holesInOrder === holesInOrder .&&. repeatedHoles e === []
  where
    holesInOrder :: [HoleIndex]
    holesInOrder = occurrences e

-- | A case of 'prop_ambiguousMatcher': a schema, its first ambiguous
-- hole, the fillings of the empty holes before it, the text after what
-- the schema renders there, the characters the delimited folds forbid,
-- the fold of every other hole: the delimited one ('Nothing'), or a
-- random fold, and for each empty hole before the ambiguous one, the
-- random fold its fold shows where it may differ from the delimited one.
type AmbiguousCase =
    ( HExp Text Text
    , HoleIndex
    , [(HoleIndex, Text)]
    , Text
    , ForbiddenCharacters
    , RandomFunction HoleIndex (Maybe RandomChunksFold)
    , RandomFunction HoleIndex RandomChunksFold
    )

-- | The table of an ambiguous case's choice of fold for each hole.
ambiguousCaseTables :: AmbiguousCase -> [String]
ambiguousCaseTables (expSchema, _, _, _, _, laterFolds, _) =
    holeChoiceTables (describeRandomFold <$> laterFolds) expSchema

-- | A schema, its first ambiguous hole, the fillings before it, any
-- text after what it renders there, the characters the delimited folds
-- forbid, the other holes' folds, and the random folds the agreeing
-- folds show where they may differ.
genAmbiguousCase :: Gen AmbiguousCase
genAmbiguousCase = do
    (expSchema, ambiguousHole, fillings, _) <- genAmbiguousInput
    textAfter <- arbitrary
    forbidden <- genForbiddenOutside expSchema (map snd fillings)
    laterFolds <- arbitrary
    afterEnd <- arbitrary
    pure
        ( expSchema
        , ambiguousHole
        , fillings
        , textAfter
        , forbidden
        , laterFolds
        , afterEnd
        )

-- | Smaller ambiguous cases: the schema and its fillings shrunk
-- ('shrinkUpToHole') while the same hole stays the first ambiguous one, or
-- the text after or the forbidden characters shrunk. The delimited folds
-- still forbid no character that a filling holds.
shrinkAmbiguousCase :: AmbiguousCase -> [AmbiguousCase]
shrinkAmbiguousCase
    ( expSchema
        , ambiguousHole
        , fillings
        , textAfter
        , forbidden
        , laterFolds
        , afterEnd
        ) =
        [ ( expShrunk
          , ambiguousHole
          , fillingsShrunk
          , textAfter
          , forbiddenOutside (map snd fillingsShrunk) forbidden
          , laterFolds
          , afterEnd
          )
        | (expShrunk, fillingsShrunk) <-
            shrinkUpToHole ambiguousHole (expSchema, fillings)
        , ambiguousHole `elem` undelimitedHoles expShrunk
        ]
            <> [ ( expSchema
                 , ambiguousHole
                 , fillings
                 , textShrunk
                 , forbidden
                 , laterFolds
                 , afterEnd
                 )
               | textShrunk <- shrink textAfter
               ]
            <> [ ( expSchema
                 , ambiguousHole
                 , fillings
                 , textAfter
                 , forbiddenOutside (map snd fillings) forbiddenShrunk
                 , laterFolds
                 , afterEnd
                 )
               | forbiddenShrunk <- shrinkForbidden forbidden
               ]

-- | An ambiguous case's input: what the schema renders before the ambiguous
-- hole, then the text after.
ambiguousInput :: AmbiguousCase -> Text
ambiguousInput (expSchema, ambiguousHole, fillings, textAfter, _, _, _) =
    renderedBefore expSchema fillings ambiguousHole <> textAfter

-- | An ambiguous case's folds: each empty hole before the ambiguous one read
-- by a fold that agrees with its delimited fold until they end, and every
-- other hole by its delimited or its random fold.
ambiguousCaseFolds :: AmbiguousCase -> HoleIndex -> FillingFold Text
ambiguousCaseFolds
    (expSchema, _, fillings, _, forbidden, laterFolds, afterEnd) =
        agreeingAt
            (map fst fillings)
            afterEnd
            laterFolds
            (delimitedFolds forbidden expSchema)

-- | 'shrinkAmbiguousCase' stays inside its property's domain: a case reached
-- by shrinking still fails at its ambiguous hole.
prop_shrunkAmbiguousCase :: Property
prop_shrunkAmbiguousCase =
    shrinkingStaysInside
        (oneof [genAmbiguousCase, forbidsShrunk <$> genAmbiguousCase])
        shrinkAmbiguousCase
        (showWithTables ambiguousCaseTables)
        [ atLeast 35 "a filling before the hole" $
            \(_, _, fillings, _, _, _, _) ->
                any (not . DT.null . snd) fillings
        , atLeast 45 "a forbidden character" $
            \(_, _, _, _, forbidden, _, _) -> not (forbidsNothing forbidden)
        ]
        ( \ambiguousCase@(expSchema, ambiguousHole, _, _, _, _, _) ->
            failMsg
                ( feedPieces
                    (ambiguousCaseFolds ambiguousCase)
                    expSchema
                    [ambiguousInput ambiguousCase]
                )
                === Just (ambiguousMsg ambiguousHole)
        )
  where
    -- The case, also forbidding the characters fillings shrink to.
    forbidsShrunk :: AmbiguousCase -> AmbiguousCase
    forbidsShrunk
        ( expSchema
            , hole
            , fillings
            , textAfter
            , forbidden
            , laterFolds
            , afterEnd
            ) =
            ( expSchema
            , hole
            , fillings
            , textAfter
            , alsoForbidShrunk fillings forbidden
            , laterFolds
            , afterEnd
            )

-- | ambiguousHoles agrees with the matcher: on a schema in which no empty
-- index repeats, whose first ambiguous hole is @i@, a match of what the
-- schema renders before @i@, each empty hole there with a filling that
-- ends where its delimiter starts, followed by any text and cut into
-- non-empty pieces, fails with @i@'s message before any finish, and so
-- does its finish. Each empty hole before @i@ is read by a fold that
-- agrees, until they end, with the delimited fold of its delimiter, and is
-- random wherever else the two may differ ('agreeingAt'). The delimited
-- folds forbid random characters that no filling holds: they stand for
-- every rejection that accepts each filling's prefixes, since the fold
-- hands its rejection only text known to be filling, which here is a
-- prefix of the filling. Every other hole,
-- @i@ included, is read by the delimited fold or by a random fold, lawful
-- or not: the match never calls its fold. A schema with no ambiguous hole
-- matches ('prop_delimitedMatches'). An input of at most 18
-- characters is checked in every split into non-empty pieces, a longer one
-- in a random split.
prop_ambiguousMatcher :: Property
prop_ambiguousMatcher =
    checkCoverage
        ( forAllShrinkShow
            genAmbiguousCase
            shrinkAmbiguousCase
            (showWithTables ambiguousCaseTables)
            failsAmbiguous
        )
  where
    -- The match of the input, with the delimited folds forbidding the
    -- characters given, fails with the ambiguous hole's message, before
    -- the finish and after it, on every split checked.
    failsAmbiguous
        :: AmbiguousCase -> Property
    failsAmbiguous
        ambiguousCase@( expSchema
                        , ambiguousHole
                        , fillings
                        , textAfter
                        , forbidden
                        , laterFolds
                        , _
                        ) =
            cover 20 (not (null (repeatedHoles expSchema))) "a repeat"
                . cover 35 (any (not . DT.null . snd) fillings) "a filling"
                . cover 45 (not (DT.null textAfter)) "text after the hole"
                . cover 35 (not (null fillings)) "an empty hole before it"
                . cover
                    35
                    (forbidsDelimiter expSchema forbidden)
                    "forbids a delimiter"
                . cover
                    35
                    ambiguousRandom
                    "the ambiguous hole's fold isn't delimited"
                . cover
                    28
                    endedBeforeReading
                    "the ambiguous hole's fold ended before reading"
                $ forSplitsToCheck
                    mostSplitsChecked
                    inputText
                    [ inThreeOrMorePieces 40
                    , inUnequalPieces 40
                    , atLeast
                        34
                        "the ambiguous hole's fold isn't delimited, 2+ pieces"
                        ( \splitsToCheck ->
                            ambiguousRandom
                                && any ((>= 2) . length) splitsToCheck
                        )
                    , onSomeSplit
                        40
                        "a fold ends before the finish"
                        (foldEndsBeforeFinish caseFolds expSchema)
                    , everySplitChecked 4
                    ]
                    failsOnPieces
          where
            -- The case's input.
            inputText :: Text
            inputText = ambiguousInput ambiguousCase

            -- The match of the pieces fails with the ambiguous hole's
            -- message, before the finish and after it.
            failsOnPieces :: [Text] -> Property
            failsOnPieces pieces =
                failMsg matchResult === Just expectedMessage
                    .&&. failMsg (finishIncremental matchResult)
                        === Just expectedMessage
              where
                -- The match of the pieces, not finished.
                matchResult :: IncResult Text Text
                matchResult = feedPieces caseFolds expSchema pieces

            -- The case's folds.
            caseFolds :: HoleIndex -> FillingFold Text
            caseFolds = ambiguousCaseFolds ambiguousCase

            -- Whether the ambiguous hole's fold is a random one.
            ambiguousRandom :: Bool
            ambiguousRandom = isJust (applyRandom laterFolds ambiguousHole)

            -- Whether the ambiguous hole's fold is a random one that has
            -- ended before reading anything.
            endedBeforeReading :: Bool
            endedBeforeReading =
                maybe
                    False
                    (isJust . fillingEnded . randomChunksFoldOf)
                    (applyRandom laterFolds ambiguousHole)

            -- The matcher's message for the first ambiguous hole.
            expectedMessage :: String
            expectedMessage = ambiguousMsg ambiguousHole

-- | A delimited schema, its holes repeated or not, matches the text it
-- renders to with every empty hole given the empty filling, cut into
-- non-empty pieces. Each empty hole is read by a fold that agrees, until
-- they end, with the delimited fold with any forbidden characters, and is
-- random wherever else the two may differ ('agreeingAt'): the fillings
-- are empty, and the fold accepts the empty filling whatever it forbids.
-- Each filled or plugged hole is read by the delimited fold or by a random
-- fold, which the match never calls.
-- The linear schemas are linear and delimited ('isLinearDelimited'), and
-- the repeated ones have no ambiguous hole. A text of at most
-- 18 characters is checked in every split into non-empty
-- pieces, a longer one in a random split.
prop_delimitedMatches :: Property
prop_delimitedMatches =
    forAllShrink
        genDelimitedSchema
        (filter (null . undelimitedHoles) . shrinkSchema)
        matchesEmptyFilled

-- | The claim of 'prop_delimitedMatches' on one schema: with random
-- forbidden characters and folds, it matches its text with empty fillings.
matchesEmptyFilled :: HExp Text Text -> Property
matchesEmptyFilled schema =
    forAll (genForbiddenOutside schema []) $ \forbidden ->
        forAll arbitrary $ \(afterEnd, otherFolds) ->
            let
                -- Whether some index occurs more than once.
                holeRepeated :: Bool
                holeRepeated = not (null (repeatedHoles schema))

                -- Each empty hole read by a fold that agrees with its
                -- delimited fold until they end, and every other hole by
                -- its delimited or its random fold.
                holeFolds :: HoleIndex -> FillingFold Text
                holeFolds =
                    agreeingAt
                        (emptyHoles schema)
                        afterEnd
                        otherFolds
                        (delimitedFolds forbidden schema)

                -- The match of the pieces, finished: done.
                matchesOn :: [Text] -> Property
                matchesOn pieces = done (feedAll holeFolds schema pieces)
             in
                checkCoverage
                    . cover
                        40
                        (length (emptyHoles schema) >= 2)
                        "2+ empty holes"
                    . cover 40 (not (null (filledHoles schema))) "a filled hole"
                    . cover 40 (hasPluggedHole schema) "a plugged hole"
                    . cover 15 holeRepeated "a repeated empty hole"
                    . cover
                        45
                        (forbidsLiteral forbidden)
                        "forbids a literal"
                    . cover
                        44
                        (randomAtLiteralHole otherFolds schema)
                        "a filled or plugged hole read by a random fold"
                    $ ambiguousHoles schema
                        === []
                        .&&. (holeRepeated || isLinearDelimited schema)
                        .&&. forSplitsToCheck
                            mostSplitsChecked
                            (emptyFilled schema)
                            [ onSomeSplit
                                44
                                "a fold ends before the finish"
                                (foldEndsBeforeFinish holeFolds schema)
                            , everySplitChecked 3
                            ]
                            matchesOn
  where
    -- A done result with nothing left over.
    done :: IncResult Text Text -> Property
    done (IncDone _ "") = property True
    done otherResult = counterexample (show otherResult) False

    -- Whether a character of the schema's literals is forbidden.
    forbidsLiteral :: ForbiddenCharacters -> Bool
    forbidsLiteral (ForbiddenCharacters forbiddenText) =
        DT.any (`DT.elem` forbiddenText) (emptyFilled schema)

-- | The matcher recovers the fillings: a delimited schema, its holes
-- repeated or not, matched against its text with the fillings, cut into
-- non-empty pieces, gives a done result with nothing left over, whose
-- expression is the schema with each empty hole filled. Each empty hole is
-- read by a fold that agrees, until they end, with the delimited fold up
-- to the delimiter of its index's first occurrence, forbidding characters
-- that no filling holds, and is random wherever else the two may differ
-- ('agreeingAt'). Each filled or plugged hole is read by the delimited
-- fold or by a random fold, which the match never calls. An input of at
-- most 18 characters is checked in every split into
-- non-empty pieces, a longer one in a random split.
prop_roundTrip :: Property
prop_roundTrip =
    forAllShrink genDelimitedInput shrinkDelimitedInput recoversFillings

-- | The claim of 'prop_roundTrip' on one schema, its fillings and its text
-- with them: with random forbidden characters and folds, the match gives
-- the fillings back.
recoversFillings :: (HExp Text Text, [(HoleIndex, Text)], Text) -> Property
recoversFillings (schema, fillings, inputText) =
    forAll (genForbiddenOutside schema (map snd fillings)) $ \forbidden ->
        forAll arbitrary $ \(afterEnd, otherFolds) ->
            let
                -- Whether some filling is not empty.
                nonEmpty :: Bool
                nonEmpty = any (not . DT.null . snd) fillings

                -- The schema with each empty hole filled, as expected.
                expFilled :: Maybe (HExp Text Text)
                expFilled = foldM placeFilling schema fillings

                -- Each empty hole read by a fold that agrees with its
                -- delimited fold until they end, and every other hole by
                -- its delimited or its random fold.
                holeFolds :: HoleIndex -> FillingFold Text
                holeFolds =
                    agreeingAt
                        (emptyHoles schema)
                        afterEnd
                        otherFolds
                        (delimitedFolds forbidden schema)

                -- The match of the pieces, finished, gives the schema
                -- filled.
                recoversOn :: [Text] -> Property
                recoversOn pieces =
                    counterexample (show (matchResult, expFilled)) $
                        filledAs matchResult expFilled
                  where
                    -- The match of the pieces, finished.
                    matchResult :: IncResult Text Text
                    matchResult = feedAll holeFolds schema pieces
             in
                checkCoverage
                    . cover 40 (length fillings >= 2) "2+ empty holes"
                    . cover 45 nonEmpty "a non-empty filling"
                    . cover 15 (not (null (repeatedHoles schema))) "repeated"
                    . cover
                        25
                        (forbidsDelimiter schema forbidden)
                        "a delimiter character forbidden"
                    . cover
                        45
                        (randomAtLiteralHole otherFolds schema)
                        "a filled or plugged hole read by a random fold"
                    $ forSplitsToCheck
                        mostSplitsChecked
                        inputText
                        [ inThreeOrMorePieces 40
                        , inUnequalPieces 40
                        , onSomeSplit
                            45
                            "a fold ends before the finish"
                            (foldEndsBeforeFinish holeFolds schema)
                        , everySplitChecked 3
                        ]
                        recoversOn
  where
    -- A done result with nothing left over, whose expression is the
    -- expected one, with every hole of the schema of the same kind.
    filledAs :: IncResult Text Text -> Maybe (HExp Text Text) -> Bool
    filledAs (IncDone expMatched "") (Just expExpected) =
        expMatched == expExpected
            && map (kindOf expMatched) (allHoles schema)
                == map (kindOf expExpected) (allHoles schema)
    filledAs _ _ = False

    -- The expression with one more hole filled, by the public 'place'.
    placeFilling
        :: HExp Text Text -> (HoleIndex, Text) -> Maybe (HExp Text Text)
    placeFilling expSoFar (hole, filling) = place expSoFar hole filling

-- | Whether a character of one of the schema's delimiters is forbidden.
forbidsDelimiter :: HExp Text Text -> ForbiddenCharacters -> Bool
forbidsDelimiter expSchema (ForbiddenCharacters forbiddenText) =
    any (DT.any (`DT.elem` forbiddenText) . snd) (delimiters expSchema)

-- | Every proper prefix is partial: a delimited schema, its holes repeated
-- or not, matched against a proper prefix of its text with the fillings,
-- cut into non-empty pieces, gives a partial result. A prefix of at most
-- 18 characters is checked in every split into non-empty
-- pieces, a longer one in a random split.
-- Each empty hole is read by a fold that agrees, until they end, with the
-- delimited fold up to the delimiter of its index's first occurrence,
-- forbidding random characters that no filling holds, and is random
-- wherever else the two may differ ('agreeingAt'). Each filled or plugged
-- hole is read by the delimited fold or by a random fold, which the match
-- never calls. Forbidden sets stand for every rejection that accepts each
-- filling's prefixes: the fold hands its rejection only text known to be
-- filling, which on this domain is a prefix of the filling. A schema
-- whose text is empty has no proper prefix, and passes.
prop_prefixPartial :: Property
prop_prefixPartial =
    checkCoverage $
        forAllShrink genDelimitedInput shrinkDelimitedInput prefixesPartial
  where
    -- Every proper prefix of the schema's text with the fillings, in the
    -- splits checked, with random forbidden characters and random folds
    -- where the folds may differ: partial.
    prefixesPartial :: (HExp Text Text, [(HoleIndex, Text)], Text) -> Property
    prefixesPartial (expSchema, fillings, inputText) =
        classify (DT.null inputText) "empty rendering" $
            if DT.null inputText
                then property True
                else forAll (genProperPrefix inputText) $ \prefixText ->
                    forAll (genForbiddenOutside expSchema fillingTexts) $
                        \forbidden ->
                            forAll arbitrary $
                                prefixIsPartial expSchema prefixText forbidden
      where
        -- The fillings' texts, which no forbidden character occurs in.
        fillingTexts :: [Text]
        fillingTexts = map snd fillings

    -- The schema matched against the prefix, on every split checked,
    -- with the delimited folds forbidding the characters given, the
    -- random folds the agreeing folds show where they may differ, and the
    -- other holes' folds: partial.
    prefixIsPartial
        :: HExp Text Text
        -> Text
        -> ForbiddenCharacters
        -> ( RandomFunction HoleIndex RandomChunksFold
           , RandomFunction HoleIndex (Maybe RandomChunksFold)
           )
        -> Property
    prefixIsPartial expSchema prefixText forbidden (afterEnd, otherFolds) =
        cover 20 (not (null (repeatedHoles expSchema))) "repeated"
            . cover
                25
                (forbidsDelimiter expSchema forbidden)
                "a delimiter character forbidden"
            . cover
                12
                (endsInDelimiterPart expSchema prefixText)
                "ends in part of a delimiter"
            . cover
                44
                (randomAtLiteralHole otherFolds expSchema)
                "a filled or plugged hole read by a random fold"
            $ forSplitsToCheck
                mostSplitsChecked
                prefixText
                [ inThreeOrMorePieces 40
                , inUnequalPieces 40
                , onSomeSplit
                    35
                    "a fold ends before the finish"
                    (foldEndsBeforeFinish holeFolds expSchema)
                , everySplitChecked 4
                ]
                partialOn
      where
        -- Each empty hole read by a fold that agrees with its delimited
        -- fold until they end, and every other hole by its delimited or
        -- its random fold.
        holeFolds :: HoleIndex -> FillingFold Text
        holeFolds =
            agreeingAt
                (emptyHoles expSchema)
                afterEnd
                otherFolds
                (delimitedFolds forbidden expSchema)

        -- The match of the prefix's pieces is partial.
        partialOn :: [Text] -> Property
        partialOn prefixPieces =
            outcome (feedPieces holeFolds expSchema prefixPieces) === OPartial

    -- A prefix of the non-empty text shorter than it, of any length.
    genProperPrefix :: Text -> Gen Text
    genProperPrefix inputText =
        (`DT.take` inputText) <$> choose (0, DT.length inputText - 1)

    -- Whether the prefix ends in a non-empty proper prefix of some empty
    -- hole's delimiter: where the fold must hold text back.
    endsInDelimiterPart :: HExp Text Text -> Text -> Bool
    endsInDelimiterPart expSchema prefixText =
        any (endsInPart . snd) (delimiters expSchema)
      where
        -- Whether the prefix ends in a non-empty proper prefix of the
        -- delimiter.
        endsInPart :: Text -> Bool
        endsInPart delimiterText =
            any
                ( \partLength ->
                    DT.take partLength delimiterText `DT.isSuffixOf` prefixText
                )
                [1 .. DT.length delimiterText - 1]

prop_repeatedCompose :: HExp Text Text -> HExp Text Text -> Property
prop_repeatedCompose e1 e2 =
    repeatedHoles (e1 +> e2)
        === sort (nub (repeatedHoles e1 <> repeatedHoles e2 <> shared))
  where
    shared :: [HoleIndex]
    shared = filter (`elem` allHoles e2) (allHoles e1)

test_schemaPlugged :: UnitTest ([HoleIndex], Maybe [Text])
test_schemaPlugged =
    UnitTest
        { test_output =
            ( ambiguousHoles schema
            , fillingsOf [1, 3] . finishIncremental $
                matchDelimited schema "set reps to 5"
            )
        , test_result = ([], Just ["reps", "5"])
        }
  where
    schema :: HExp Text Text
    schema = "set " +> empty 1 +> plugged 2 " to " +> empty 3

test_schemaSkip :: UnitTest ([HoleIndex], Maybe [Text])
test_schemaSkip =
    UnitTest
        { test_output =
            ( ambiguousHoles schema
            , fillingsOf [1, 4] . finishIncremental $
                matchDelimited schema "a-b"
            )
        , test_result = ([], Just ["a", "b"])
        }
  where
    schema :: HExp Text Text
    schema = empty 1 +> filled 2 "" +> plugged 3 "-" +> empty 4

test_schemaMiddle :: UnitTest ([HoleIndex], Bool, Text, Maybe String)
test_schemaMiddle =
    UnitTest
        { test_output =
            ( ambiguousHoles schema
            , isLinearDelimited schema
            , emptyFilled schema
            , failMsg . finishIncremental $
                matchDelimited schema (emptyFilled schema)
            )
        , test_result = ([3], False, "x:y", Just (ambiguousMsg 3))
        }
  where
    schema :: HExp Text Text
    schema =
        "x"
            +> empty 1
            +> filled 2 ":"
            +> empty 3
            +> filled 4 ""
            +> empty 5
            +> "y"

test_schemaTwo :: UnitTest [HoleIndex]
test_schemaTwo =
    UnitTest
        { test_output = ambiguousHoles s
        , test_result = [1, 3]
        }
  where
    s :: HExp Text Text
    s = empty 1 +> plugged 2 "" +> empty 3 +> empty 4 +> "z"

test_schemaRepeats :: UnitTest ([HoleIndex], Bool)
test_schemaRepeats =
    UnitTest
        { test_output = (repeatedHoles s, isLinearDelimited s)
        , test_result = ([1, 2], False)
        }
  where
    s :: HExp Text Text
    s =
        empty 1
            +> ","
            +> plugged 2 "p"
            +> ","
            +> filled 1 "f"
            +> ","
            +> plugged 2 "p"

-- | Rebuild an expression from its parts ('expParts') with its hole indices
-- renamed by a map, which may send two indices to one: '+>' then merges
-- them.
rename :: (HoleIndex -> HoleIndex) -> HExp Text Text -> HExp Text Text
rename renameIndex = foldMap (renameIndices renameIndex) . expParts

-- | The outcome of a match, without the prefix or the message.
data Outcome = OPartial | ODone Text | OFail Text
    deriving (Eq, Show)

-- | The outcome of a result: partial, or done or failed with the input
-- left over, which is 'Text' whatever the schema's text and fillings.
outcome :: IncResult text filling -> Outcome
outcome IncPartial{} = OPartial
outcome (IncDone _ rest) = ODone rest
outcome (IncFail _ _ rest _) = OFail rest

-- | The same outcome, and views equal under '=='.
alike :: IncResult Text Text -> IncResult Text Text -> Property
alike leftResult rightResult =
    counterexample (show (leftResult, rightResult)) $
        outcome leftResult == outcome rightResult
            && incSchema leftResult == incSchema rightResult
            && incPrefix leftResult == incPrefix rightResult

-- | The index the renaming gives, or the index itself if it gives none.
renamedBy :: [(HoleIndex, HoleIndex)] -> HoleIndex -> HoleIndex
renamedBy renaming index = fromMaybe index (lookup index renaming)

-- | The matcher's message with the hole it names renamed: an undefined
-- hole, an ambiguous hole, or a hole whose fold rejected. Any other
-- message is left as it is.
renameMessage :: [(HoleIndex, HoleIndex)] -> String -> String
renameMessage renaming message =
    fromMaybe message (listToMaybe (mapMaybe renamedFor renaming))
  where
    -- The message renamed, if it names the first index of the pair.
    renamedFor :: (HoleIndex, HoleIndex) -> Maybe String
    renamedFor (index, renamedIndex)
        | message == undefinedMsg index = Just (undefinedMsg renamedIndex)
        | message == ambiguousMsg index = Just (ambiguousMsg renamedIndex)
        | otherwise =
            rejectedMsg renamedIndex . DT.pack
                <$> stripPrefix ("hole " <> show index <> ": ") message

-- | The renaming that pairs the hole occurrences of two expressions in
-- reading order, if it is one-to-one and renames the first expression
-- into the second, runs, chunks, kinds and fillings alike (compared by
-- 'showAST'). 'Nothing' otherwise.
renamingBetween
    :: HExp Text Text -> HExp Text Text -> Maybe [(HoleIndex, HoleIndex)]
renamingBetween expFirst expSecond
    | length firstOccurrences == length secondOccurrences
    , isOneToOne
    , showAST (rename (renamedBy pairing) expFirst) == showAST expSecond =
        Just pairing
    | otherwise = Nothing
  where
    -- The hole occurrences of each expression, in reading order.
    firstOccurrences, secondOccurrences :: [HoleIndex]
    firstOccurrences = occurrences expFirst
    secondOccurrences = occurrences expSecond

    -- Each index of the first expression with its partner, once.
    pairing :: [(HoleIndex, HoleIndex)]
    pairing = nub (zip firstOccurrences secondOccurrences)

    -- No index has two partners, either way.
    isOneToOne :: Bool
    isOneToOne =
        length (nub (map fst pairing)) == length pairing
            && length (nub (map snd pairing)) == length pairing

-- | A case of 'prop_matchRenamed'. A record, so that no two fields of one
-- type can be swapped.
data RenamedCase = RenamedCase
    { expBeforeKindChange :: HExp Text Text
    -- ^ The schema before its kind change, if it has one.
    , renamedSource :: RenderingSource
    -- ^ Where the schema and its rendering come from.
    , renamedKindChange :: Maybe (HoleIndex, KindChange Text)
    -- ^ The hole whose kinds the props change, and how, if one does.
    , renamedPieces :: [Text]
    -- ^ The rendering, then any text, cut at random points, empty pieces
    -- included.
    , renamedRenaming :: [(HoleIndex, HoleIndex)]
    -- ^ The one-to-one renaming of the schema's indices.
    , renamedForbidden :: ForbiddenCharacters
    -- ^ The characters the delimited folds forbid.
    , renamedRandomFolds :: RandomFunction HoleIndex (Maybe RandomChunksFold)
    -- ^ The random fold of each index that has one.
    , renamedAfterEnd :: RandomFunction HoleIndex RandomChunksFold
    -- ^ For each index, the random fold its renamed index's fold shows where
    -- it may differ from the index's: before the first text read, and past
    -- a rejection or an end.
    }
    deriving (Show)

-- | The schema a renamed case matches, before the renaming: its schema with
-- the kind change applied, if there is one.
expRenamedSchema :: RenamedCase -> HExp Text Text
expRenamedSchema renamedCase =
    maybe
        id
        (uncurry changeKind)
        (renamedKindChange renamedCase)
        (expBeforeKindChange renamedCase)

-- | Smaller renamed cases: the schema shrunk, the kind change dropped, or
-- the pieces or the forbidden characters shrunk, each on its own. The kind
-- change and the renaming keep only the holes the schema still has.
shrinkRenamedCase :: RenamedCase -> [RenamedCase]
shrinkRenamedCase renamedCase =
    map withSchema (shrinkSchema (expBeforeKindChange renamedCase))
        <> [ renamedCase{renamedKindChange = Nothing}
           | isJust (renamedKindChange renamedCase)
           ]
        <> [ renamedCase{renamedPieces = pieces, renamedSource = FromReachable}
           | pieces <- shrink (renamedPieces renamedCase)
           ]
        <> [ renamedCase{renamedForbidden = forbidden}
           | forbidden <- shrinkForbidden (renamedForbidden renamedCase)
           ]
  where
    -- The case with a smaller schema.
    withSchema :: HExp Text Text -> RenamedCase
    withSchema expShrunk =
        renamedCase
            { expBeforeKindChange = expShrunk
            , renamedSource = FromReachable
            , renamedKindChange =
                mfilter (isKept . fst) (renamedKindChange renamedCase)
            , renamedRenaming =
                filter (isKept . fst) (renamedRenaming renamedCase)
            }
      where
        -- Whether the smaller schema still has the hole.
        isKept :: HoleIndex -> Bool
        isKept = (`elem` occurrences expShrunk)

-- | The table of a renamed case's choice of fold for each hole of the
-- schema before the renaming.
renamedCaseTables :: RenamedCase -> [String]
renamedCaseTables renamedCase =
    holeChoiceTables
        (describeRandomFold <$> renamedRandomFolds renamedCase)
        (expRenamedSchema renamedCase)

-- | Matching commutes with renaming: matching a renamed schema, each
-- renamed index read by the fold of the index it came from, gives the
-- renamed results. After each piece and after the finish, the renamed
-- side's views are the original views renamed, compared by 'showAST'
-- (runs, chunks and props alike), and its outcome is the original's, with
-- the hole its message names renamed. The schema is delimited, ambiguous,
-- or any reachable one, and half the time its props then leave one hole
-- undefined or give it a second kind, which no public operation builds
-- ('changeKind'). The input is its rendering, then any text, cut anywhere,
-- empty pieces included; the renaming is one-to-one on the indices of the
-- structure, onto those indices and fresh ones, and renames the props
-- exactly ('renameIndices'); each index is read by its delimited fold,
-- forbidding random characters, or by a random fold, and each renamed index
-- by a fold that agrees with its index's until they end, and is random
-- wherever else it may differ ('agreeingUntilEnded'). An input with at most
-- 'fewerSplitsChecked' splits is also checked on every split 'allSplits'
-- lists.
prop_matchRenamed :: Property
prop_matchRenamed =
    checkCoverage
        ( forAllShrinkShow
            genRenamedCase
            shrinkRenamedCase
            (showWithTables renamedCaseTables)
            renamedMatchesAlike
        )
  where
    -- A schema, its input in pieces, a renaming, and the folds.
    genRenamedCase :: Gen RenamedCase
    genRenamedCase = do
        (source, (expRendered, _, renderedText)) <- genSchemaRendering
        kindChange <- genKindChange expRendered
        textAfter <- arbitrary
        let
            -- What the schema renders, then any text.
            inputText :: Text
            inputText = renderedText <> textAfter
        pieces <- genSplits inputText
        renaming <- genInjectiveRenaming (nub (occurrences expRendered))
        forbidden <-
            ForbiddenCharacters <$> genBiasedText inputText
        randomFolds <- arbitrary
        afterEnd <- arbitrary
        pure
            RenamedCase
                { expBeforeKindChange = expRendered
                , renamedSource = source
                , renamedKindChange = kindChange
                , renamedPieces = pieces
                , renamedRenaming = renaming
                , renamedForbidden = forbidden
                , renamedRandomFolds = randomFolds
                , renamedAfterEnd = afterEnd
                }

    -- No change half the time. The other half, when the schema has a
    -- hole, one hole of its structure and a change its kind doesn't
    -- already make: leaving it undefined, or adding a kind it lacks.
    -- Adding a kind the hole has would only replace its filling, giving a
    -- well-formed schema, which the unchanged half reaches already.
    genKindChange
        :: HExp Text Text -> Gen (Maybe (HoleIndex, KindChange Text))
    genKindChange expRendered =
        case nub (occurrences expRendered) of
            [] -> pure Nothing
            schemaIndices ->
                frequency
                    [ (1, pure Nothing)
                    , (1, Just <$> (elements schemaIndices >>= changeFor))
                    ]
      where
        -- The hole with a change drawn for it.
        changeFor :: HoleIndex -> Gen (HoleIndex, KindChange Text)
        changeFor hole =
            (,) hole <$> oneof (pure Undefine : kindsLacking hole)

        -- The changes that add a kind the hole lacks in the rendered
        -- schema.
        kindsLacking :: HoleIndex -> [Gen (KindChange Text)]
        kindsLacking hole = case kindOf expRendered hole of
            KEmpty -> [genAlsoFilled, genAlsoPlugged]
            KFilled _ -> [pure AlsoEmpty, genAlsoPlugged]
            KPlugged _ -> [pure AlsoEmpty, genAlsoFilled]
            KUndef -> [pure AlsoEmpty, genAlsoFilled, genAlsoPlugged]

        -- The filled kind, with any filling.
        genAlsoFilled :: Gen (KindChange Text)
        genAlsoFilled = AlsoFilled <$> arbitrary

        -- The plugged kind, with any filling.
        genAlsoPlugged :: Gen (KindChange Text)
        genAlsoPlugged = AlsoPlugged <$> arbitrary

    -- After each piece and after the finish, the renamed match gives the
    -- renamed results.
    renamedMatchesAlike :: RenamedCase -> Property
    renamedMatchesAlike
        renamedCase@RenamedCase
            { renamedSource = source
            , renamedKindChange = kindChange
            , renamedPieces = pieces
            , renamedRenaming = renaming
            , renamedForbidden = forbidden
            , renamedRandomFolds = randomFolds
            , renamedAfterEnd = afterEnd
            } =
            cover 15 (source == FromDelimited) "a delimited schema"
                . cover 18 (source == FromAmbiguous) "an ambiguous schema"
                . cover 16 (source == FromReachable) "a reachable schema"
                . cover 40 movedToFresh "an index moved to a fresh one"
                . cover 40 randomEmptyHole "an empty hole with a random fold"
                . cover 8 leftUndefined "an index left undefined"
                . cover 14 givenSecondKind "an index with two kinds"
                $ forDrawnAndListedSplits
                    fewerSplitsChecked
                    pieces
                    [ onSomeSplit
                        38
                        "an empty hole with a random fold, 2+ pieces"
                        ((randomEmptyHole &&) . (>= 2) . length)
                    , onSomeSplit 29 "a failure names a hole" namesHole
                    , onSomeSplit 5 "the match is done" (isDone . lastResult)
                    , inThreeOrMorePieces 45
                    , onSomeSplit
                        2
                        "a failure names an undefined hole"
                        failsUndefined
                    , onSomeSplit
                        6
                        "a fold ends before the finish"
                        (foldEndsBeforeFinish holeFolds expSchema)
                    , onSomeSplit
                        25
                        "a fold rejects before the finish"
                        (failsAtRejection . feedPieces holeFolds expSchema)
                    , withAnEmptyPiece 24
                    , everySplitChecked 2.5
                    ]
                    alikeOnSplit
          where
            -- After each piece of the split and after the finish, the
            -- renamed match gives the renamed results.
            alikeOnSplit :: [Text] -> Property
            alikeOnSplit splitPieces =
                conjoin
                    ( zipWith
                        (renamedAlike renaming)
                        (stepResults holeFolds expSchema splitPieces)
                        (stepResults renamedFolds expRenamed splitPieces)
                    )

            -- The schema matched, before the renaming.
            expSchema :: HExp Text Text
            expSchema = expRenamedSchema renamedCase

            -- The schema renamed.
            expRenamed :: HExp Text Text
            expRenamed = renameIndices (renamedBy renaming) expSchema

            -- Each renamed index read by a fold that agrees, until they
            -- end, with the fold of the index it came from, and is that
            -- index's random fold wherever else the two may differ; no
            -- other index is read.
            renamedFolds :: HoleIndex -> FillingFold Text
            renamedFolds renamedIndex =
                maybe
                    (delimitedFolds forbidNothing expRenamed renamedIndex)
                    (agreeingUntilEnded afterEnd holeFolds)
                    (lookup renamedIndex (map swap renaming))

            -- Each index read by its delimited fold or its random fold.
            holeFolds :: HoleIndex -> FillingFold Text
            holeFolds =
                delimitedOrRandom
                    (delimitedFolds forbidden expSchema)
                    (fmap randomChunksFoldOf <$> randomFolds)

            -- The result of the split after the finish.
            lastResult :: [Text] -> IncResult Text Text
            lastResult = feedAll holeFolds expSchema

            -- Whether an empty hole is read by a random fold.
            randomEmptyHole :: Bool
            randomEmptyHole =
                randomAtSomeHole (emptyHoles expSchema) randomFolds

            -- Some index is renamed to one the structure doesn't have.
            movedToFresh :: Bool
            movedToFresh =
                any ((`notElem` occurrences expSchema) . snd) renaming

            -- The props leave a hole of the structure undefined.
            leftUndefined :: Bool
            leftUndefined = case kindChange of
                Just (_, Undefine) -> True
                _ -> False

            -- The props give a hole a second kind: the generator adds
            -- only a kind the hole lacks.
            givenSecondKind :: Bool
            givenSecondKind = case kindChange of
                Just (_, Undefine) -> False
                Just _ -> True
                Nothing -> False

            -- The match of the split fails at the hole the props leave
            -- undefined.
            failsUndefined :: [Text] -> Bool
            failsUndefined splitPieces = case kindChange of
                Just (hole, Undefine) ->
                    failMsg (lastResult splitPieces) == Just (undefinedMsg hole)
                _ -> False

            -- The match of the split fails with a message that names a hole.
            namesHole :: [Text] -> Bool
            namesHole splitPieces =
                maybe
                    False
                    (\message -> renameMessage renaming message /= message)
                    (failMsg (lastResult splitPieces))

-- | The renamed result has the original's outcome, its message with the
-- hole renamed, and its views renamed, compared by 'showAST'.
renamedAlike
    :: [(HoleIndex, HoleIndex)]
    -> IncResult Text Text
    -> IncResult Text Text
    -> Property
renamedAlike renaming originalResult renamedResult =
    counterexample (show (originalResult, renamedResult)) $
        outcome renamedResult === outcome originalResult
            .&&. failMsg renamedResult
                === fmap (renameMessage renaming) (failMsg originalResult)
            .&&. showAST (incSchema renamedResult)
                === showAST (renamed (incSchema originalResult))
            .&&. showAST (incPrefix renamedResult)
                === showAST (renamed (incPrefix originalResult))
  where
    -- A view renamed exactly, props and all.
    renamed :: HExp Text Text -> HExp Text Text
    renamed = renameIndices (renamedBy renaming)

-- | Where a pair of schemas for 'prop_equalIsRenaming' comes from.
data PairSource
    = -- | A schema and a one-to-one renaming of it.
      PairRenamed
    | -- | A schema with some indices merged, then renamed one-to-one: a
      -- near miss, as sharing and kinds change.
      PairNearMiss
    | -- | Two small schemas the public API builds, for any '==' that
      -- comes by chance.
      PairSmall
    | -- | A schema and its 'normalize', renamed one-to-one: '==', and,
      -- when the schema has a stretch of empty holes, ambiguous and not a
      -- renaming, the region the hypothesis rules out.
      PairNormalized
    | -- | A schema with one filled hole plugged by 'commit', then renamed
      -- one-to-one: a near miss in which only a kind changes, filled to
      -- plugged, with the same filling.
      PairCommitted
    deriving (Eq, Show)

-- | Smaller pairs of schemas with a text: when the schemas have as many
-- parts as each other ('expParts'), a part of both dropped or shrunk, so
-- that a renamed pair stays one; then each schema shrunk alone, or the
-- text. A shrunk pair is any two schemas.
shrinkSchemaPair
    :: (PairSource, (HExp Text Text, Text), HExp Text Text)
    -> [(PairSource, (HExp Text Text, Text), HExp Text Text)]
shrinkSchemaPair (_, (expFirst, renderedText), expSecond) =
    [ (PairSmall, (expFirstShrunk, textShrunk), expSecondShrunk)
    | (expFirstShrunk, textShrunk, expSecondShrunk) <-
        [ (foldMap fst pairsShrunk, renderedText, foldMap snd pairsShrunk)
        | length firstParts == length secondParts
        , pairsShrunk <- shrinkList shrinkBoth partPairs
        ]
            <> [ (expShrunk, renderedText, expSecond)
               | expShrunk <- shrinkSchema expFirst
               ]
            <> [ (expFirst, renderedText, expShrunk)
               | expShrunk <- shrinkSchema expSecond
               ]
            <> [ (expFirst, textShrunk, expSecond)
               | textShrunk <- shrink renderedText
               ]
    ]
  where
    -- The parts of each schema.
    firstParts, secondParts :: [HExp Text Text]
    firstParts = expParts expFirst
    secondParts = expParts expSecond

    -- The parts of the two schemas, side by side. Dropping two empty chunks
    -- would change nothing, and shrinking would never end.
    partPairs :: [(HExp Text Text, HExp Text Text)]
    partPairs =
        filter
            ( \(firstPart, secondPart) ->
                not (isEmptyPart firstPart && isEmptyPart secondPart)
            )
            (zip firstParts secondParts)

    -- Two chunks shrunk alike.
    shrinkBoth
        :: (HExp Text Text, HExp Text Text)
        -> [(HExp Text Text, HExp Text Text)]
    shrinkBoth (firstPart, secondPart) =
        zip (shrinkPart firstPart) (shrinkPart secondPart)

-- | Without ambiguous holes, '==' is a renaming, and matching respects it.
-- For any pair of schemas: a renaming is '=='; when neither has an
-- ambiguous hole, '==' holds only between renamings; and then matching the
-- first schema's rendering, then any text, cut anywhere, with each index
-- of the first read by the delimited fold of its first delimiter, and each
-- index of the second by its own, made random wherever it may differ from
-- its partner's until they end ('agreeingUntilEnded'), so with any reason
-- once ended, gives the same outcome on both, with the message's hole
-- renamed, and views that are '=='. The pairs are renamings, near misses,
-- small schemas, which are '==' by chance, a schema and its 'normalize',
-- ambiguous ones included, or a schema and itself with a filled hole
-- committed. An input with at most 'mostSplitsChecked' splits is also
-- matched on every split 'allSplits' lists.
prop_equalIsRenaming :: Property
prop_equalIsRenaming =
    checkCoverage $
        forAllShrink genSchemaPair shrinkSchemaPair $
            \(source, (expFirst, renderedText), expSecond) ->
                forAll arbitrary $ \textAfter ->
                    forAll (genSplits (renderedText <> textAfter)) $ \pieces ->
                        forAll arbitrary $ \afterEnd ->
                            equalExactlyWhenRenamed
                                source
                                expFirst
                                expSecond
                                pieces
                                afterEnd
  where
    -- A pair of schemas, with the first one's rendering.
    genSchemaPair :: Gen (PairSource, (HExp Text Text, Text), HExp Text Text)
    genSchemaPair =
        oneof
            [ do
                (expFirst, renderedText) <- genFirst
                renaming <- genInjectiveRenaming (allHoles expFirst)
                pure
                    ( PairRenamed
                    , (expFirst, renderedText)
                    , rename (renamedBy renaming) expFirst
                    )
            , do
                (expFirst, renderedText) <- genFirst
                merging <- genRenaming (occurrences expFirst)
                let
                    -- The schema with some indices merged.
                    expMerged :: HExp Text Text
                    expMerged = rename (renamedBy merging) expFirst
                renaming <- genInjectiveRenaming (allHoles expMerged)
                pure
                    ( PairNearMiss
                    , (expFirst, renderedText)
                    , rename (renamedBy renaming) expMerged
                    )
            , do
                (expFirst, _, renderedText) <-
                    atRandomSize genReachableRendering
                expSecond <- atRandomSize genReachable
                pure (PairSmall, (expFirst, renderedText), expSecond)
            , do
                (expFirst, _, renderedText) <- genReachableRendering
                let
                    -- The schema with each stretch of empty holes merged.
                    expNormalized :: HExp Text Text
                    expNormalized = normalize expFirst
                renaming <- genInjectiveRenaming (allHoles expNormalized)
                pure
                    ( PairNormalized
                    , (expFirst, renderedText)
                    , rename (renamedBy renaming) expNormalized
                    )
            , do
                (expFirst, renderedText) <- genFirst
                expCommitted <- genCommitted expFirst
                renaming <- genInjectiveRenaming (allHoles expCommitted)
                pure
                    ( PairCommitted
                    , (expFirst, renderedText)
                    , rename (renamedBy renaming) expCommitted
                    )
            ]

    -- The schema with one of its filled holes, if it has any, plugged with
    -- its filling by 'commit'.
    genCommitted :: HExp Text Text -> Gen (HExp Text Text)
    genCommitted expSchema =
        case filter (isJust . fillingInHole expSchema) (allHoles expSchema) of
            [] -> pure expSchema
            filledIndices ->
                -- 'commit' of a filled index is never 'Nothing'.
                fromMaybe expSchema . commit expSchema
                    <$> elements filledIndices

    -- A schema from any source, and its rendering.
    genFirst :: Gen (HExp Text Text, Text)
    genFirst =
        (\(_, (expSchema, _, renderedText)) -> (expSchema, renderedText))
            <$> genSchemaRendering

    -- A renaming is '=='; without ambiguous holes, '==' is a renaming, and
    -- matching the pieces is alike on both, the message renamed.
    equalExactlyWhenRenamed
        :: PairSource
        -> HExp Text Text
        -> HExp Text Text
        -> [Text]
        -> RandomFunction HoleIndex RandomChunksFold
        -> Property
    equalExactlyWhenRenamed source expFirst expSecond pieces afterEnd =
        cover 9 (source == PairRenamed) "a renaming"
            . cover 9 (source == PairNearMiss) "a near miss"
            . cover 9 (source == PairSmall) "small schemas"
            . cover 9 (source == PairNormalized) "a schema and its normalize"
            . cover 9 (source == PairCommitted) "a filled hole committed"
            . cover
                4
                ( source == PairCommitted
                    && unambiguous
                    && isNothing renamingFound
                )
                "unambiguous, a filled hole against a plugged one"
            . cover 17 (unambiguous && isEqual) "unambiguous and =="
            . cover 13 (unambiguous && not isEqual) "unambiguous, not =="
            . cover
                3
                (not unambiguous && isEqual && isNothing renamingFound)
                "ambiguous, ==, not a renaming"
            . cover
                5
                (unambiguous && isEqual && not (null (repeatedHoles expFirst)))
                "unambiguous, ==, an index repeated"
            $ case renamingFound of
                Just renaming ->
                    counterexample "a renaming that is not ==" isEqual
                        .&&. matchesAlike renaming
                Nothing ->
                    counterexample
                        "== without ambiguous holes, but not a renaming"
                        (not (unambiguous && isEqual))
      where
        -- The renaming between them, if there is one.
        renamingFound :: Maybe [(HoleIndex, HoleIndex)]
        renamingFound = renamingBetween expFirst expSecond

        -- Whether the two schemas are '=='.
        isEqual :: Bool
        isEqual = expFirst == expSecond

        -- Neither schema has an ambiguous hole.
        unambiguous :: Bool
        unambiguous =
            null (ambiguousHoles expFirst) && null (ambiguousHoles expSecond)

        -- When neither schema has an ambiguous hole, matching the pieces,
        -- and every split listed beside them, is alike on both after each
        -- piece and after the finish.
        matchesAlike :: [(HoleIndex, HoleIndex)] -> Property
        matchesAlike renaming
            | unambiguous =
                forDrawnAndListedSplits
                    mostSplitsChecked
                    pieces
                    [ onSomeSplit
                        5
                        "unambiguous, a renaming, a fold ends before the finish"
                        (foldEndsBeforeFinish firstFolds expFirst)
                    , withAnEmptyPiece 11
                    , everySplitChecked 2
                    ]
                    ( \splitPieces ->
                        conjoin
                            ( zipWith
                                (alikeRenamed renaming)
                                (stepResults firstFolds expFirst splitPieces)
                                (stepResults secondFolds expSecond splitPieces)
                            )
                    )
            | otherwise = property True

        -- Each index of the first read by the delimited fold of its first
        -- delimiter.
        firstFolds :: HoleIndex -> FillingFold Text
        firstFolds = delimitedFolds forbidNothing expFirst

        -- Each index of the second read by the delimited fold of its first
        -- delimiter until it ends, and by its random fold wherever else
        -- the two may differ.
        secondFolds :: HoleIndex -> FillingFold Text
        secondFolds =
            agreeingUntilEnded afterEnd (delimitedFolds forbidNothing expSecond)

    -- The same outcome, the message's hole renamed, and views that are
    -- '=='.
    alikeRenamed
        :: [(HoleIndex, HoleIndex)]
        -> IncResult Text Text
        -> IncResult Text Text
        -> Property
    alikeRenamed renaming firstResult secondResult =
        alike firstResult secondResult
            .&&. failMsg secondResult
                === fmap (renameMessage renaming) (failMsg firstResult)

test_eqMatchBoundary :: UnitTest (Bool, Maybe String, Maybe [Text])
test_eqMatchBoundary =
    UnitTest
        { test_output =
            ( twoEmpty == oneEmpty
            , failMsg . finishIncremental $ matchDelimited twoEmpty "xa"
            , fillingsOf [1] . finishIncremental $ matchDelimited oneEmpty "xa"
            )
        , test_result = (True, Just (ambiguousMsg 1), Just ["x"])
        }
  where
    twoEmpty, oneEmpty :: HExp Text Text
    twoEmpty = empty 1 +> empty 2 +> "a"
    oneEmpty = empty 1 +> "a"

-- | A later occurrence of a repeated empty index, followed by an empty
-- hole, is listed as ambiguous, though the matcher reads it as a literal:
-- the schema is '==' to the one without the last hole, and the two match
-- differently.
test_eqMatchLaterRepeat
    :: UnitTest ([HoleIndex], [HoleIndex], Bool, Maybe [Text], Outcome)
test_eqMatchLaterRepeat =
    UnitTest
        { test_output =
            ( ambiguousHoles expLaterRepeat
            , ambiguousHoles expMerged
            , expLaterRepeat == expMerged
            , fillingsOf [1, 3] . finishIncremental $
                matchDelimited expLaterRepeat "x-xyz"
            , outcome . finishIncremental $ matchDelimited expMerged "x-xyz"
            )
        , test_result = ([1], [], True, Just ["x", "yz"], ODone "yz")
        }
  where
    -- Hole 1, -, hole 1 again and hole 3.
    expLaterRepeat :: HExp Text Text
    expLaterRepeat = empty 1 +> "-" +> empty 1 +> empty 3

    -- Hole 1, - and hole 1 again: what 'normalize' makes of the first.
    expMerged :: HExp Text Text
    expMerged = empty 1 +> "-" +> empty 1

testParseUnitHExp :: Parser (HExp Text ())
testParseUnitHExp = hExpParser

test_parseFail1 :: UnitTest (Maybe (HExp Text Text))
test_parseFail1 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$(a)"
        , test_output = Nothing
        }

test_parseFail2 :: UnitTest (Maybe (HExp Text Text))
test_parseFail2 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$-1(a)"
        , test_output = Nothing
        }

test_parseIndexBounds :: UnitTest (Maybe [HoleIndex], Maybe [HoleIndex])
test_parseIndexBounds =
    UnitTest
        { test_output =
            ( allHoles <$> parseTest testParseHExp (holeAt largest)
            , allHoles <$> parseTest testParseHExp (holeAt (largest + 1))
            )
        , test_result = (Just [maxBound], Nothing)
        }
  where
    largest :: Integer
    largest = toInteger (maxBound :: HoleIndex)

    holeAt :: Integer -> Text
    holeAt index = "$" <> DT.pack (show index) <> "()"

test_parseFail3 :: UnitTest (Maybe (HExp Text Text))
test_parseFail3 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1a)bar"
        , test_output = Nothing
        }

test_parseFail4 :: UnitTest (Maybe (HExp Text Text))
test_parseFail4 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1(abar"
        , test_output = Nothing
        }

test_parseFail5 :: UnitTest (Maybe (HExp Text Text))
test_parseFail5 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1((a)bar"
        , test_output = Nothing
        }

test_parseFail6 :: UnitTest (Maybe (HExp Text Text))
test_parseFail6 =
    UnitTest
        { test_result = parseTest testParseHExp "foo$1(\\a)bar"
        , test_output = Nothing
        }

test_parseFail7 :: UnitTest (Maybe (HExp Text ()))
test_parseFail7 =
    UnitTest
        { test_result = parseTest testParseUnitHExp "foo$1(aa)bar"
        , test_output = Nothing
        }

-- | The three text laws at a text type: 'toText' maps '<>' to '<>' and
-- 'mempty' to the empty text, and a text is 'mempty' exactly when its
-- 'toText' is empty. @text@ is the text type, as the matcher takes it; the
-- texts come from the generator, and each pair of them must reach the
-- checks' minimums.
prop_textLaws
    :: forall text
     . (TextLike text, Monoid text, Eq text, Show text)
    => Gen text
    -> [Check (text, text)]
    -> Property
prop_textLaws genText checks =
    forAll ((,) <$> genText <*> genText) $ \texts@(front, back) ->
        covering checks texts $
            toText (front <> back) === toText front <> toText back
                .&&. toText (mempty :: text) === DT.empty
                .&&. (front == mempty) === DT.null (toText front)

-- | Whether either string of a pair holds a surrogate code point.
holdsSurrogate :: (String, String) -> Bool
holdsSurrogate (front, back) = any isSurrogate (front <> back)

-- | Whether both texts of a pair are non-empty, so that the first law
-- joins two texts.
bothNonEmpty :: (Monoid text, Eq text) => (text, text) -> Bool
bothNonEmpty (front, back) = front /= mempty && back /= mempty

-- | A string: half the time one 'arbitrary' draws, which never holds a
-- surrogate code point, and otherwise one in which a quarter of the
-- characters are surrogate code points, which 'toText' turns into U+FFFD.
genStringWithSurrogates :: Gen String
genStringWithSurrogates =
    oneof
        [ arbitrary
        , listOf (frequency [(3, arbitrary), (1, choose ('\xD800', '\xDFFF'))])
        ]

prop_showASTTotal :: HExp Text Text -> Property
prop_showASTTotal e =
    covering
        [ atLeast 25 "a filled hole" ((> 0) . numberOfFilledHoles)
        , atLeast 20 "a plugged hole" ((> 0) . numberOfPluggedHoles)
        ]
        e
        (total (showAST e))

test_showASTChunk :: UnitTest Text
test_showASTChunk =
    UnitTest
        { test_output = showAST (chunk "a\"b\n" :: HExp Text Text)
        , test_result =
            DT.intercalate
                "\n"
                [ "HExp"
                , "  (IChunk \"a\\\"b\\n\")"
                , "  (MkHProps"
                , "    { _emptyHolesHP = []"
                , "    , _filledHolesHP = fromList []"
                , "    , _pluggedHoleHP = fromList []"
                , "    })"
                ]
        }

test_showASTKinds :: UnitTest Text
test_showASTKinds =
    UnitTest
        { test_output = showAST e
        , test_result =
            DT.intercalate
                "\n"
                [ "HExp"
                , "  (ICompose \"a\" (0 :| [1])"
                , "    (ICompose \"b\" (2 :| [])"
                , "      (IChunk \"c\")))"
                , "  (MkHProps"
                , "    { _emptyHolesHP = [0]"
                , "    , _filledHolesHP = fromList [(1,\"x\")]"
                , "    , _pluggedHoleHP = fromList [(2,\"y\")]"
                , "    })"
                ]
        }
  where
    e :: HExp Text Text
    e = "a" +> empty 0 +> filled 1 "x" +> "b" +> plugged 2 "y" +> "c"

test_showASTRun :: UnitTest Text
test_showASTRun =
    UnitTest
        { test_output = showAST (empty 0 +> empty 1 :: HExp Text Text)
        , test_result =
            DT.intercalate
                "\n"
                [ "HExp"
                , "  (ICompose \"\" (0 :| [1])"
                , "    (IChunk \"\"))"
                , "  (MkHProps"
                , "    { _emptyHolesHP = [0,1]"
                , "    , _filledHolesHP = fromList []"
                , "    , _pluggedHoleHP = fromList []"
                , "    })"
                ]
        }

-- | Where a quoted filling has got to: its opening so far, the name inside
-- the quotes, the name once the quote closes, or why it is rejected.
data QuotedReading
    = QuotedOpening Text
    | QuotedInside Text
    | QuotedClosed Text
    | QuotedRejected Text

-- | The opening, then a name in double quotes. It has a filling only at the
-- closing quote, so text inside the quotes never ends it.
quotedFold :: Text -> FillingFold Text
quotedFold opening =
    foldFilling @QuotedReading
        readCharacter
        result
        rejection
        (QuotedOpening DT.empty)
  where
    openingQuote :: Text
    openingQuote = opening <> "\""

    readCharacter :: QuotedReading -> Char -> QuotedReading
    readCharacter (QuotedOpening seen) character
        | seenNow == openingQuote = QuotedInside DT.empty
        | seenNow `DT.isPrefixOf` openingQuote = QuotedOpening seenNow
        | otherwise = QuotedRejected ("expecting " <> DT.show openingQuote)
      where
        seenNow :: Text
        seenNow = DT.snoc seen character
    readCharacter (QuotedInside name) '"' = QuotedClosed name
    readCharacter (QuotedInside name) character =
        QuotedInside (DT.snoc name character)
    readCharacter (QuotedClosed _) _ =
        QuotedRejected "text after the closing quote"
    readCharacter rejected@QuotedRejected{} _ = rejected

    result :: QuotedReading -> Either Text Text
    result (QuotedOpening _) = Left ("expecting " <> DT.show openingQuote)
    result (QuotedInside name) =
        Left ("expecting a closing quote after " <> name)
    result (QuotedClosed name) = Right name
    result (QuotedRejected reason) = Left reason

    rejection :: QuotedReading -> Maybe Text
    rejection (QuotedRejected reason) = Just reason
    rejection _ = Nothing

-- | A name holding hole 2's delimiter, @ to @, reads whole, fed whole and
-- one character at a time.
test_quotedName :: UnitTest (Maybe [Text], Maybe [Text])
test_quotedName =
    UnitTest
        { test_output =
            ( fillingsOf [2, 3] . finishIncremental $
                matchIncrementalWith copySchema copyFolds input
            , fillingsOf [2, 3] $
                feedAll copyFolds copySchema (DT.chunksOf 1 input)
            )
        , test_result = (Just names, Just names)
        }
  where
    copySchema :: HExp Text Text
    copySchema = "copy program" +> empty 2 +> " to " +> empty 3

    copyFolds :: HoleIndex -> FillingFold Text
    copyFolds hole = quotedFold (if hole == 2 then " from " else "")

    input :: Text
    input = "copy program from \"Ana to Lam\" to \"Sam Lee\""

    names :: [Text]
    names = ["Ana to Lam", "Sam Lee"]

-- | The schema @create$1() program@.
createSchema :: HExp Text Text
createSchema = "create" +> empty 1 +> " program"

-- | Nothing, or a space, a number and a unit, as their text.
durationHoleFold :: FillingFold Text
durationHoleFold =
    orFold
        (keywordFold [("", "")])
        (spaced <$> pairFold ' ' (keywordFold [("", ())]) duration)
  where
    duration :: FillingFold (Natural, Text)
    duration =
        pairFold
            ' '
            naturalFold
            (keywordFold [("week", "week"), ("weeks", "weeks")])

    spaced :: ((), (Natural, Text)) -> Text
    spaced (_, (count, unit)) = " " <> DT.show count <> " " <> unit

-- | Hole 1 ends at its longest reading, and the literal follows it.
test_createEnds :: UnitTest [Maybe [Text]]
test_createEnds =
    UnitTest
        { test_output =
            map
                ( fillingsOf [1]
                    . finishIncremental
                    . matchIncrementalWith createSchema (const durationHoleFold)
                )
                [ "create program"
                , "create 4 week program"
                , "create 4 weeks program"
                ]
        , test_result = [Just [""], Just [" 4 week"], Just [" 4 weeks"]]
        }

-- | @create 4 week@ is partial with its reading, and fails at the end of
-- input naming the literal after the hole.
test_createPartial :: UnitTest (Outcome, Maybe Text, Maybe String)
test_createPartial =
    UnitTest
        { test_output =
            ( outcome partialResult
            , fillingInHole (incSchema partialResult) 1
            , failMsg (finishIncremental partialResult)
            )
        , test_result =
            ( OPartial
            , Just " 4 week"
            , Just "unexpected end of input, expecting \" program\""
            )
        }
  where
    partialResult :: IncResult Text Text
    partialResult =
        matchIncrementalWith
            createSchema
            (const durationHoleFold)
            "create 4 week"

-- | Free text never ends, so the literal after it fails at the end of input.
test_freeTextReadsOn :: UnitTest (Maybe String)
test_freeTextReadsOn =
    UnitTest
        { test_output =
            failMsg . finishIncremental $
                matchIncrementalWith freeSchema (const textFold) "axb"
        , test_result = Just "unexpected end of input, expecting \"b\""
        }
  where
    freeSchema :: HExp Text Text
    freeSchema = "a" +> empty 1 +> "b"
