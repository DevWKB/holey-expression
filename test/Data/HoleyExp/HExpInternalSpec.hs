{- |
Module      : HExpInternalSpec
Description : Testing spec for the holey expressions API
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

Various properties of the holey-expressions API.
-}
module Data.HoleyExp.HExpInternalSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.Either            (isRight)
import Data.Foldable          (toList)
import Data.HoleyExp.Text
import Data.List              (group,
                               nub,
                               sort)
import Data.Maybe             (fromMaybe,
                               isJust,
                               isNothing,
                               listToMaybe)
import Data.Text              qualified as DT
import Numeric.Natural        (Natural)
import Test.QuickCheck.HExp   (genHExp,
                               genLinear,
                               genLinearDelimited,
                               genPluggedHExp,
                               genReachable,
                               genSomePluggedHExp)
import Test.Helpers           (UnitTest (..),
                               occurrences,
                               parseTest,
                               testParseHExp,
                               test_case)
import Test.Hspec
import Test.Hspec.QuickCheck  (prop)
import Test.QuickCheck        (Arbitrary (arbitrary),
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
                               frequency,
                               listOf,
                               shuffle,
                               suchThatMaybe,
                               total,
                               (.&&.),
                               (===))
import Test.QuickCheckHelpers (atLeast,
                               covering)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        describe "composition" $ do
            prop "associativity" $
                prop_associativeCompose
            prop "identity" $
                prop_identityCompose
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
        describe "equality" $ do
            prop "filling then emptying a hole changes nothing" $
                forAll genHExp prop_updateRoundTrip
        describe "decompose" $ do
            prop "the rest keeps the kinds of its holes" $
                forAll genSomePluggedHExp prop_decomposeKinds
        describe "incremental matching" $ do
            prop "each index has one kind along the way" $
                forAll genHExp prop_matchKindsDisjoint
        describe "schemas" $ do
            prop "repeatedHoles agrees with the hole occurrences" $
                forAll genHExp prop_repeatedOracle
            prop "genLinear is linear" $
                forAll genLinear prop_genLinear
            prop "ambiguousHoles agrees with the matcher" $
                forAll genLinear prop_ambiguousMatcher
            prop "a delimited schema matches with no ambiguous hole" $
                forAll genLinearDelimited prop_delimitedMatches
            prop "the matcher recovers fillings, however input is split" $
                prop_roundTrip
            prop "every proper prefix of an input is partial" $
                prop_prefixPartial
            prop "repeated holes of a composition" $
                forAllPairs prop_repeatedCompose
            prop "matching respects == on linear, delimited schemas" $
                prop_matchRespectsEq
            prop "genFilledInput is non-trivial" prop_filledInputNonTrivial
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
        describe "renderWith:" $ do
            test_case "an empty hole" test_renderWithEmpty
            test_case "a filled hole, in both modes" test_renderWithFilled
            test_case "the placeholder gets the index" test_renderWithIndex
        describe "Schemas:" $ do
            test_case "a plugged hole delimits" test_schemaPlugged
            test_case "an empty-text filled hole is skipped" test_schemaSkip
            test_case "one ambiguous hole in the middle" test_schemaMiddle
            test_case "two ambiguous holes, in order" test_schemaTwo
            test_case "repeats across kinds" test_schemaRepeats
            test_case "an empty run is one hole for ==, not the matcher" $
                test_eqMatchBoundary
        describe "Plugged holes:" $ do
            test_case "plugged gives one plugged hole" test_pluggedHole
            test_case "a plugged hole renders" test_pluggedRender
        describe "Composition:" $ do
            test_case "empty then filled" test_emptyThenFilled
            test_case "filled then empty" test_filledThenEmpty
        describe "Equality:" $ do
            test_case "hole order matters" test_eqOrder
            test_case "indices up to renaming" test_eqRename
            test_case "shared indices matter" test_eqSharing
            test_case "a repeated empty hole is one hole" test_eqRepeat
            test_case "consecutive empty holes are one" test_eqEmptyRun
        describe "Decompose:" $ do
            test_case "the rest can be a chunk" test_decomposeChunk
        describe "Incremental matching:" $ do
            test_case "a repeated index, same text" test_matchRepeatSame
            test_case "a repeated index, other text" test_matchRepeatOther
            test_case "a repeated index after a failure" test_matchRepeatPartial
            test_case "a repeated index as delimiter" test_matchRepeatDelim
            test_case "a rejected filling names hole 2" test_matchRejectSecond
            test_case "a rejected filling names hole 1" test_matchRejectFirst
            test_case "finished too early names no hole" test_matchEndEarly
        describe "showAST:" $ do
            test_case "a chunk, escaped" test_showASTChunk
            test_case "every kind of hole" test_showASTKinds
            test_case "a run is shown unmerged" test_showASTRun

prop_associativeCompose
    :: HExp Text Text
    -> HExp Text Text
    -> HExp Text Text
    -> Property
prop_associativeCompose t1 t2 t3 =
    property $
        t1 +> (t2 +> t3) == (t1 +> t2) +> t3

prop_identityCompose
    :: HExp Text Text
    -> Property
prop_identityCompose t =
    property $
        (mempty +> t) == t && (t +> mempty) == t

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
        $ maybe (property True) (renderWith m ph e ===) r
  where
    r :: Maybe Text
    r = render m e

    ph :: Natural -> Text
    ph i = x <> DT.show i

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
        { test_output = renderWith FilledAsHole ph e
        , test_result = "from $1 to $2"
        }
  where
    ph :: Natural -> Text
    ph i = "$" <> DT.show i

    e :: HExp Text Text
    e = "from " +> empty 1 +> " to " +> empty 2

-- | The kind of one hole index, read through the public API.
data Kind = KEmpty | KFilled Text | KPlugged Text | KUndef
    deriving (Eq, Show)

kindOf :: HExp Text Text -> Natural -> Kind
kindOf e i
    | i `elem` emptyHoles e = KEmpty
    | Just f <- fillingInHole e i = KFilled f
    | Just f <- holePlug e i = KPlugged f
    | otherwise = KUndef

-- | Runs a property over two expressions that often share an index.
forAllPairs :: (HExp Text Text -> HExp Text Text -> Property) -> Property
forAllPairs p =
    forAll genSomePluggedHExp $ \e1 ->
        forAll genSomePluggedHExp $ \e2 ->
            checkCoverage
                . cover 10 (any (`elem` allHoles e1) (allHoles e2)) "shared"
                $ p e1 e2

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

-- | A plugged hole is a committed filled hole, also after an expression
-- that may share its index.
prop_pluggedCommit :: Property
prop_pluggedCommit =
    forAll (genSomePluggedHExp :: Gen (HExp Text Text)) $ \e ->
        forAll (elements (allHoles e <> [0 .. 3])) $ \i ->
            forAll (arbitrary :: Gen Text) $ \f ->
                checkCoverage
                    . cover 20 (i `elem` allHoles e) "shared index"
                    $ commit (e +> filled i f) i === Just (e +> plugged i f)

-- | Every index in the structure, each once.
prop_allHoles :: HExp Text Text -> Property
prop_allHoles e =
    checkCoverage
        . cover 20 (length (allHoles e) >= 3) "3+ holes"
        $ sort (allHoles e) === sort (nub (occurrences e))
            .&&. nub (allHoles e) === allHoles e

test_pluggedHole :: UnitTest ([Natural], Maybe Text, [Natural], [Natural])
test_pluggedHole =
    UnitTest
        { test_output = (pluggedHoles e, holePlug e 1, emptyHoles e, filled')
        , test_result = ([1], Just "a", [], [])
        }
  where
    e :: HExp Text Text
    e = plugged 1 "a"

    filled' :: [Natural]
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
holeView :: HExp Text Text -> ([Natural], [Natural], Maybe Text)
holeView e = (emptyHoles e, filledHoles e, fillingInHole e 1)

test_emptyThenFilled :: UnitTest ([Natural], [Natural], Maybe Text)
test_emptyThenFilled =
    UnitTest
        { test_output = holeView (empty 1 +> filled 1 "b")
        , test_result = ([], [1], Just "b")
        }

test_filledThenEmpty :: UnitTest ([Natural], [Natural], Maybe Text)
test_filledThenEmpty =
    UnitTest
        { test_output = holeView (filled 1 "a" +> empty 1)
        , test_result = ([1], [], Nothing)
        }

-- | Holds when no index has two kinds.
disjointKinds :: HExp Text Text -> Property
disjointKinds e = nub (allHoles e) === allHoles e

prop_updateRoundTrip :: HExp Text Text -> Property
prop_updateRoundTrip e =
    forAll arbitrary $ \f ->
        checkCoverage
            . cover 10 (not (null (emptyHoles e))) "has empty holes"
            $ conjoin
                [ (update e i (Just f) >>= \e' -> update e' i Nothing)
                    === Just e
                | i <- emptyHoles e
                ]

prop_decomposeKinds :: HExp Text Text -> Property
prop_decomposeKinds e = case e of
    Compose _ _ t -> conjoin [kindOf t i === kindOf e i | i <- allHoles t]
    _ -> property True

-- | Each result of feeding the pieces in turn, then ending the input.
results :: IncResult Text Text -> [Text] -> [IncResult Text Text]
results r [] = [r, finishIncremental r]
results r (p : ps) = r : results (feedIncremental r p) ps

isDone :: IncResult Text Text -> Bool
isDone (IncDone _ _) = True
isDone _ = False

-- | Matches the schema against a consistent input, one filling per index,
-- fed in pieces.
prop_matchKindsDisjoint :: HExp Text Text -> Property
prop_matchKindsDisjoint e = forAll input $ \t ->
    forAll (choose (1, max 1 (DT.length t))) $ \n ->
        let rs :: [IncResult Text Text]
            rs = case DT.chunksOf n t of
                [] -> results (matchIncrementalWith e Right "") []
                (p : ps) -> results (matchIncrementalWith e Right p) ps
         in checkCoverage
                . cover 10 (any isDone rs) "matched"
                $ conjoin (map (disjointKinds . incPrefix) rs)
  where
    input :: Gen Text
    input = do
        fs <- traverse (\i -> (,) i <$> arbitrary) (emptyHoles e)
        let result :: Maybe (HExp Text Text)
            result = plugAll (commitAll e) (\_ i -> lookup i fs)
        pure $ fromMaybe "" (result >>= render FilledAsPlugged)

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
                matchIncrementalWith repeated Right "a1b1c"
        , test_result = Just "a1b1c"
        }

test_matchRepeatOther :: UnitTest (Maybe Text)
test_matchRepeatOther =
    UnitTest
        { test_output =
            matched . finishIncremental $
                matchIncrementalWith repeated Right "a1b2c"
        , test_result = Nothing
        }

test_matchRepeatPartial :: UnitTest ([Natural], [Natural])
test_matchRepeatPartial =
    UnitTest
        { test_output = (emptyHoles e, filledHoles e)
        , test_result = ([], [1])
        }
  where
    one :: Text -> Either Text Text
    one t = if t == "1" then Right t else Left "not 1"

    e :: HExp Text Text
    e = incPrefix $ matchIncrementalWith repeated one "a1bx"

test_matchRepeatDelim :: UnitTest (Maybe Text)
test_matchRepeatDelim =
    UnitTest
        { test_output =
            matched . finishIncremental $
                matchIncrementalWith s Right "a1bX1c"
        , test_result = Just "a1bX1c"
        }
  where
    s :: HExp Text Text
    s = chunk "a" +> empty 1 +> chunk "b" +> empty 2 +> empty 1 +> chunk "c"

-- | The message of a failed match.
failMsg :: IncResult Text Text -> Maybe String
failMsg (IncFail _ _ m) = Just m
failMsg _ = Nothing

-- | A schema with two holes, each followed by a literal.
twoHoles :: HExp Text Text
twoHoles = "a" +> empty 1 +> "b" +> empty 2 +> "c"

-- | A filling parser that rejects only @x@.
bad :: Text -> Either Text Text
bad t = if t == "x" then Left "bad" else Right t

test_matchRejectSecond :: UnitTest (Maybe String)
test_matchRejectSecond =
    UnitTest
        { test_output = failMsg $ matchIncrementalWith twoHoles bad "a1bxc"
        , test_result = Just "hole 2: bad"
        }

test_matchRejectFirst :: UnitTest (Maybe String)
test_matchRejectFirst =
    UnitTest
        { test_output = failMsg $ matchIncrementalWith twoHoles bad "axb1c"
        , test_result = Just "hole 1: bad"
        }

test_matchEndEarly :: UnitTest (Maybe String, Maybe String)
test_matchEndEarly =
    UnitTest
        { test_output = (failMsg r, failMsg (finishIncremental r))
        , test_result =
            (Nothing, Just "unexpected end of input, expecting \"c\"")
        }
  where
    r :: IncResult Text Text
    r = matchIncrementalWith twoHoles Right "a1bx"

-- | The text of a schema with every empty hole given the empty filling.
emptyFilled :: HExp Text Text -> Text
emptyFilled = renderWith FilledAsPlugged (const "")

-- | The matcher's message for an ambiguous hole.
ambiguousMsg :: Natural -> String
ambiguousMsg i =
    "ambiguous hole " <> show i <> ": followed by another empty hole"

-- | The fillings of the given holes after a complete match.
fillingsOf :: [Natural] -> IncResult Text Text -> Maybe [Text]
fillingsOf is (IncDone e "") = traverse (fillingInHole e) is
fillingsOf _ _ = Nothing

-- | Match the pieces in turn, then end the input.
feedAll :: HExp Text Text -> [Text] -> IncResult Text Text
feedAll e [] = finishIncremental (matchIncrementalWith e Right "")
feedAll e (p : ps) = finishIncremental (foldl feedIncremental start ps)
  where
    start :: IncResult Text Text
    start = matchIncrementalWith e Right p

-- | Each empty hole with its delimiter: the first non-empty literal after
-- it, or the empty text at the end. Independent of the library's own.
delimiters :: HExp Text Text -> [(Natural, Text)]
delimiters e = go (pieces e)
  where
    pieces :: HExp Text Text -> [Either Natural Text]
    pieces (Compose c hs t) = Right c : map piece (toList hs) <> pieces t
    pieces (Chunk c) = [Right c]

    piece :: Natural -> Either Natural Text
    piece i = case kindOf e i of
        KEmpty -> Left i
        KFilled f -> Right f
        KPlugged f -> Right f
        KUndef -> Right ""

    go :: [Either Natural Text] -> [(Natural, Text)]
    go (Left i : ps) = (i, next ps) : go ps
    go (Right _ : ps) = go ps
    go [] = []

    next :: [Either Natural Text] -> Text
    next ps = case [t | Right t <- takeWhile isRight ps, not (DT.null t)] of
        (t : _) -> t
        [] -> ""

-- | The first occurrence of the delimiter in @f <> d@ is right after @f@,
-- so the matcher ends the filling exactly there.
endsAt :: Text -> Text -> Bool
endsAt d f =
    DT.null d || DT.length (fst (DT.breakOn d (f <> d))) == DT.length f

-- | The non-empty proper prefixes of a text.
prefixes :: Text -> [Text]
prefixes d = [DT.take k d | k <- [1 .. DT.length d - 1]]

-- | A delimited schema, fillings for its empty holes, and the schema's
-- text with them. Fillings use the literals' own characters, so they may
-- hold part of a delimiter, but each ends where its delimiter starts.
genFilledInput :: Gen (HExp Text Text, [(Natural, Text)], Text)
genFilledInput = do
    e <- genLinearDelimited
    let alphabet :: [Char]
        alphabet = nub (DT.unpack (emptyFilled e)) <> "xyz"

        -- Sometimes ends in part of the delimiter, which the matcher
        -- must hold back and then give back to the filling.
        candidate :: Text -> Gen Text
        candidate d = do
            base <- DT.pack <$> listOf (elements alphabet)
            end <- frequency $ (2, pure "") : [(1, part) | DT.length d > 1]
            pure (base <> end)
          where
            part :: Gen Text
            part = elements (prefixes d)

        fill :: Text -> Gen Text
        fill d = fromMaybe "" <$> candidate d `suchThatMaybe` endsAt d
    fs <- traverse (\(i, d) -> (,) i <$> fill d) (delimiters e)
    let t :: Text
        t = renderWith FilledAsPlugged (\i -> fromMaybe "" (lookup i fs)) e
    pure (e, fs, t)

prop_filledInputNonTrivial :: Property
prop_filledInputNonTrivial = forAll genFilledInput $ \(e, fs, _) ->
    let ds :: [(Text, Text)]
        ds = [(d, f) | (i, f) <- fs, Just d <- [lookup i (delimiters e)]]
     in checkCoverage
            . cover 50 (length fs >= 2) "2+ empty holes"
            . cover 20 (any (\(_, f) -> DT.length f >= 4) ds) "a long filling"
            . cover 20 (any startsInside ds) "a filling holds a delimiter start"
            . cover 10 (any heldBack ds) "a filling ends in part of a delimiter"
            $ property True
  where
    -- The filling holds the delimiter's first character.
    startsInside :: (Text, Text) -> Bool
    startsInside (d, f) = not (DT.null d) && DT.take 1 d `DT.isInfixOf` f

    -- The filling ends with a proper prefix of its delimiter.
    heldBack :: (Text, Text) -> Bool
    heldBack (d, f) = any (`DT.isSuffixOf` f) (prefixes d)

prop_repeatedOracle :: HExp Text Text -> Property
prop_repeatedOracle e =
    checkCoverage
        . cover 10 (not (null r)) "has a repeat"
        $ r === [i | (i : _ : _) <- group (sort (occurrences e))]
  where
    r :: [Natural]
    r = repeatedHoles e

prop_genLinear :: HExp Text Text -> Property
prop_genLinear e = nub os === os .&&. repeatedHoles e === []
  where
    os :: [Natural]
    os = occurrences e

prop_ambiguousMatcher :: HExp Text Text -> Property
prop_ambiguousMatcher e =
    checkCoverage
        . cover 10 (null as) "unambiguous"
        . cover 10 (not (null as)) "ambiguous"
        $ failMsg r === (ambiguousMsg <$> listToMaybe as)
  where
    as :: [Natural]
    as = ambiguousHoles e

    r :: IncResult Text Text
    r = finishIncremental (matchIncremental e (emptyFilled e))

prop_delimitedMatches :: HExp Text Text -> Property
prop_delimitedMatches e =
    checkCoverage
        . cover 10 (length (emptyHoles e) >= 2) "2+ empty holes"
        . cover 10 (not (null (filledHoles e))) "has a filled hole"
        . cover 10 (not (null (pluggedHoles e))) "has a plugged hole"
        $ isLinearDelimited e .&&. done r
  where
    r :: IncResult Text Text
    r = finishIncremental (matchIncremental e (emptyFilled e))

    done :: IncResult Text Text -> Property
    done (IncDone _ "") = property True
    done x = counterexample (show x) False

prop_roundTrip :: Property
prop_roundTrip = forAll genFilledInput $ \(e, fs, t) ->
    forAll (choose (1, max 1 (DT.length t))) $ \n ->
        checkCoverage
            . cover 10 (length fs >= 2) "2+ empty holes"
            . cover 10 (any (not . DT.null . snd) fs) "a non-empty filling"
            $ fillingsOf (map fst fs) (feedAll e (DT.chunksOf n t))
                === Just (map snd fs)

prop_prefixPartial :: Property
prop_prefixPartial = forAll genFilledInput $ \(e, _, t) ->
    if DT.null t
        then property True
        else forAll (choose (0, DT.length t - 1)) $ \k ->
            partial (matchIncrementalWith e Right (DT.take k t))
  where
    partial :: IncResult Text Text -> Property
    partial IncPartial{} = property True
    partial x = counterexample (show x) False

prop_repeatedCompose :: HExp Text Text -> HExp Text Text -> Property
prop_repeatedCompose e1 e2 =
    repeatedHoles (e1 +> e2)
        === sort (nub (repeatedHoles e1 <> repeatedHoles e2 <> shared))
  where
    shared :: [Natural]
    shared = filter (`elem` allHoles e2) (allHoles e1)

test_schemaPlugged :: UnitTest ([Natural], Maybe [Text])
test_schemaPlugged =
    UnitTest
        { test_output =
            ( ambiguousHoles s
            , fillingsOf [1, 3] . finishIncremental $
                matchIncremental s "set reps to 5"
            )
        , test_result = ([], Just ["reps", "5"])
        }
  where
    s :: HExp Text Text
    s = "set " +> empty 1 +> plugged 2 " to " +> empty 3

test_schemaSkip :: UnitTest ([Natural], Maybe [Text])
test_schemaSkip =
    UnitTest
        { test_output =
            ( ambiguousHoles s
            , fillingsOf [1, 4] . finishIncremental $ matchIncremental s "a-b"
            )
        , test_result = ([], Just ["a", "b"])
        }
  where
    s :: HExp Text Text
    s = empty 1 +> filled 2 "" +> plugged 3 "-" +> empty 4

test_schemaMiddle :: UnitTest ([Natural], Bool, Text, Maybe String)
test_schemaMiddle =
    UnitTest
        { test_output =
            ( ambiguousHoles s
            , isLinearDelimited s
            , emptyFilled s
            , failMsg . finishIncremental $ matchIncremental s (emptyFilled s)
            )
        , test_result = ([3], False, "x:y", Just (ambiguousMsg 3))
        }
  where
    s :: HExp Text Text
    s =
        "x"
            +> empty 1
            +> filled 2 ":"
            +> empty 3
            +> filled 4 ""
            +> empty 5
            +> "y"

test_schemaTwo :: UnitTest [Natural]
test_schemaTwo =
    UnitTest
        { test_output = ambiguousHoles s
        , test_result = [1, 3]
        }
  where
    s :: HExp Text Text
    s = empty 1 +> plugged 2 "" +> empty 3 +> empty 4 +> "z"

test_schemaRepeats :: UnitTest ([Natural], Bool)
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

-- | Rebuild an expression with its hole indices renamed.
rename :: (Natural -> Natural) -> HExp Text Text -> HExp Text Text
rename f e = go e
  where
    go :: HExp Text Text -> HExp Text Text
    go (Compose c hs t) = chunk c +> foldMap hole hs +> go t
    go (Chunk c) = chunk c

    hole :: Natural -> HExp Text Text
    hole i = case kindOf e i of
        KEmpty -> empty (f i)
        KFilled t -> filled (f i) t
        KPlugged t -> plugged (f i) t
        KUndef -> mempty

-- | The outcome of a match, without the prefix or the message.
data Outcome = OPartial | ODone Text | OFail Text
    deriving (Eq, Show)

outcome :: IncResult Text Text -> Outcome
outcome IncPartial{} = OPartial
outcome (IncDone _ rest) = ODone rest
outcome (IncFail _ rest _) = OFail rest

-- | The same outcome, and prefixes equal under '=='.
alike :: IncResult Text Text -> IncResult Text Text -> Property
alike r1 r2 =
    counterexample (show (r1, r2)) $
        outcome r1 == outcome r2 && incPrefix r1 == incPrefix r2

prop_matchRespectsEq :: Property
prop_matchRespectsEq = forAll genFilledInput $ \(e, _, t) ->
    forAll (shuffle (allHoles e)) $ \perm ->
        forAll (choose (0, DT.length t)) $ \k ->
            let f :: Natural -> Natural
                f i = fromMaybe i (lookup i (zip (allHoles e) perm))

                e' :: HExp Text Text
                e' = rename f e

                cut :: Text
                cut = DT.take k t

                both :: (HExp Text Text -> IncResult Text Text) -> Property
                both m = alike (m e) (m e')
             in checkCoverage
                    . cover 10 (perm /= allHoles e) "indices renamed"
                    $ e === e'
                        .&&. both (run cut)
                        .&&. both (finishIncremental . run cut)
                        .&&. both (finishIncremental . run t)
  where
    run :: Text -> HExp Text Text -> IncResult Text Text
    run s x = matchIncrementalWith x Right s

test_eqMatchBoundary :: UnitTest (Bool, Maybe String, Maybe [Text])
test_eqMatchBoundary =
    UnitTest
        { test_output =
            ( s1 == s2
            , failMsg . finishIncremental $ matchIncremental s1 "xa"
            , fillingsOf [1] . finishIncremental $ matchIncremental s2 "xa"
            )
        , test_result = (True, Just (ambiguousMsg 1), Just ["x"])
        }
  where
    s1, s2 :: HExp Text Text
    s1 = empty 1 +> empty 2 +> "a"
    s2 = empty 1 +> "a"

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
                , "    { _emptyHolesHP = [1,0]"
                , "    , _filledHolesHP = fromList []"
                , "    , _pluggedHoleHP = fromList []"
                , "    })"
                ]
        }
