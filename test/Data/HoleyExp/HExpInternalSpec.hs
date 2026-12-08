{- |
Module      : HExpInternalSpec
Description : Testing spec for the holey expressions API
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley.eades@gmail.com

Various properties of the holey-expressions API.
-}
module Data.HoleyExp.HExpInternalSpec (spec) where

import Data.HoleyExp.Text
import Data.List (nub)
import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Text qualified as DT
import Numeric.Natural (Natural)
import Test.QuickCheck.HExp (genHExp, genPluggedHExp, genSomePluggedHExp)

import Test.Helpers (
    UnitTest (..),
    parseTest,
    test_case,
 )
import Test.Hspec
import Test.Hspec.QuickCheck (prop)
import Test.QuickCheck (
    Arbitrary (arbitrary),
    Gen,
    Property,
    Testable (property),
    checkCoverage,
    choose,
    conjoin,
    cover,
    forAll,
    (.&&.),
    (===),
 )

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ do
        describe "composition" $ do
            prop "associativity" $
                prop_associativeCompose
            prop "identity" $
                prop_identityCompose
        describe "render" $ do
            prop "agrees with show when every hole is plugged" $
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
        describe "equality" $ do
            prop "filling then emptying a hole changes nothing" $
                forAll genHExp prop_updateRoundTrip
        describe "decompose" $ do
            prop "the rest keeps the kinds of its holes" $
                forAll genSomePluggedHExp prop_decomposeKinds
        describe "incremental matching" $ do
            prop "each index has one kind along the way" $
                forAll genHExp prop_matchKindsDisjoint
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
    agrees m = (toText <$> render m e) === Just (DT.pack (show e))

-- | Checks that both outcomes of 'render' are exercised.
coverRender :: Maybe Text -> Bool -> Property
coverRender r p =
    checkCoverage
        . cover 5 (isJust r) "renders"
        . cover 5 (isNothing r) "does not render"
        $ isJust r === p

prop_renderFilledAsHole :: HExp Text Text -> Property
prop_renderFilledAsHole e =
    coverRender (render FilledAsHole e) $
        null (unfilledHoles e) && null (filledHoles e)

prop_renderFilledAsPlugged :: HExp Text Text -> Property
prop_renderFilledAsPlugged e =
    coverRender (render FilledAsPlugged e) $
        null (unfilledHoles e)

-- | Where 'render' gives text, 'renderWith' gives the same text.
prop_renderWithAgrees :: FilledAs -> HExp Text Text -> Text -> Property
prop_renderWithAgrees m e x =
    checkCoverage
        . cover 5 (isJust r) "renders"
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
    | i `elem` unfilledHoles e = KEmpty
    | Just f <- fillingInHole e i = KFilled f
    | Just f <- holePlug e i = KPlugged f
    | otherwise = KUndef

-- | Every hole index an expression uses.
indices :: HExp Text Text -> [Natural]
indices e = unfilledHoles e <> filledHoles e <> pluggedHoles e

-- | Runs a property over two expressions that often share an index.
forAllPairs :: (HExp Text Text -> HExp Text Text -> Property) -> Property
forAllPairs p =
    forAll genSomePluggedHExp $ \e1 ->
        forAll genSomePluggedHExp $ \e2 ->
            checkCoverage
                . cover 10 (any (`elem` indices e1) (indices e2)) "shared"
                $ p e1 e2

prop_kindsDisjoint :: HExp Text Text -> HExp Text Text -> Property
prop_kindsDisjoint e1 e2 =
    disjointKinds e1 .&&. disjointKinds e2 .&&. disjointKinds (e1 +> e2)

prop_rightWins :: HExp Text Text -> HExp Text Text -> Property
prop_rightWins e1 e2 =
    conjoin [kindOf (e1 +> e2) i === kindOf e2 i | i <- indices e2]

prop_leftSurvives :: HExp Text Text -> HExp Text Text -> Property
prop_leftSurvives e1 e2 =
    conjoin
        [ kindOf (e1 +> e2) i === kindOf e1 i
        | i <- indices e1
        , i `notElem` indices e2
        ]

-- | The holes of index 1: empty indices, filled indices, and its filling.
holeView :: HExp Text Text -> ([Natural], [Natural], Maybe Text)
holeView e = (unfilledHoles e, filledHoles e, fillingInHole e 1)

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
disjointKinds e = nub (indices e) === indices e

prop_updateRoundTrip :: HExp Text Text -> Property
prop_updateRoundTrip e =
    forAll arbitrary $ \f ->
        checkCoverage
            . cover 10 (not (null (unfilledHoles e))) "has empty holes"
            $ conjoin
                [ (update e i (Just f) >>= \e' -> update e' i Nothing)
                    === Just e
                | i <- unfilledHoles e
                ]

prop_decomposeKinds :: HExp Text Text -> Property
prop_decomposeKinds e = case e of
    Compose _ _ t -> conjoin [kindOf t i === kindOf e i | i <- indices t]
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
        fs <- traverse (\i -> (,) i <$> arbitrary) (unfilledHoles e)
        let plugged :: Maybe (HExp Text Text)
            plugged = plugAll (commitAll e) (\_ i -> lookup i fs)
        pure $ fromMaybe "" (plugged >>= render FilledAsPlugged)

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
        { test_output = (unfilledHoles e, filledHoles e)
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

testParseHExp :: Parser (HExp Text Text)
testParseHExp = hExpParser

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
