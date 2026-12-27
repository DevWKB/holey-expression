{- |
Module      : NormalFormSpec
Description : Soundness of the normal form of holey expressions
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

The normal form of every expression has no run of empty holes. This rests
on an invariant of the internal structure, so this spec, unlike the
others, reads the internals.
-}
module Data.HoleyExp.NormalFormSpec (spec) where

{- FOURMOLU_DISABLE -}
import Data.Either                (isLeft)
import Data.HoleyExp.HExpInternal qualified as I
import Data.HoleyExp.Text
import Data.List                  (isPrefixOf,
                                   nub,
                                   sort)
import Data.List.NonEmpty         qualified as NE
import Data.Text                  qualified as DT
import Test.Helpers               (MatchInputSource (InputAnyText),
                                   MatchRun (..),
                                   MatchedView (..),
                                   UnitTest (..),
                                   ViewKind (..),
                                   ViewOrigin,
                                   genWithViews,
                                   hasEmptyRun,
                                   hasPluggedHole,
                                   matchRunResult,
                                   matchedViewOf,
                                   runHasRandomFold,
                                   shrinkWithViews,
                                   test_case,
                                   viewMatchFolds,
                                   viewOriginTables)
import Test.Hspec
import Test.Hspec.QuickCheck      (prop)
import Test.QuickCheck            (Property,
                                   cover,
                                   forAllShrinkShow,
                                   (.&&.),
                                   (===))
import Test.QuickCheckHelpers     (checkOn,
                                   covering,
                                   inThreeOrMorePieces,
                                   inUnequalPieces,
                                   showWithTables,
                                   withAnEmptyPiece)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ describe "normal form" $ do
        prop "runs are maximal" $
            forAllViews prop_runsMaximal
        prop "structure and props agree" $
            forAllViews prop_propsAgree
        prop "no two empty holes are adjacent in the normal form" $
            forAllViews prop_noEmptyRun
        prop "normalize keeps the invariants" $
            forAllViews prop_normalizeInvariants
    describe "Unit Tests:" $ do
        test_case
            "show marks an undefined index, and the parser rejects it"
            test_showUndefined
        test_case
            "right identity needs maximal runs"
            test_rightIdentityNeedsMaximalRuns

-- | A claim about every expression 'genWithViews' draws, with the checks of
-- 'covered'. A failing case is shrunk, and shown with the table of its
-- match's folds.
forAllViews :: (HExp Text Text -> Property) -> Property
forAllViews claim =
    forAllShrinkShow
        genWithViews
        shrinkWithViews
        (showWithTables (viewOriginTables . fst))
        (covered claim)

-- | Checks that the interesting cases are exercised.
covered
    :: (HExp Text Text -> Property) -> (ViewOrigin, HExp Text Text) -> Property
covered property (origin, expression) =
    covering
        [ checkOn viewPieces (inThreeOrMorePieces 21)
        , checkOn viewPieces (inUnequalPieces 20)
        , checkOn viewPieces (withAnEmptyPiece 19)
        ]
        (origin, expression)
        . cover 5 (hasEmptyRun expression) "an empty run in the structure"
        . cover 10 (hasPluggedHole expression) "has a plugged hole"
        . cover 10 fromMatcher "from the matcher"
        . cover 3 prefixWithEmptyHole "a prefix view with an empty hole"
        . cover 4 foldRejected "a fold rejected a filling"
        . cover 3 foldEndedEarly "a fold ended before the input did"
        . cover 4 ambiguousSchema "a matched schema with an ambiguous hole"
        . cover 10 (runHas runHasRandomFold) "an empty hole has a random fold"
        . cover
            6
            (runHas ((== InputAnyText) . runInputSource))
            "the input is any text"
        $ property expression
  where
    -- The match the expression is a view of, if it is one.
    matchedView :: Maybe MatchedView
    matchedView = matchedViewOf origin

    -- The pieces of the match a case is a view of, as the one split the
    -- shared checks look at; none for a reachable expression.
    viewPieces :: (ViewOrigin, HExp Text Text) -> [[Text]]
    viewPieces =
        maybe [] (\viewOfMatch -> [runPieces (matchedRun viewOfMatch)])
            . matchedViewOf
            . fst

    -- Whether the expression is a view of a match that has the property.
    runHas :: (MatchRun -> Bool) -> Bool
    runHas runProperty = any (runProperty . matchedRun) matchedView

    -- Whether the expression is a view of a match.
    fromMatcher :: Bool
    fromMatcher = not (null matchedView)

    -- Whether a hole's fold rejected its filling in the match.
    foldRejected :: Bool
    foldRejected = any (rejectedByFold . matchedResult) matchedView

    -- Whether a fold ended before the input did in the match.
    foldEndedEarly :: Bool
    foldEndedEarly = any endedEarly matchedView

    -- Whether the expression is a view of a match on a schema with an
    -- ambiguous hole.
    ambiguousSchema :: Bool
    ambiguousSchema = runHas (not . null . ambiguousHoles . expRunSchema)

    -- Whether the expression is a prefix view with an empty hole, which
    -- only a hole whose fold has no filling yet puts there.
    prefixWithEmptyHole :: Bool
    prefixWithEmptyHole =
        any ((== PrefixView) . matchedKind) matchedView
            && not (null (emptyHoles expression))

-- | Whether a hole's fold rejected its filling: the failure message names
-- the hole.
rejectedByFold :: IncResult Text Text -> Bool
rejectedByFold (IncFail _ _ _ message) = "hole " `isPrefixOf` message
rejectedByFold _ = False

-- | Whether a fold ended before the input did. The input ends at the first
-- empty piece, or after the last piece when the run is finished, so the
-- match is taken again on the pieces before the first empty one, without
-- the finish. Without the end of input, a match goes past an empty hole
-- only once its fold has ended. It has gone past one when its prefix view
-- has the hole filled, and has a hole or text after it.
endedEarly :: MatchedView -> Bool
endedEarly MatchedView{matchedRun = run} =
    any wentPast (emptyHoles expSchema)
  where
    -- The schema matched.
    expSchema :: HExp Text Text
    expSchema = expRunSchema run

    -- The match, cut at its first empty piece and not finished.
    runBeforeEnd :: MatchRun
    runBeforeEnd =
        run
            { runPieces = takeWhile (not . DT.null) (runPieces run)
            , runFinished = False
            }

    -- The prefix view of the match before the end of input.
    prefixView :: HExp Text Text
    prefixView =
        incPrefix (matchRunResult (viewMatchFolds expSchema) runBeforeEnd)

    -- Whether the match went past the empty hole.
    wentPast :: HoleIndex -> Bool
    wentPast hole =
        hole `elem` filledHoles prefixView && goesOnAfter hole prefixView

-- | Whether an expression has a hole, or text that isn't empty, after the
-- last occurrence of a hole.
goesOnAfter :: HoleIndex -> HExp Text Text -> Bool
goesOnAfter hole (I.HExp structure _) =
    any (either (not . DT.null) (const True)) afterHole
  where
    -- The chunks and holes of the structure, in order.
    pieces :: I.IHExp Text -> [Either Text HoleIndex]
    pieces (I.IChunk chunkText) = [Left chunkText]
    pieces (I.ICompose prefix holeRun rest) =
        Left prefix : map Right (NE.toList holeRun) <> pieces rest

    -- The pieces after the last occurrence of the hole.
    afterHole :: [Either Text HoleIndex]
    afterHole =
        reverse (takeWhile (/= Right hole) (reverse (pieces structure)))

prop_runsMaximal :: HExp Text Text -> Property
prop_runsMaximal (I.HExp ie _) = case ie of
    I.ICompose _ _ r -> later r === True
    I.IChunk _ -> later ie === True
  where
    later :: I.IHExp Text -> Bool
    later (I.IChunk _) = True
    later (I.ICompose p _ r) = not (DT.null p) && later r

prop_propsAgree :: HExp Text Text -> Property
prop_propsAgree e@(I.HExp ie _) =
    sort (nub structure) === sort props .&&. all defined structure === True
  where
    structure, props :: [HoleIndex]
    structure = I.holeIndices ie
    props = allHoles e

    defined :: HoleIndex -> Bool
    defined i = length (filter (== i) props) == 1

-- | 'normalize' keeps the structure's invariants: runs stay maximal, and
-- the structure and the props still agree, so no index it drops is left
-- in the props.
prop_normalizeInvariants :: HExp Text Text -> Property
prop_normalizeInvariants expression =
    prop_runsMaximal expNormalized .&&. prop_propsAgree expNormalized
  where
    -- The expression, normalized.
    expNormalized :: HExp Text Text
    expNormalized = normalize expression

-- | A token of a flattened normal form. Empty chunks are dropped.
data Tok = TEmpty | TSep | TUndef
    deriving (Eq, Show)

tokens :: I.NExp Text Text -> [Tok]
tokens (I.NChunk c) = [TSep | not (DT.null c)]
tokens (I.NCompose p hs r) =
    [TSep | not (DT.null p)] <> map tok hs <> tokens r
  where
    tok :: I.NHole Text -> Tok
    tok (I.NEmpty _) = TEmpty
    tok (I.NFilled _ _) = TSep
    tok (I.NPlugged _ _) = TSep
    tok (I.NUndef _) = TUndef

prop_noEmptyRun :: HExp Text Text -> Property
prop_noEmptyRun e =
    notElem TUndef ts === True
        .&&. or (zipWith adjacent ts (drop 1 ts)) === False
  where
    ts :: [Tok]
    ts = tokens (I.normalForm e)

    adjacent :: Tok -> Tok -> Bool
    adjacent a b = a == TEmpty && b == TEmpty

-- | An expression whose index 7 the props don't define, which only the
-- internal constructor can build.
brokenExpression :: HExp Text Text
brokenExpression =
    I.HExp (I.ICompose "a" (7 NE.:| []) (I.IChunk "b")) I.emptyHoleProps

-- | 'show' marks the undefined index, and 'parseHExp' rejects the mark.
test_showUndefined :: UnitTest (String, Bool)
test_showUndefined =
    UnitTest
        { test_output = (shownText, isLeft parsedBack)
        , test_result = ("a$7?b", True)
        }
  where
    -- The broken expression in the syntax.
    shownText :: String
    shownText = show brokenExpression

    -- The shown text, read back by the parser.
    parsedBack :: Either Text (HExp Text Text)
    parsedBack = parseHExp (DT.pack shownText)

-- | An expression with filled holes 1 and 2 in two runs that are not
-- maximal, since the second prefix is empty. Only the internal
-- constructor can build it.
nonMaximalExpression :: HExp Text Text
nonMaximalExpression =
    I.HExp (I.ICompose "a" (1 NE.:| []) secondRun) twoFilledProps
  where
    -- The run of hole 2, after an empty prefix, and the last chunk.
    secondRun :: I.IHExp Text
    secondRun = I.ICompose "" (2 NE.:| []) (I.IChunk "b")

    -- The props of filled holes 1 and 2.
    twoFilledProps :: I.HoleProps Text
    twoFilledProps = case twoFilledHoles of
        I.HExp _ hprops -> hprops

    -- Filled holes 1 and 2, composed with the public API.
    twoFilledHoles :: HExp Text Text
    twoFilledHoles = filled 1 "x" +> filled 2 "y"

-- | 'mempty' is a right unit of composition only for maximal runs:
-- composing it with an expression whose runs are not maximal joins them.
test_rightIdentityNeedsMaximalRuns :: UnitTest (Bool, Bool)
test_rightIdentityNeedsMaximalRuns =
    UnitTest
        { test_output =
            ( composedWithUnit == nonMaximalExpression
            , composedWithUnit == joinedRuns
            )
        , test_result = (False, True)
        }
  where
    -- The expression composed with 'mempty' on the right.
    composedWithUnit :: HExp Text Text
    composedWithUnit = nonMaximalExpression +> mempty

    -- The same holes in one run, as the public API builds them.
    joinedRuns :: HExp Text Text
    joinedRuns = chunk "a" +> filled 1 "x" +> filled 2 "y" +> chunk "b"
