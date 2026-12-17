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
import Test.Helpers               (UnitTest (..),
                                   test_case)
import Test.Hspec
import Test.Hspec.QuickCheck      (prop)
import Test.QuickCheck            (Arbitrary (arbitrary),
                                   Gen,
                                   Property,
                                   checkCoverage,
                                   choose,
                                   cover,
                                   forAll,
                                   frequency,
                                   suchThat,
                                   (.&&.),
                                   (===))
import Test.QuickCheck.HExp       (genReachable)
{- FOURMOLU_ENABLE -}

spec :: Spec
spec = do
    describe "QuickCheck properties:" $ describe "normal form" $ do
        prop "runs are maximal" $
            forAll genWithViews (covered prop_runsMaximal)
        prop "structure and props agree" $
            forAll genWithViews (covered prop_propsAgree)
        prop "no two empty holes are adjacent in the normal form" $
            forAll genWithViews (covered prop_noEmptyRun)
    describe "Unit Tests:" $
        test_case
            "show marks an undefined index, and the parser rejects it"
            test_showUndefined

-- | Which view of a match result.
data ViewKind
    = -- | The schema view, 'incSchema'.
      SchemaView
    | -- | The prefix view, 'incPrefix'.
      PrefixView
    deriving (Eq, Show)

-- | The fold a match reads every hole with.
data FoldChoice
    = -- | 'textFold': reads to the end of input.
      ReadsAll
    | -- | Reads x's, so it ends at the first other character.
      EndsAfterXs
    | -- | 'rejectedFold': rejects every filling.
      Rejects
    deriving (Show)

-- | The fold of a 'FoldChoice'.
foldOf :: FoldChoice -> FillingFold Text
foldOf ReadsAll = textFold
foldOf EndsAfterXs = spanFold "an x" (== 'x')
foldOf Rejects = rejectedFold "takes no filling"

-- | A view of a match, with what it came from.
data MatchedView = MatchedView
    { matchedSchema :: HExp Text Text
    -- ^ The schema matched on.
    , matchedFold :: FoldChoice
    -- ^ The fold every hole is read with.
    , matchedFinished :: Bool
    -- ^ Whether the end of input was signalled.
    , matchedResult :: IncResult Text Text
    -- ^ The result the view is taken from.
    , matchedKind :: ViewKind
    -- ^ Which view of the result.
    }
    deriving (Show)

-- | Where an expression of 'genWithViews' comes from.
data ViewOrigin
    = -- | Built by 'genReachable'.
      Reached
    | -- | A view of a match on a reachable schema.
      Matched MatchedView
    deriving (Show)

-- | A reachable expression, or a view (schema or prefix) the matcher built
-- from one with an empty hole, with where it comes from. The input is the
-- schema rendered with x's for its empty holes, cut short, and every hole is
-- read with one fold: one that reads to the end, one that ends after x's,
-- or one that rejects.
genWithViews :: Gen (ViewOrigin, HExp Text Text)
genWithViews =
    frequency [(1, (,) Reached <$> genReachable), (1, matcherView)]
  where
    -- A view of a match on a reachable schema. The schema has an empty hole,
    -- since only empty holes are read by the folds.
    matcherView :: Gen (ViewOrigin, HExp Text Text)
    matcherView = do
        schema <- genReachable `suchThat` (not . null . emptyHoles)
        let
            -- The input that matches the whole schema.
            rendered :: Text
            rendered = renderWith FilledAsPlugged (const "x") schema
        cutAt <-
            frequency
                [ (1, choose (0, DT.length rendered))
                , (2, choose (DT.length rendered `div` 2, DT.length rendered))
                , (1, pure (DT.length rendered))
                ]
        finished <- arbitrary
        -- The x's fold twice as often, since only it both ends early and
        -- leaves a hole empty while it waits for input.
        foldChoice <-
            frequency
                [(1, pure ReadsAll), (2, pure EndsAfterXs), (1, pure Rejects)]
        -- The prefix view twice as often: the schema view only fills
        -- holes the schema has, while the prefix view is built anew.
        kind <- frequency [(1, pure SchemaView), (2, pure PrefixView)]
        let
            -- The result on the input cut short.
            matched :: IncResult Text Text
            matched =
                matchIncrementalWith
                    schema
                    (const (foldOf foldChoice))
                    (DT.take cutAt rendered)

            -- The result, after the end of input when it is finished.
            result :: IncResult Text Text
            result = if finished then finishIncremental matched else matched

            -- The view of the result of each kind.
            viewOf :: ViewKind -> HExp Text Text
            viewOf SchemaView = incSchema result
            viewOf PrefixView = incPrefix result
        pure
            ( Matched
                MatchedView
                    { matchedSchema = schema
                    , matchedFold = foldChoice
                    , matchedFinished = finished
                    , matchedResult = result
                    , matchedKind = kind
                    }
            , viewOf kind
            )

-- | Checks that the interesting cases are exercised.
covered
    :: (HExp Text Text -> Property) -> (ViewOrigin, HExp Text Text) -> Property
covered property (origin, expression) =
    checkCoverage
        . cover 5 (hasEmptyRun expression) "an empty run in the structure"
        . cover 10 (not (null (pluggedHoles expression))) "has a plugged hole"
        . cover 10 fromMatcher "from the matcher"
        . cover 3 prefixWithEmptyHole "a prefix view with an empty hole"
        . cover 4 foldRejected "a fold rejected a filling"
        . cover 3 foldEndedEarly "a fold ended before the input did"
        $ property expression
  where
    -- The match the expression is a view of, if it is one.
    matchedView :: Maybe MatchedView
    matchedView = case origin of
        Reached -> Nothing
        Matched matched -> Just matched

    -- Whether the expression is a view of a match.
    fromMatcher :: Bool
    fromMatcher = not (null matchedView)

    -- Whether a hole's fold rejected its filling in the match.
    foldRejected :: Bool
    foldRejected = any (rejectedByFold . matchedResult) matchedView

    -- Whether a fold ended before the input did in the match.
    foldEndedEarly :: Bool
    foldEndedEarly = any endedEarly matchedView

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

-- | Whether a fold ended before the input did. Without the end of input, a
-- match goes past an empty hole only once its fold has ended. It has gone
-- past one when its prefix view has the hole filled, and has a hole or text
-- after it.
endedEarly :: MatchedView -> Bool
endedEarly matched =
    not (matchedFinished matched)
        && any wentPast (emptyHoles (matchedSchema matched))
  where
    -- The prefix view of the match.
    prefixView :: HExp Text Text
    prefixView = incPrefix (matchedResult matched)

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

-- | Two empty holes next to each other in one run of the structure.
hasEmptyRun :: HExp Text Text -> Bool
hasEmptyRun e@(I.HExp ie _) = any (pairs . NE.toList) (I.holeRuns ie)
  where
    pairs :: [HoleIndex] -> Bool
    pairs hs = or (zipWith both hs (drop 1 hs))

    both :: HoleIndex -> HoleIndex -> Bool
    both i j = i `elem` emptyHoles e && j `elem` emptyHoles e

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
