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
import Data.List                  (nub,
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
                                   elements,
                                   forAll,
                                   frequency,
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

-- | A reachable expression, or a view (schema or prefix) the matcher built
-- from one. The flag says which.
genWithViews :: Gen (Bool, HExp Text Text)
genWithViews =
    frequency [(2, (,) False <$> genReachable), (1, (,) True <$> view)]
  where
    view :: Gen (HExp Text Text)
    view = do
        schema <- genReachable
        let rendered :: Text
            rendered = renderWith FilledAsPlugged (const "x") schema
        cutAt <-
            frequency
                [ (1, choose (0, DT.length rendered))
                , (2, choose (DT.length rendered `div` 2, DT.length rendered))
                ]
        finished <- arbitrary
        pickView <- elements [incSchema, incPrefix]
        let result :: IncResult Text Text
            result =
                matchIncrementalWith
                    schema
                    (const textFold)
                    (DT.take cutAt rendered)
        pure . pickView $
            if finished then finishIncremental result else result

-- | Checks that the interesting cases are exercised.
covered :: (HExp Text Text -> Property) -> (Bool, HExp Text Text) -> Property
covered p (fromMatcher, e) =
    checkCoverage
        . cover 5 (hasEmptyRun e) "an empty run in the structure"
        . cover 10 (not (null (pluggedHoles e))) "has a plugged hole"
        . cover 10 fromMatcher "from the matcher"
        $ p e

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
