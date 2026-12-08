{- |
Module      : QuickCheckHelpers
Description : General QuickCheck helpers for the specs
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley.eades@gmail.com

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
) where

{- FOURMOLU_DISABLE -}
import Test.QuickCheck (Gen,
                        Property,
                        Testable (property),
                        checkCoverage,
                        cover,
                        elements,
                        forAll,
                        frequency,
                        listOf,
                        sublistOf)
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
