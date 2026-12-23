{- |
Module      : SpecHook
Description : The hook hspec-discover wraps around every spec
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

The hook hspec-discover wraps around every spec of the suite: each
QuickCheck property runs at least 'minimumTests' tests.
-}
module SpecHook (hook) where

{- FOURMOLU_DISABLE -}
import Test.Hspec            (Spec)
import Test.Hspec.QuickCheck (modifyMaxSuccess)
{- FOURMOLU_ENABLE -}

-- | The fewest tests each property runs: ten times QuickCheck's default
-- of 100. A property with 'Test.QuickCheck.checkCoverage' runs on past it
-- until its coverage is settled.
minimumTests :: Int
minimumTests = 1000

-- | Raises every property's test count to at least 'minimumTests'.
-- @--qc-max-success@ can raise the count further, never lower it, so that
-- no run checks fewer cases than the suite's floor.
hook :: Spec -> Spec
hook = modifyMaxSuccess (max minimumTests)
