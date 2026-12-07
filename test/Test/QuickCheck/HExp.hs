{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Wno-orphans #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}

{- |
Module      : HExp
Description : Generation of random holey expressions
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley.eades@gmail.com

Includes a generator for QuickCheck to randomly generate holey expressions to be
used for property-based testing.
-}
module Test.QuickCheck.HExp (
    genHExp,
    genPluggedHExp,
    genSomePluggedHExp,
) where

import Control.Monad (join)
import Data.Functor.Identity (Identity)
import GHC.TypeLits (Natural)
import Test.QuickCheck (
    Arbitrary (arbitrary),
    Gen,
    frequency,
    generate,
    oneof,
    sized,
 )
import Test.QuickCheck.Instances.Natural ()
import Test.QuickCheck.Instances.Text ()

import Data.HoleyExp.HExp
import Data.IntMap (IntMap, keys)
import Data.IntMap qualified as M
import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Text (Text)

genChunk :: (Arbitrary text) => Gen (HExp text filling)
genChunk = chunk <$> arbitrary

genHoleFilling :: (Arbitrary filling) => Gen (Maybe filling)
genHoleFilling = sized $ \n ->
    frequency
        [ (1, pure Nothing)
        , (n, (arbitrary) >>= (pure . Just))
        ]

genHExpNat
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Natural
    -> Gen (HExp text filling)
genHExpNat 0 = genChunk
genHExpNat n = do
    t <- genHExpNat $ n - 1
    h <- arbitrary :: Gen Natural
    f <- genHoleFilling
    c <- genChunk
    pure $ c <> (maybe (empty h) (filled h) f) <> t

genHExp
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genHExp = arbitrary >>= genHExpNat

-- | Optionally commits every filled hole, then plugs each empty hole that
-- the generator gives a filling for.
plugRandomly
    :: forall text filling
     . Bool
    -> Gen (Maybe filling)
    -> HExp text filling
    -> Gen (HExp text filling)
plugRandomly c gf e = do
    fs <- traverse (\i -> (,) i <$> gf) (unfilledHoles e')
    pure . fromMaybe e' $ plugSome e' (\_ i -> join (lookup i fs))
  where
    e' :: HExp text filling
    e' = if c then commitAll e else e

-- | A random expression with every hole plugged.
genPluggedHExp
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genPluggedHExp = genHExp >>= plugRandomly True (Just <$> arbitrary)

-- | A random expression with some holes plugged, some empty and some filled.
genSomePluggedHExp
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genSomePluggedHExp = do
    c <- arbitrary :: Gen Bool
    a <- arbitrary :: Gen Bool
    genHExp >>= plugRandomly c (if a then Just <$> arbitrary else some)
  where
    some :: (Arbitrary filling) => Gen (Maybe filling)
    some = oneof [pure Nothing, Just <$> arbitrary]

instance
    (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Arbitrary (HExp text filling)
    where
    arbitrary :: Gen (HExp text filling)
    arbitrary = genHExp
