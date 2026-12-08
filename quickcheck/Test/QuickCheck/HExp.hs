{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# OPTIONS_GHC -Wno-orphans #-}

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
    genLinear,
    genLinearDelimited,
) where

import Control.Monad (join)
import Data.HoleyExp.HExp
import Data.Maybe (fromMaybe)
import Numeric.Natural (Natural)
import Test.QuickCheck (
    Arbitrary (arbitrary),
    Gen,
    choose,
    frequency,
    oneof,
    shuffle,
    sized,
    suchThat,
 )
import Test.QuickCheck.Instances.Natural ()
import Test.QuickCheck.Instances.Text ()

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

-- | A schema with distinct hole indices, mixing chunks with empty, filled
-- and plugged holes. Empty holes may be ambiguous.
genLinear
    :: (HoleFilling text filling, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genLinear = genSchema False

-- | Like 'genLinear', but every empty hole has a delimiter. Needs a @text@
-- with a non-empty value.
genLinearDelimited
    :: (HoleFilling text filling, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genLinearDelimited = genSchema True

-- | A linear schema. When @delimit@ is set, a non-empty chunk goes before
-- any empty hole that would otherwise be ambiguous.
genSchema
    :: forall text filling
     . (HoleFilling text filling, Arbitrary text, Arbitrary filling)
    => Bool
    -> Gen (HExp text filling)
genSchema delimit = do
    n <- sized $ \s -> choose (0, s)
    is <- shuffle [1 .. fromIntegral n]
    c <- maybeEmpty
    (chunk c <>) <$> go False is
  where
    -- The flag: an empty hole is still waiting for a delimiter.
    go :: Bool -> [Natural] -> Gen (HExp text filling)
    go _ [] = pure mempty
    go waiting (i : is) =
        frequency
            [ (2, emptyHole waiting i is)
            , (1, literalHole waiting (filled i) is)
            , (1, literalHole waiting (plugged i) is)
            ]

    emptyHole :: Bool -> Natural -> [Natural] -> Gen (HExp text filling)
    emptyHole waiting i is = do
        pre <-
            if delimit && waiting
                then chunk <$> arbitrary `suchThat` (/= mempty)
                else pure mempty
        c <- maybeEmpty
        rest <- go (c == mempty) is
        pure $ pre <> empty i <> chunk c <> rest

    literalHole
        :: Bool
        -> (filling -> HExp text filling)
        -> [Natural]
        -> Gen (HExp text filling)
    literalHole waiting mk is = do
        f <- arbitrary
        c <- maybeEmpty
        let waiting' :: Bool
            waiting' =
                waiting && fillingToText f == (mempty :: text) && c == mempty
        rest <- go waiting' is
        pure $ mk f <> chunk c <> rest

    plugged :: Natural -> filling -> HExp text filling
    plugged i f = fromMaybe (filled i f) (commit (filled i f) i)

    maybeEmpty :: Gen text
    maybeEmpty = frequency [(1, pure mempty), (3, arbitrary)]

instance
    (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Arbitrary (HExp text filling)
    where
    arbitrary :: Gen (HExp text filling)
    arbitrary = genHExp
