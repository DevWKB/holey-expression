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
    genReachable,
) where

import Control.Monad (join)
import Data.HoleyExp.HExp
import Data.Maybe (catMaybes, fromMaybe)
import Numeric.Natural (Natural)
import Test.QuickCheck (
    Arbitrary (arbitrary),
    Gen,
    choose,
    elements,
    frequency,
    oneof,
    resize,
    shuffle,
    sized,
    suchThat,
    suchThatMaybe,
    vectorOf,
 )
import Test.QuickCheck.Instances.Natural ()
import Test.QuickCheck.Instances.Text ()

-- | A few short, non-empty texts. The chunks of one expression are built
-- from them, so that chunks, fillings and delimiters collide and overlap.
genPool :: (Monoid text, Eq text, Arbitrary text) => Gen [text]
genPool = do
    k <- choose (1, 3)
    catMaybes <$> vectorOf k (resize 2 arbitrary `suchThatMaybe` (/= mempty))

-- | The text of a chunk: empty, one to three pool texts, or arbitrary.
genChunkText
    :: forall text. (Monoid text, Arbitrary text) => [text] -> Gen text
genChunkText pool =
    frequency $
        [(1, pure mempty), (1, arbitrary)]
            <> [(2, mconcat <$> (choose (1, 3) >>= atoms)) | not (null pool)]
  where
    atoms :: Int -> Gen [text]
    atoms k = vectorOf k (elements pool)

-- | A filling, often short.
genFilling :: (Arbitrary filling) => Gen filling
genFilling = frequency [(2, resize 3 arbitrary), (1, arbitrary)]

-- | An empty hole ('Nothing') a third of the time, whatever the size.
genHoleFilling :: (Arbitrary filling) => Gen (Maybe filling)
genHoleFilling = frequency [(1, pure Nothing), (2, Just <$> genFilling)]

genHExpNat
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => [text]
    -> Natural
    -> Gen (HExp text filling)
genHExpNat pool 0 = chunk <$> genChunkText pool
genHExpNat pool n = do
    t <- genHExpNat pool $ n - 1
    h <- arbitrary :: Gen Natural
    f <- genHoleFilling
    c <- genChunkText pool
    pure $ chunk c <> (maybe (empty h) (filled h) f) <> t

genHExp
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genHExp = do
    pool <- genPool
    arbitrary >>= genHExpNat pool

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
    pool <- genPool
    n <- sized $ \s -> choose (0, s)
    is <- shuffle [1 .. fromIntegral n]
    c <- genChunkText pool
    (chunk c <>) <$> go pool False is
  where
    -- The flag: an empty hole is still waiting for a delimiter.
    go :: [text] -> Bool -> [Natural] -> Gen (HExp text filling)
    go _ _ [] = pure mempty
    go pool waiting (i : is) =
        frequency
            [ (2, emptyHole pool waiting i is)
            , (1, literalHole pool waiting (filled i) is)
            , (1, literalHole pool waiting (plugged i) is)
            ]

    emptyHole
        :: [text] -> Bool -> Natural -> [Natural] -> Gen (HExp text filling)
    emptyHole pool waiting i is = do
        pre <-
            if delimit && waiting
                then chunk <$> genChunkText pool `suchThat` (/= mempty)
                else pure mempty
        c <- genChunkText pool
        rest <- go pool (c == mempty) is
        pure $ pre <> empty i <> chunk c <> rest

    literalHole
        :: [text]
        -> Bool
        -> (filling -> HExp text filling)
        -> [Natural]
        -> Gen (HExp text filling)
    literalHole pool waiting mk is = do
        f <- genFilling
        c <- genChunkText pool
        let waiting' :: Bool
            waiting' =
                waiting && fillingToText f == (mempty :: text) && c == mempty
        rest <- go pool waiting' is
        pure $ mk f <> chunk c <> rest

    plugged :: Natural -> filling -> HExp text filling
    plugged i f = fromMaybe (filled i f) (commit (filled i f) i)

-- | An expression built by any public operation: composition, updating,
-- placing, plugging and committing holes, and the rest of a 'Compose'.
genReachable
    :: forall text filling
     . (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genReachable = do
    pool <- genPool
    sized (go pool)
  where
    go :: [text] -> Int -> Gen (HExp text filling)
    go pool n
        | n <= 1 = leaf pool
        | otherwise =
            frequency
                [ (if n > 8 then 0 else 1, leaf pool)
                , (4, (+>) <$> sub <*> sub)
                , (3, sub >>= step)
                ]
      where
        sub :: Gen (HExp text filling)
        sub = go pool (n `div` 2)

    leaf :: [text] -> Gen (HExp text filling)
    leaf pool =
        oneof
            [ chunk <$> genChunkText pool
            , empty <$> index
            , filled <$> index <*> genFilling
            ]

    -- Mostly small, so that indices are often shared.
    index :: Gen Natural
    index =
        fromIntegral
            <$> frequency
                [(3, choose (0 :: Int, 5)), (1, sized (\s -> choose (0, s)))]

    -- One operation, at an index the expression has.
    step :: HExp text filling -> Gen (HExp text filling)
    step e = case unfilledHoles e <> filledHoles e <> pluggedHoles e of
        [] -> pure e
        is -> do
            i <- elements is
            frequency
                [ (3, pure (keep (update e i Nothing)))
                , (1, keep . update e i . Just <$> arbitrary)
                , (1, keep . place e i <$> arbitrary)
                , (2, keep . plug e i <$> arbitrary)
                , (1, pure (keep (commit e i)))
                , (1, pure (commitAll e))
                , (1, keep . plugSome e . only i <$> arbitrary)
                , (1, pure (rest e))
                ]
      where
        keep :: Maybe (HExp text filling) -> HExp text filling
        keep = fromMaybe e

    only :: Natural -> filling -> [Natural] -> Natural -> Maybe filling
    only i f _ j = if i == j then Just f else Nothing

    rest :: HExp text filling -> HExp text filling
    rest (Compose _ _ t) = t
    rest e = e

instance
    (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Arbitrary (HExp text filling)
    where
    arbitrary :: Gen (HExp text filling)
    arbitrary = genHExp
