{-# OPTIONS_GHC -Wno-orphans #-}

{- |
Module      : HExp
Description : Generation of random holey expressions
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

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
    genLargeIndex,
    genNearTopBit,
    topBit,
    topBitIndex,
) where

{- FOURMOLU_DISABLE -}
import Control.Monad                  (join)
import Data.Bits                      (FiniteBits (finiteBitSize),
                                       bit,
                                       zeroBits)
import Data.HoleyExp.HExp
import Data.Maybe                     (catMaybes,
                                       fromMaybe)
import Test.QuickCheck                (Arbitrary (arbitrary),
                                       Gen,
                                       arbitrarySizedNatural,
                                       choose,
                                       elements,
                                       frequency,
                                       oneof,
                                       resize,
                                       shuffle,
                                       sized,
                                       suchThat,
                                       suchThatMaybe,
                                       vectorOf)
import Test.QuickCheck.Instances.Text ()
{- FOURMOLU_ENABLE -}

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

-- | The value of a fixed-width type whose only set bit is its top bit:
-- @div maxBound 2 + 1@ for an unsigned type and @minBound@ for a signed
-- one, whatever the target's word width. For hole indices it is where a
-- key conversion that wraps or drops bits makes two indices collide.
-- @word@ is the fixed-width type, signed or unsigned.
topBit :: forall word. (FiniteBits word) => word
topBit = bit (finiteBitSize (zeroBits :: word) - 1)

-- | 'topBit' for hole indices.
topBitIndex :: HoleIndex
topBitIndex = topBit

-- | A value at most 2 above 'topBit', or at most 2 below @maxBound@.
-- @word@ is the fixed-width type, signed or unsigned.
genNearTopBit :: (FiniteBits word, Bounded word, Num word) => Gen word
genNearTopBit =
    oneof
        [ (topBit +) . fromIntegral <$> choose (0, 2 :: Int)
        , (maxBound -) . fromIntegral <$> choose (0, 2 :: Int)
        ]

-- | A hole index at most 2 above the top bit ('topBitIndex'), or at most 2
-- below @maxBound@, where a key conversion that wraps or drops bits would
-- make two indices collide.
genLargeIndex :: Gen HoleIndex
genLargeIndex = genNearTopBit

-- | @n@ holes, each between two chunks.
genHExpNat
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => [text]
    -> Int
    -> Gen (HExp text filling)
genHExpNat pool 0 = chunk <$> genChunkText pool
genHExpNat pool n = do
    t <- genHExpNat pool $ n - 1
    holeIndex <- frequency [(9, arbitrarySizedNatural), (1, genLargeIndex)]
    f <- genHoleFilling
    c <- genChunkText pool
    pure $ chunk c <> (maybe (empty holeIndex) (filled holeIndex) f) <> t

-- | A random expression with empty and filled holes, and no plugged holes.
-- Its chunks come from one small pool, so they repeat and overlap, and its
-- hole indices are mostly small, so they repeat too.
genHExp
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genHExp = do
    pool <- genPool
    arbitrarySizedNatural >>= genHExpNat pool

-- | Optionally commits every filled hole, then plugs each empty hole that
-- the generator gives a filling for.
plugRandomly
    :: forall text filling
     . Bool
    -> Gen (Maybe filling)
    -> HExp text filling
    -> Gen (HExp text filling)
plugRandomly commitFirst genPlugFilling expression = do
    fillings <-
        traverse
            (\holeIndex -> (,) holeIndex <$> genPlugFilling)
            (emptyHoles committed)
    pure $
        plugSome committed (\_ holeIndex -> join (lookup holeIndex fillings))
  where
    committed :: HExp text filling
    committed = if commitFirst then commitAll expression else expression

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
    go :: [text] -> Bool -> [HoleIndex] -> Gen (HExp text filling)
    go _ _ [] = pure mempty
    go pool waiting (i : is) =
        frequency
            [ (2, emptyHole pool waiting i is)
            , (1, literalHole pool waiting (filled i) is)
            , (1, literalHole pool waiting (plugged i) is)
            ]

    emptyHole
        :: [text] -> Bool -> HoleIndex -> [HoleIndex] -> Gen (HExp text filling)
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
        -> [HoleIndex]
        -> Gen (HExp text filling)
    literalHole pool waiting mk is = do
        f <- genFilling
        c <- genChunkText pool
        let waiting' :: Bool
            waiting' =
                waiting && fillingToText f == (mempty :: text) && c == mempty
        rest <- go pool waiting' is
        pure $ mk f <> chunk c <> rest

-- | An expression built by any public operation: composition, updating,
-- placing, plugging (one, some or all) and committing holes, and the
-- expression after the first run of a 'Compose'. Now and then, at any size, it
-- is a bare chunk.
genReachable
    :: forall text filling
     . (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Gen (HExp text filling)
genReachable = do
    pool <- genPool
    -- A bare chunk at any size, so that composing it with its neighbours
    -- joins their chunks. Only at the top: inside, it would shrink the
    -- large expressions.
    frequency [(1, chunk <$> genChunkText pool), (7, sized (go pool))]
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
    index :: Gen HoleIndex
    index =
        frequency
            [ (6, fromIntegral <$> choose (0 :: Int, 5))
            , (2, fromIntegral <$> sized (\size -> choose (0, size)))
            , (2, genLargeIndex)
            ]

    -- One operation, at an index the expression has.
    step :: HExp text filling -> Gen (HExp text filling)
    step current = case allHoles current of
        [] -> pure current
        holeIndices -> do
            holeIndex <- elements holeIndices
            frequency
                [ (3, pure (keep (update current holeIndex Nothing)))
                , (1, keep . update current holeIndex . Just <$> arbitrary)
                , (1, keep . place current holeIndex <$> arbitrary)
                , (2, keep . plug current holeIndex <$> arbitrary)
                , (1, pure (keep (commit current holeIndex)))
                , (1, pure (commitAll current))
                , (1, plugSome current . only holeIndex <$> arbitrary)
                , (1, keep . plugAll current . everyHole <$> arbitrary)
                , (1, pure (expAfterFirstRun current))
                ]
      where
        keep :: Maybe (HExp text filling) -> HExp text filling
        keep = fromMaybe current

    only :: HoleIndex -> filling -> [HoleIndex] -> HoleIndex -> Maybe filling
    only i f _ j = if i == j then Just f else Nothing

    everyHole :: filling -> [HoleIndex] -> HoleIndex -> Maybe filling
    everyHole filling _ _ = Just filling

    -- The expression after the first run of a 'Compose', or the expression
    -- itself if it is a chunk.
    expAfterFirstRun :: HExp text filling -> HExp text filling
    expAfterFirstRun (Compose _ _ expAfterRun) = expAfterRun
    expAfterFirstRun expression = expression

instance
    (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => Arbitrary (HExp text filling)
    where
    arbitrary :: Gen (HExp text filling)
    arbitrary = genHExp
