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
    genHoleIndex,
    genInjectiveRenaming,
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
import Data.Containers.ListUtils      (nubOrd)
import Data.HoleyExp.HExp
import Data.Maybe                     (catMaybes,
                                       fromMaybe)
import Test.QuickCheck                (Arbitrary (arbitrary),
                                       Gen,
                                       arbitrarySizedNatural,
                                       choose,
                                       elements,
                                       frequency,
                                       listOf,
                                       oneof,
                                       resize,
                                       shuffle,
                                       sized,
                                       suchThat,
                                       suchThatMaybe,
                                       vectorOf)
import Test.QuickCheck.Instances.Text ()
{- FOURMOLU_ENABLE -}

-- | A count for a pool or for the pool texts of a chunk: 1 to 3 three
-- times in four, so that one expression's chunks often share texts, and
-- otherwise up to the size.
genSmallCount :: Gen Int
genSmallCount =
    frequency
        [ (3, choose (1, 3))
        , (1, sized (\size -> choose (1, max 1 size)))
        ]

-- | A few non-empty texts, mostly short. The chunks of one expression are
-- built from them, so that chunks, fillings and delimiters collide and
-- overlap. A text is short three times in four, which makes collisions
-- likely, and of any size otherwise.
genPool :: (Monoid text, Eq text, Arbitrary text) => Gen [text]
genPool = do
    poolSize <- genSmallCount
    catMaybes
        <$> vectorOf
            poolSize
            ( frequency [(3, resize 2 arbitrary), (1, arbitrary)]
                `suchThatMaybe` (/= mempty)
            )

-- | The text of a chunk: empty, pool texts ('genSmallCount' of them), or
-- arbitrary.
genChunkText
    :: forall text. (Monoid text, Arbitrary text) => [text] -> Gen text
genChunkText pool =
    frequency $
        [(1, pure mempty), (1, arbitrary)]
            <> [(2, mconcat <$> (genSmallCount >>= atoms)) | not (null pool)]
  where
    -- The given number of pool texts, each drawn alone.
    atoms :: Int -> Gen [text]
    atoms atomCount = vectorOf atomCount (elements pool)

-- | A filling: short two times in three, so that fillings collide with
-- chunks and delimiters, and of any size otherwise.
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

-- | A large hole index, where a key conversion that wraps, drops bits or
-- loses the order would fail. Half the time it is at most 2 above the top
-- bit ('topBitIndex') or at most 2 below @maxBound@ ('genNearTopBit'),
-- where such a conversion makes two indices collide. Otherwise it is
-- within 2 of a power of two of any exponent the width has, so that every
-- magnitude is reached (now and then a small one), or any index.
genLargeIndex :: Gen HoleIndex
genLargeIndex =
    frequency
        [ (2, genNearTopBit)
        , (1, genNearPowerOfTwo)
        , (1, choose (minBound, maxBound))
        ]
  where
    -- Within 2 of a power of two, at any exponent below the width.
    genNearPowerOfTwo :: Gen HoleIndex
    genNearPowerOfTwo = do
        powerExponent <- choose (0, finiteBitSize topBitIndex - 1)
        offset <- choose (-2, 2 :: Int)
        -- Word arithmetic wraps, so 2^0 - 2 is maxBound: still an index.
        pure (bit powerExponent + fromIntegral offset)

-- | A hole index: half the time 0 to 5, so that indices are often shared,
-- now and then up to the size, and a third of the time large
-- ('genLargeIndex'): near the top bit or @maxBound@, where a key
-- conversion that wraps or drops bits would make two indices collide,
-- near a power of two, or any index.
genHoleIndex :: Gen HoleIndex
genHoleIndex =
    frequency
        [ (6, fromIntegral <$> choose (0 :: Int, 5))
        , (2, fromIntegral <$> sized (\size -> choose (0, size)))
        , (4, genLargeIndex)
        ]

-- | A one-to-one renaming of the indices, as pairs: each index gets a
-- distinct one, drawn from the indices themselves and from fresh ones
-- ('genHoleIndex'), so that a renaming both permutes indices and moves
-- them to new ones. The indices are distinct. O(m log m) for m indices
-- and fresh ones together.
genInjectiveRenaming :: [HoleIndex] -> Gen [(HoleIndex, HoleIndex)]
genInjectiveRenaming indices = do
    freshIndices <- listOf genHoleIndex
    targets <- shuffle (nubOrd (indices <> freshIndices))
    pure (zip indices targets)

-- | The given number of holes, each between two chunks.
genHExpNat
    :: (Monoid text, Eq text, Arbitrary text, Arbitrary filling)
    => [text]
    -> Int
    -> Gen (HExp text filling)
genHExpNat pool 0 = chunk <$> genChunkText pool
genHExpNat pool holeCount = do
    expLaterHoles <- genHExpNat pool $ holeCount - 1
    holeIndex <- genHoleIndex
    holeFilling <- genHoleFilling
    chunkText <- genChunkText pool
    pure $
        chunk chunkText
            <> maybe (empty holeIndex) (filled holeIndex) holeFilling
            <> expLaterHoles

-- | A random expression with empty and filled holes, and no plugged holes.
-- Its chunks come from one pool, so they repeat and overlap, and its hole
-- indices are mostly small ('genHoleIndex'), so they repeat too.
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
-- any empty hole that would otherwise be ambiguous. Its distinct indices
-- are @1 .. n@ renamed one-to-one ('genInjectiveRenaming'), so some stay
-- small and contiguous, and others are 0, sized or near the top bit.
genSchema
    :: forall text filling
     . (HoleFilling text filling, Arbitrary text, Arbitrary filling)
    => Bool
    -> Gen (HExp text filling)
genSchema delimit = do
    pool <- genPool
    holeCount <- sized $ \size -> choose (0, size)
    holeIndices <-
        map snd <$> genInjectiveRenaming [1 .. fromIntegral holeCount]
    chunkText <- genChunkText pool
    (chunk chunkText <>) <$> go pool False holeIndices
  where
    -- The holes at the indices, in order, after the first chunk. The flag:
    -- an empty hole is still waiting for a delimiter.
    go :: [text] -> Bool -> [HoleIndex] -> Gen (HExp text filling)
    go _ _ [] = pure mempty
    go pool waiting (holeIndex : laterIndices) =
        frequency
            [ (2, emptyHole pool waiting holeIndex laterIndices)
            , (1, literalHole pool waiting (filled holeIndex) laterIndices)
            , (1, literalHole pool waiting (plugged holeIndex) laterIndices)
            ]

    -- An empty hole, with a delimiter before it if one is still waiting,
    -- then a chunk and the later holes.
    emptyHole
        :: [text] -> Bool -> HoleIndex -> [HoleIndex] -> Gen (HExp text filling)
    emptyHole pool waiting holeIndex laterIndices = do
        delimiterBefore <-
            if delimit && waiting
                then chunk <$> genChunkText pool `suchThat` (/= mempty)
                else pure mempty
        chunkText <- genChunkText pool
        expLater <- go pool (chunkText == mempty) laterIndices
        pure $ delimiterBefore <> empty holeIndex <> chunk chunkText <> expLater

    -- A filled or plugged hole, made by the given constructor, then a
    -- chunk and the later holes. It ends the wait for a delimiter only if
    -- its filling or the chunk is non-empty.
    literalHole
        :: [text]
        -> Bool
        -> (filling -> HExp text filling)
        -> [HoleIndex]
        -> Gen (HExp text filling)
    literalHole pool waiting holeOf laterIndices = do
        holeFilling <- genFilling
        chunkText <- genChunkText pool
        let
            -- Whether an empty hole still waits for a delimiter after
            -- this hole and its chunk.
            stillWaiting :: Bool
            stillWaiting =
                waiting
                    && fillingToText holeFilling == (mempty :: text)
                    && chunkText == mempty
        expLater <- go pool stillWaiting laterIndices
        pure $ holeOf holeFilling <> chunk chunkText <> expLater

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
            , empty <$> genHoleIndex
            , filled <$> genHoleIndex <*> genFilling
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
