{- |
Module      : NatKey
Description : The Int key of a Word, shared by NatMap and NatSet
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

`Data.NatMap` and `Data.NatSet` store `Word`s as the `Int` keys of
`Data.IntMap` and `Data.IntSet`. Both must use the same conversion, so it
lives here.
-}
module Data.NatKey (
    wordToKey,
    keyToWord,
) where

{- FOURMOLU_DISABLE -}
import Data.Bits (xor)
{- FOURMOLU_ENABLE -}

-- | The key of a `Word`: a bijection that keeps the order, so that the
-- ascending key order is the order of the `Word`s. A plain `fromIntegral`
-- is a bijection too, but puts the `Word`s with the top bit set first, as
-- negative keys.
wordToKey :: Word -> Int
wordToKey word = fromIntegral word `xor` minBound

-- | The `Word` of a key; the inverse of 'wordToKey'.
keyToWord :: Int -> Word
keyToWord key = fromIntegral (key `xor` minBound)
