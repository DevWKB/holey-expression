{- |
Module      : NatMap
Description : Map with Word keys
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

This is a simple wrapper around `Data.IntMap.Lazy.IntMap` whose keys are
`Word`s. Each `Word` is its own key, and the keys keep the order of the
`Word`s.
-}
module Data.NatMap (
    -- * Map type
    NatMap,

    -- * Construction
    empty,
    singleton,

    -- ** From unordered lists
    fromList,

    -- * Insertion
    insert,

    -- * Deletion and updating
    delete,

    -- * Query

    -- ** Lookup
    (!?),
    (!),
    member,

    -- ** Size
    null,
    size,

    -- * Combine

    -- ** Union
    union,

    -- * Traversal

    -- ** Map
    Data.NatMap.map,

    -- ** Filter
    filterKeys,

    -- * Conversion
    keys,

    -- * Comparison
    subset,
    diff,
    foldrWithKey,
) where

import Data.Bits (xor)
import Data.IntMap.Lazy (IntMap)
import Data.IntMap.Lazy qualified as M
import Prelude hiding (filter, null)

-- | A map of `Word`s to values @f@.
type NatMap f = IntMap f

-- | The key of a `Word`: a bijection that keeps the order, so that the
-- map's ascending key order is the order of the `Word`s. A plain
-- `fromIntegral` is a bijection too, but puts the `Word`s from 2^63 up
-- first, as negative keys.
wordToKey :: Word -> Int
wordToKey word = fromIntegral word `xor` minBound

-- | The `Word` of a key; the inverse of 'wordToKey'.
keyToWord :: Int -> Word
keyToWord key = fromIntegral (key `xor` minBound)

-- | Insert a new key/value pair in the map. If the key is already present in
-- the map, the associated value is replaced with the supplied value. See
-- `Data.IntMap.Lazy.insert`.
insert :: Word -> value -> NatMap value -> NatMap value
insert (wordToKey -> key) = M.insert key

-- | Find the value at a key. Returns Nothing when the element can not be found.
-- See `(Data.IntMap.Lazy.!?)`.
(!?) :: NatMap value -> Word -> Maybe value
natMap !? (wordToKey -> key) = natMap M.!? key

-- | Find the value at a key. Calls error when the element can not be found. See
-- `(Data.IntMap.Lazy.!)`.
(!) :: NatMap value -> Word -> value
natMap ! (wordToKey -> key) = natMap M.! key

-- | Is the key in the map? See `Data.IntMap.Lazy.member`.
member :: Word -> NatMap value -> Bool
member (wordToKey -> key) = M.member key

-- | The empty map.
-- See `Data.IntMap.Lazy.empty`.
empty :: NatMap f
empty = M.empty

-- | Is the map empty?
-- See `Data.IntMap.Lazy.null`.
null :: NatMap f -> Bool
null = M.null

-- | A map of one element. See `Data.IntMap.Lazy.singleton`.
singleton :: Word -> value -> NatMap value
singleton (wordToKey -> key) = M.singleton key

-- | Delete a key and its value from the map. When the key is not a member of
-- the map, the original map is returned. See `Data.IntMap.Lazy.delete`.
delete :: Word -> NatMap value -> NatMap value
delete (wordToKey -> key) = M.delete key

-- | Return all keys of the map in ascending order.
keys :: NatMap value -> [Word]
keys = M.foldrWithKey (\key _ later -> keyToWord key : later) []

-- | Create a map from a list of key/value pairs.
fromList :: [(Word, value)] -> NatMap value
fromList = M.fromList . Prelude.map (\(word, value) -> (wordToKey word, value))

-- | The (left-biased) union of two maps. It prefers the first map when
-- duplicate keys are encountered.
-- See `Data.IntMap.Lazy.union`.
union :: NatMap a -> NatMap a -> NatMap a
union = M.union

-- | Map a function over all values in the map.
map :: (f1 -> f2) -> NatMap f1 -> NatMap f2
map = M.map

-- |  Fold the keys and values in the map using the given right-associative
--  binary operator.
foldrWithKey
    :: (Word -> value -> result -> result) -> result -> NatMap value -> result
foldrWithKey combine = M.foldrWithKey (\key -> combine (keyToWord key))

-- | The entries whose key satisfies the predicate.
-- See `Data.IntMap.Lazy.filterWithKey`.
filterKeys :: (Word -> Bool) -> NatMap value -> NatMap value
filterKeys keep = M.filterWithKey (\key _ -> keep (keyToWord key))

-- | Number of elements in the map.
-- See `Data.IntMap.Lazy.size`.
size :: NatMap f -> Int
size = M.size

-- | @subset xs ys@ is @True@ when every element of @xs@ is in @ys@.
-- Time complexity: \( \mathcal{O}(n \cdot m) \)
subset :: (Foldable t1, Foldable t2, Eq a) => t1 a -> t2 a -> Bool
subset xs ys = all (`elem` ys) xs

-- | @diff xs ys@ is the elements of @xs@ that are not in @ys@, in the order
-- of @xs@.
-- Time complexity: \( \mathcal{O}(n \cdot m) \)
diff :: (Applicative t, Foldable t, Monoid (t a), Eq a) => t a -> t a -> t a
diff xs ys = filter (`notElem` ys) xs

-- | The elements that satisfy the predicate, in their original order.
filter :: (Applicative t, Foldable t, Monoid (t a)) => (a -> Bool) -> t a -> t a
filter p = foldr (\r acc -> if p r then pure r <> acc else acc) mempty
