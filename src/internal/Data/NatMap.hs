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

{- FOURMOLU_DISABLE -}
import Data.IntMap.Lazy (IntMap)
import Data.IntMap.Lazy qualified as M
import Data.NatKey      (keyToWord,
                         wordToKey)
import Prelude          hiding (filter, null)
{- FOURMOLU_ENABLE -}

-- | A map of `Word`s to values of type @value@.
newtype NatMap value = MkNatMap (IntMap value)
    deriving (Eq)

-- | Shows the `Word` keys, as `Data.Map` does: @fromList [(0,"a")]@.
instance (Show value) => Show (NatMap value) where
    showsPrec :: Int -> NatMap value -> ShowS
    showsPrec precedence natMap =
        showParen (precedence > 10) $
            showString "fromList " . shows (foldrWithKey entry [] natMap)
      where
        entry :: Word -> value -> [(Word, value)] -> [(Word, value)]
        entry key value later = (key, value) : later

instance Functor NatMap where
    fmap :: (value1 -> value2) -> NatMap value1 -> NatMap value2
    fmap = Data.NatMap.map

-- | Insert a new key/value pair in the map. If the key is already present in
-- the map, the associated value is replaced with the supplied value. See
-- `Data.IntMap.Lazy.insert`.
insert :: Word -> value -> NatMap value -> NatMap value
insert (wordToKey -> key) value (MkNatMap entries) =
    MkNatMap (M.insert key value entries)

-- | Find the value at a key. Returns Nothing when the element can not be found.
-- See `(Data.IntMap.Lazy.!?)`.
(!?) :: NatMap value -> Word -> Maybe value
MkNatMap entries !? (wordToKey -> key) = entries M.!? key

-- | Find the value at a key. Calls error when the element can not be found. See
-- `(Data.IntMap.Lazy.!)`.
(!) :: NatMap value -> Word -> value
MkNatMap entries ! (wordToKey -> key) = entries M.! key

-- | Is the key in the map? See `Data.IntMap.Lazy.member`.
member :: Word -> NatMap value -> Bool
member (wordToKey -> key) (MkNatMap entries) = M.member key entries

-- | The empty map.
-- See `Data.IntMap.Lazy.empty`.
empty :: NatMap value
empty = MkNatMap M.empty

-- | Is the map empty?
-- See `Data.IntMap.Lazy.null`.
null :: NatMap value -> Bool
null (MkNatMap entries) = M.null entries

-- | A map of one element. See `Data.IntMap.Lazy.singleton`.
singleton :: Word -> value -> NatMap value
singleton (wordToKey -> key) value = MkNatMap (M.singleton key value)

-- | Delete a key and its value from the map. When the key is not a member of
-- the map, the original map is returned. See `Data.IntMap.Lazy.delete`.
delete :: Word -> NatMap value -> NatMap value
delete (wordToKey -> key) (MkNatMap entries) = MkNatMap (M.delete key entries)

-- | Return all keys of the map in ascending order.
keys :: NatMap value -> [Word]
keys = foldrWithKey (\key _ later -> key : later) []

-- | Create a map from a list of key/value pairs.
fromList :: [(Word, value)] -> NatMap value
fromList =
    MkNatMap
        . M.fromList
        . Prelude.map (\(word, value) -> (wordToKey word, value))

-- | The (left-biased) union of two maps. It prefers the first map when
-- duplicate keys are encountered.
-- See `Data.IntMap.Lazy.union`.
union :: NatMap value -> NatMap value -> NatMap value
union (MkNatMap leftEntries) (MkNatMap rightEntries) =
    MkNatMap (M.union leftEntries rightEntries)

-- | Map a function over all values in the map.
map :: (value1 -> value2) -> NatMap value1 -> NatMap value2
map change (MkNatMap entries) = MkNatMap (M.map change entries)

-- |  Fold the keys and values in the map using the given right-associative
--  binary operator.
foldrWithKey
    :: (Word -> value -> result -> result) -> result -> NatMap value -> result
foldrWithKey combine start (MkNatMap entries) =
    M.foldrWithKey (\key -> combine (keyToWord key)) start entries

-- | The entries whose key satisfies the predicate.
-- See `Data.IntMap.Lazy.filterWithKey`.
filterKeys :: (Word -> Bool) -> NatMap value -> NatMap value
filterKeys keep (MkNatMap entries) =
    MkNatMap (M.filterWithKey (\key _ -> keep (keyToWord key)) entries)

-- | Number of elements in the map.
-- See `Data.IntMap.Lazy.size`.
size :: NatMap value -> Int
size (MkNatMap entries) = M.size entries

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
