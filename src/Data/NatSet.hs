{- |
Module      : NatSet
Description : Set of Words
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

A set of `Word`s, backed by `Data.IntSet.IntSet`. Each `Word` is its own
key, and the keys keep the order of the `Word`s, so 'toAscList' ascends in
`Word` order. Operations on one element take
\( \mathcal{O}(\min(n, W)) \), where \(W\) is the number of bits in a
`Word`.
-}
module Data.NatSet (
    -- * Set type
    NatSet,

    -- * Construction
    empty,
    fromList,

    -- * Insertion and deletion
    insert,
    delete,

    -- * Query
    member,
    null,
    size,

    -- * Combine
    union,

    -- * Filter
    Data.NatSet.filter,

    -- * Conversion
    toAscList,
) where

{- FOURMOLU_DISABLE -}
import Data.IntSet (IntSet)
import Data.IntSet qualified as IS
import Data.NatKey (keyToWord,
                    wordToKey)
import Prelude     hiding (filter, null)
{- FOURMOLU_ENABLE -}

-- | A set of `Word`s.
newtype NatSet = MkNatSet IntSet

-- | The empty set. See `Data.IntSet.empty`.
empty :: NatSet
empty = MkNatSet IS.empty

-- | The set of the `Word`s in a list. See `Data.IntSet.fromList`.
fromList :: [Word] -> NatSet
fromList = MkNatSet . IS.fromList . map wordToKey

-- | Add a `Word` to the set. See `Data.IntSet.insert`.
insert :: Word -> NatSet -> NatSet
insert (wordToKey -> key) (MkNatSet keys) = MkNatSet (IS.insert key keys)

-- | Remove a `Word` from the set; a `Word` not in it leaves it unchanged.
-- See `Data.IntSet.delete`.
delete :: Word -> NatSet -> NatSet
delete (wordToKey -> key) (MkNatSet keys) = MkNatSet (IS.delete key keys)

-- | Is the `Word` in the set? See `Data.IntSet.member`.
member :: Word -> NatSet -> Bool
member (wordToKey -> key) (MkNatSet keys) = IS.member key keys

-- | Is the set empty? See `Data.IntSet.null`.
null :: NatSet -> Bool
null (MkNatSet keys) = IS.null keys

-- | The number of `Word`s in the set. \( \mathcal{O}(n) \); see
-- `Data.IntSet.size`.
size :: NatSet -> Int
size (MkNatSet keys) = IS.size keys

-- | The `Word`s in either set. See `Data.IntSet.union`.
union :: NatSet -> NatSet -> NatSet
union (MkNatSet leftKeys) (MkNatSet rightKeys) =
    MkNatSet (IS.union leftKeys rightKeys)

-- | The `Word`s that satisfy the predicate. See `Data.IntSet.filter`.
filter :: (Word -> Bool) -> NatSet -> NatSet
filter keep (MkNatSet keys) = MkNatSet (IS.filter (keep . keyToWord) keys)

-- | The `Word`s of the set, in ascending order.
toAscList :: NatSet -> [Word]
toAscList (MkNatSet keys) =
    IS.foldr (\key later -> keyToWord key : later) [] keys
