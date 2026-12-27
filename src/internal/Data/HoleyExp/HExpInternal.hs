{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-missing-export-lists #-}
{-# OPTIONS_HADDOCK hide #-}

{- |
Module      : HExpInternal
Description : Internal framework for creating holey expressions
Copyright   : (c) Harley Eades, 2026
Maintainer  : harley@harleyeades.com
-}
module Data.HoleyExp.HExpInternal where

{- FOURMOLU_DISABLE -}
import Control.Applicative        ((<|>))
import Control.Lens               (Lens',
                                   lens,
                                   (^.))
import Control.Lens.Setter        qualified as L
import Data.Bifunctor             (first)
import Data.Functor.Identity      (Identity (..))
import Data.HoleyExp.Text.Helpers (parens)
import Data.List                  qualified as L
import Data.List.NonEmpty         (NonEmpty (..))
import Data.List.NonEmpty         qualified as NL
import Data.Maybe                 (fromMaybe,
                                   isJust,
                                   isNothing)
import Data.NatMap                (NatMap,
                                   delete,
                                   insert,
                                   keys,
                                   (!?))
import Data.NatMap                qualified as M
import Data.NatSet                (NatSet)
import Data.NatSet                qualified as S
import Data.String                (IsString (..))
import Data.Text                  (Text)
import Data.Text                  qualified as DT
import Data.Text.IO               qualified as DT
import Prelude                    hiding (null)
{- FOURMOLU_ENABLE -}

-- | Internal properties of holes, whose fillings have type @f@. The fields
-- are strict, so that a fold of hole operations builds each set and map as
-- it goes instead of piling up pending updates.
data HoleProps f
    = MkHProps
    { _emptyHolesHP :: !NatSet
    -- ^ Indices of all empty holes
    , _filledHolesHP :: !(NatMap f)
    -- ^ Map of all filled holes
    , _pluggedHoleHP :: !(NatMap f)
    -- ^ Map of all plugged holes
    }

-- | Lens for getting/setting the empty-holes hole property.
emptyHolesHP :: Lens' (HoleProps filling) NatSet
emptyHolesHP =
    lens _emptyHolesHP $
        \(MkHProps _ fHP pHP) eHP' ->
            MkHProps eHP' fHP pHP

-- | Lens for getting/setting the filled-holes hole property.
filledHolesHP :: Lens' (HoleProps f) (NatMap f)
filledHolesHP =
    lens _filledHolesHP $
        \(MkHProps eHP _ pHP) fHP' ->
            MkHProps eHP fHP' pHP

-- | Lens for getting/setting the plugged-holes hole property.
pluggedHolesHP :: Lens' (HoleProps f) (NatMap f)
pluggedHolesHP =
    lens _pluggedHoleHP $
        \(MkHProps eHP fHP _) pHP' ->
            MkHProps eHP fHP pHP'

-- | Accessing setter of an 'HoleProps'.
(%~) :: Lens' (HoleProps f) a -> (a -> a) -> (HoleProps f -> HoleProps f)
(%~) l f = (L.%~) l f

-- | Predicate that returns 'True' when the input 'HoleProps' is empty.
isEmptyHProps :: HoleProps f -> Bool
isEmptyHProps hprops =
    S.null (hprops ^. emptyHolesHP)
        && M.null (hprops ^. filledHolesHP)
        && M.null (hprops ^. pluggedHolesHP)

-- | Union two `HoleProps`. A hole index defined in the second wins, in
-- kind and filling.
union :: HoleProps f -> HoleProps f -> HoleProps f
union hprops1 hprops2 =
    emptyHolesHP %~ (S.union $ hprops2 ^. emptyHolesHP)
        $ filledHolesHP %~ (M.union $ hprops2 ^. filledHolesHP)
        $ pluggedHolesHP %~ (M.union $ hprops2 ^. pluggedHolesHP)
        $ restrictHP (not . inRight) hprops1
  where
    inRight :: HoleIndex -> Bool
    inRight holeIndex =
        S.member holeIndex (hprops2 ^. emptyHolesHP)
            || M.member holeIndex (hprops2 ^. filledHolesHP)
            || M.member holeIndex (hprops2 ^. pluggedHolesHP)

-- | Keep only the holes whose index satisfies the predicate.
restrictHP :: (HoleIndex -> Bool) -> HoleProps filling -> HoleProps filling
restrictHP keep =
    (emptyHolesHP %~ S.filter keep)
        . (filledHolesHP %~ M.filterKeys keep)
        . (pluggedHolesHP %~ M.filterKeys keep)

-- | Moves an empty hole to a filled hole.
emptyHole2Filled
    :: HoleProps f
    -- ^ Hole props to update
    -> HoleIndex
    -- ^ Index of the empty hole
    -> f
    -- ^ Filling
    -> HoleProps f
emptyHole2Filled hprops hindex filling =
    emptyHolesHP %~ (S.delete hindex)
        $ filledHolesHP %~ (insert hindex filling)
        $ hprops

-- | The opposite of 'emptyHole2Filled'.
filledHole2Empty
    :: HoleProps f
    -> HoleIndex
    -> HoleProps f
filledHole2Empty hprops hindex =
    emptyHolesHP %~ (S.insert hindex)
        $ filledHolesHP %~ (delete hindex)
        $ hprops

-- | Moves an empty hole to a plugged hole.
emptyHole2Plugged
    :: HoleProps f
    -> HoleIndex
    -- ^ Index of the empty hole
    -> f
    -- ^ Filling
    -> HoleProps f
emptyHole2Plugged hprops hindex filling =
    emptyHolesHP %~ (S.delete hindex)
        $ pluggedHolesHP %~ (insert hindex filling)
        $ hprops

-- | Moves an empty hole to a plugged hole.
filledHole2Plugged
    :: HoleIndex
    -- ^ Index of the empty hole
    -> HoleProps f
    -> HoleProps f
filledHole2Plugged hindex hprops =
    maybe
        hprops
        ( \filling ->
            filledHolesHP %~ (M.delete hindex)
                $ pluggedHolesHP %~ (insert hindex filling)
                $ hprops
        )
        ((hprops ^. filledHolesHP) !? hindex)

-- | The index of a hole. Each index is its own key in the hole properties,
-- whatever its size.
type HoleIndex = Word

-- | A hole that can be filled with a filling of type @f@ is essentially a
-- hole index and a set of hole properties (t`HoleProps`).
type Hole f = (HoleIndex, HoleProps f)

-- ** Hole Patterns

-- | Pattern synonym for empty holes.
pattern EmptyHole :: Hole f
pattern EmptyHole <- (decomposeEmptyHole -> True)

-- | Determines if the input hole index @i@ is the index of an empty hole.
decomposeEmptyHole :: (HoleIndex, HoleProps filling) -> Bool
decomposeEmptyHole (holeIndex, hprops) =
    S.member holeIndex (hprops ^. emptyHolesHP)

-- | Pattern synonym for filled holes.
pattern FilledHole :: f -> Hole f
pattern FilledHole f <- (decomposeFilledHole -> Just f)

-- | Determines if the input hole index @i@ is the index of a filled hole.
decomposeFilledHole :: Hole f -> Maybe f
decomposeFilledHole (i, hprops) = (hprops ^. filledHolesHP) !? i

-- | Pattern synonym for filled holes.
pattern PluggedHole :: f -> Hole f
pattern PluggedHole t <- (decomposePluggedHole -> Just t)

-- | Determines if the input hole index @i@ is the index of a plugged hole.
decomposePluggedHole :: Hole f -> Maybe f
decomposePluggedHole (i, hprops) = (hprops ^. pluggedHolesHP) !? i

-- | Pattern synonym for undefined holes. These are holes which are not
-- currently used in the expression; and thus, are neither free nor empty.
pattern UndefHole :: Hole f
pattern UndefHole <- (decomposeUndefHole -> True)

-- | Determines if the input hole index @i@ is neither an empty hole or a filled
-- hole; thus, is undefined in the expression.
decomposeUndefHole :: Hole f -> Bool
decomposeUndefHole h =
    not (decomposeEmptyHole h)
        && isNothing (decomposeFilledHole h)
        && isNothing (decomposePluggedHole h)

{-# COMPLETE EmptyHole, FilledHole, PluggedHole, UndefHole #-}

-- | The hole properties with no defined holes.
emptyHoleProps :: HoleProps f
emptyHoleProps =
    MkHProps
        { _emptyHolesHP = S.empty
        , _filledHolesHP = M.empty
        , _pluggedHoleHP = M.empty
        }

-- | The underlying structure of t'HExp'.
data IHExp text where
    IChunk :: text -> IHExp text
    ICompose :: text -> NonEmpty HoleIndex -> IHExp text -> IHExp text
    deriving (Show)

-- | An expression with pluggable holes. We do not expose the underlying
-- constructors in favor of the combinators.
data HExp text filling where
    HExp
        :: IHExp text
        -- ^ Internal expression
        -> HoleProps filling
        -- ^ Empty holes and hole-filling map
        -> HExp text filling

-- | The characters a chunk escapes with @\\@ in the @$i(f)@ syntax.
chunkSpecial :: Char -> Bool
chunkSpecial c = c == '$' || c == '\\'

-- | The characters a filling escapes with @\\@ in the @$i(f)@ syntax. They
-- are also the only characters that can follow @\\@, in a chunk or a
-- filling.
fillingSpecial :: Char -> Bool
fillingSpecial c = chunkSpecial c || c == '(' || c == ')'

-- | Put @\\@ before each special character.
escapeWith :: (Char -> Bool) -> Text -> Text
escapeWith special = DT.concatMap escape
  where
    escape :: Char -> Text
    escape c
        | special c = DT.pack ['\\', c]
        | otherwise = DT.singleton c

-- | A chunk in the @$i(f)@ syntax, escaped.
chunkToS :: (TextLike text) => text -> String
chunkToS = DT.unpack . escapeWith chunkSpecial . toText

-- | Shows an expression in the @$i(f)@ syntax that @parseHExp@ reads: each
-- chunk escaped, an empty hole as @$i()@, a filled hole as @$i(f)@, and a
-- plugged hole as its filling's text, escaped as a chunk. An index the
-- props don't define, which no public expression has, is shown as @$i?@,
-- which @parseHExp@ rejects. Linear in the output.
instance
    (TextLike text, HoleFilling text filling)
    => Show (HExp text filling)
    where
    show :: HExp text filling -> String
    show expression = concatMap showPiece (expressionPieces expression)
      where
        -- One piece in the syntax.
        showPiece :: Piece text filling -> String
        showPiece (ChunkPiece chunkText) = chunkToS chunkText
        showPiece (HolePiece hole) = case hole of
            NEmpty holeIndex -> holeSyntax holeIndex ""
            NFilled holeIndex filling ->
                holeSyntax holeIndex (fillingToS filling)
            NPlugged _ filling -> chunkToS (fillingToChunk filling)
            NUndef holeIndex -> "$" <> show holeIndex <> "?"

        -- A hole as @$i(f)@, given its escaped filling text.
        holeSyntax :: HoleIndex -> String -> String
        holeSyntax holeIndex fillingText =
            "$" <> show holeIndex <> "(" <> fillingText <> ")"

        -- A filling's text, at the instance's text type.
        fillingToChunk :: filling -> text
        fillingToChunk = fillingToText

        -- A filling's text, escaped for the inside of @$i(…)@.
        fillingToS :: filling -> String
        fillingToS =
            DT.unpack . escapeWith fillingSpecial . toText . fillingToChunk

-- * Combinators

-- | Pattern synonym for the empty expression.
pattern Empty :: (Eq text, Monoid text) => HExp text filling
pattern Empty <- (null -> True)
  where
    Empty = emptyExp

-- | Decides if an expression corresponds to a chunk or not.
isChunk :: HExp text filling -> Maybe text
isChunk (HExp (IChunk s) hprops) | isEmptyHProps hprops = Just s
isChunk _ = Nothing

-- | Pattern synonym for expression chunk's.
pattern Chunk :: text -> HExp text filling
pattern Chunk s <- (isChunk -> Just s)
  where
    Chunk = chunk

-- | Pattern synonym for the composition of holey expressions.
pattern Compose
    :: (Monoid text, Eq text)
    => text
    -> NonEmpty HoleIndex
    -> HExp text filling
    -> HExp text filling
pattern Compose c h t <- (decompose -> Just (c, h, t))

{-# COMPLETE Chunk, Compose #-}

-- | Decompose an expression into the top-level compose. The expression after
-- the first run keeps only the holes it uses.
decompose
    :: HExp text filling
    -> Maybe (text, NonEmpty HoleIndex, HExp text filling)
decompose (HExp (ICompose prefix holeRun rest) hprops) =
    Just
        ( prefix
        , holeRun
        , HExp rest $ restrictHP (`S.member` holesAfterFirstRun) hprops
        )
  where
    -- The holes of the structure after the first run.
    holesAfterFirstRun :: NatSet
    holesAfterFirstRun = S.fromList (holeIndices rest)
decompose _ = Nothing

-- | Decide if an element of a monoid is the unit.
isUnit
    :: (Eq m, Monoid m)
    => m
    -> Bool
isUnit m
    | m == mempty = True
    | otherwise = False

-- | Test to see if an expression is empty.
null :: (Eq text, Monoid text) => HExp text filling -> Bool
null (HExp (IChunk c) hprops) =
    isUnit c && isEmptyHProps hprops
null _ =
    False

-- | The hole runs of an expression, in order.
holeRuns :: IHExp text -> [NonEmpty HoleIndex]
holeRuns (IChunk _) = []
holeRuns (ICompose _ hs r) = hs : holeRuns r

-- | The hole indices of an expression, in order.
holeIndices :: IHExp text -> [HoleIndex]
holeIndices = concatMap NL.toList . holeRuns

-- | A hole with its kind, as 'caseHole' decides it. '==' compares
-- expressions through these, and 'show' and 'render' write them. @f@ is
-- the type of the fillings.
data NHole f
    = -- | An empty hole.
      NEmpty HoleIndex
    | -- | A filled hole, with its filling.
      NFilled HoleIndex f
    | -- | A plugged hole, with its filling.
      NPlugged HoleIndex f
    | -- | An index the props don't define. No public expression has one.
      NUndef HoleIndex
    deriving (Eq)

-- | The kind of a hole in the given props, as 'caseHole' decides it.
holeKind :: HoleProps filling -> HoleIndex -> NHole filling
holeKind hprops holeIndex =
    caseHole
        (holeIndex, hprops)
        (NUndef holeIndex)
        (NEmpty holeIndex)
        (NFilled holeIndex)
        (NPlugged holeIndex)

-- | A piece of an expression, in reading order. @text@ is the type of the
-- chunks, and @filling@ that of the fillings.
data Piece text filling
    = -- | A chunk of text.
      ChunkPiece text
    | -- | A hole, with its kind.
      HolePiece (NHole filling)

-- | The chunks and holes of an expression, in reading order, each hole
-- with its kind. Lazy, and O(1) per piece beyond the kind's lookups.
expressionPieces
    :: forall text filling
     . HExp text filling
    -> [Piece text filling]
expressionPieces (HExp structure hprops) = piecesFrom structure
  where
    -- The pieces of the structure from here on.
    piecesFrom :: IHExp text -> [Piece text filling]
    piecesFrom (IChunk chunkText) = [ChunkPiece chunkText]
    piecesFrom (ICompose prefix runIndices rest) =
        ChunkPiece prefix
            : map (HolePiece . holeKind hprops) (NL.toList runIndices)
                <> piecesFrom rest

-- | An expression as '==' sees it.
data NExp text f
    = NChunk text
    | NCompose text [NHole f] (NExp text f)
    deriving (Eq)

-- | The expression with each stretch of consecutive empty holes in a run
-- merged into its first hole, as the normal form behind '==' merges them.
-- The indices are kept, and an empty index that no longer occurs is
-- dropped from the props, so @normalize e == e@. Matching is structural:
-- match @normalize schema@ to have such a stretch read as one hole.
--
-- >>> normalize (chunk "a" +> empty 1 +> chunk "-" +> empty 2 +> empty 3)
-- a$1()-$2()
--
-- O(n log n) in the number of hole occurrences: one pass over the runs,
-- and a set of the indices that remain.
normalize :: forall text filling. HExp text filling -> HExp text filling
normalize (HExp structure hprops) =
    HExp structureMerged (emptyHolesHP %~ S.filter stillOccurs $ hprops)
  where
    -- The structure with every run merged. Prefixes don't change, so the
    -- runs stay maximal.
    structureMerged :: IHExp text
    structureMerged = mergeFrom structure

    -- The structure from here on, run by run, each run merged.
    mergeFrom :: IHExp text -> IHExp text
    mergeFrom (IChunk chunkText) = IChunk chunkText
    mergeFrom (ICompose prefix runIndices structureAfterRun) =
        ICompose prefix (mergeRun runIndices) (mergeFrom structureAfterRun)

    -- A run with each stretch of empty holes merged into its first. The
    -- first hole is always kept, so the run stays non-empty.
    mergeRun :: NonEmpty HoleIndex -> NonEmpty HoleIndex
    mergeRun (firstIndex :| laterIndices) =
        firstIndex :| keepAfter firstIndex laterIndices

    -- The holes after the last kept one, without each empty hole that
    -- follows an empty kept hole.
    keepAfter :: HoleIndex -> [HoleIndex] -> [HoleIndex]
    keepAfter keptIndex (holeIndex : laterIndices)
        -- Compared with the hole kept, not the one before in the run, so
        -- that a whole stretch merges, not only pairs.
        | isEmptyHole keptIndex && isEmptyHole holeIndex =
            keepAfter keptIndex laterIndices
        | otherwise = holeIndex : keepAfter holeIndex laterIndices
    keepAfter _ [] = []

    -- Whether an index is an empty hole, as 'holeKind' decides it.
    isEmptyHole :: HoleIndex -> Bool
    isEmptyHole holeIndex = decomposeEmptyHole (holeIndex, hprops)

    -- The indices that occur in the merged structure.
    indicesMerged :: NatSet
    indicesMerged = S.fromList (holeIndices structureMerged)

    -- Whether an index still occurs once the runs are merged.
    stillOccurs :: HoleIndex -> Bool
    stillOccurs holeIndex = S.member holeIndex indicesMerged

-- | The normal form of an expression: 'normalize', with each hole's kind
-- and its index renumbered by first occurrence. Only 'normalize' merges
-- empty holes.
normalForm
    :: forall text filling
     . HExp text filling
    -> NExp text filling
normalForm expression = viewFrom structure
  where
    -- The structure and the props of the merged expression.
    structure :: IHExp text
    hprops :: HoleProps filling
    HExp structure hprops = normalize expression

    -- The structure, run by run, each hole with its kind and relabelled.
    viewFrom :: IHExp text -> NExp text filling
    viewFrom (IChunk chunkText) = NChunk chunkText
    viewFrom (ICompose prefix runIndices structureAfterRun) =
        NCompose
            prefix
            (map (relabel . holeKind hprops) (NL.toList runIndices))
            (viewFrom structureAfterRun)

    -- Each index's new label: its rank in order of first occurrence.
    table :: NatMap HoleIndex
    table = L.foldl' add M.empty (holeIndices structure)

    -- Gives an index the next label, unless it has one already.
    add :: NatMap HoleIndex -> HoleIndex -> NatMap HoleIndex
    add labels holeIndex
        | M.member holeIndex labels = labels
        | otherwise = insert holeIndex (fromIntegral (M.size labels)) labels

    -- The new label of an index.
    newLabel :: HoleIndex -> HoleIndex
    newLabel holeIndex = fromMaybe holeIndex (table !? holeIndex)

    -- A hole with its index relabelled.
    relabel :: NHole filling -> NHole filling
    relabel (NEmpty holeIndex) = NEmpty (newLabel holeIndex)
    relabel (NFilled holeIndex filling) = NFilled (newLabel holeIndex) filling
    relabel (NPlugged holeIndex filling) =
        NPlugged (newLabel holeIndex) filling
    relabel (NUndef holeIndex) = NUndef (newLabel holeIndex)

instance (Eq text, Eq filling) => Eq (HExp text filling) where
    (==) :: HExp text filling -> HExp text filling -> Bool
    (==) = (==>)

-- | Equality of holey expressions: the same chunks and hole runs, up to a
-- one-to-one renaming of hole indices. Filled and plugged holes compare
-- their fillings, and consecutive empty holes count as one. The matcher
-- does not merge them: see 'matchIncrementalWith'.
(==>)
    :: (Eq text, Eq filling)
    => HExp text filling
    -> HExp text filling
    -> Bool
e1 ==> e2 = normalForm e1 == normalForm e2

-- | An empty hole.
empty
    :: (Monoid text)
    => HoleIndex
    -- ^ Hole index
    -> HExp text filling
empty holeIndex =
    HExp (ICompose mempty (NL.singleton holeIndex) (IChunk mempty))
        $ emptyHolesHP %~ S.insert holeIndex
        $ emptyHoleProps

-- | A hole with a filling.
filled
    :: (Monoid text)
    => HoleIndex
    -- ^ Hole index
    -> filling
    -- ^ Hole filling
    -> HExp text filling
filled i f =
    HExp (ICompose mempty (NL.singleton i) (IChunk mempty))
        $ filledHolesHP %~ (insert i f)
        $ emptyHoleProps

-- | A plugged hole: the hole is replaced by the filling.
plugged
    :: (Monoid text)
    => HoleIndex
    -- ^ Hole index
    -> filling
    -- ^ Hole filling
    -> HExp text filling
plugged i f =
    HExp (ICompose mempty (NL.singleton i) (IChunk mempty))
        $ pluggedHolesHP %~ (insert i f)
        $ emptyHoleProps

-- | A chunk is a constant; it's helpful to think of these as a piece of
-- subtext.
chunk
    :: text
    -- ^ Constant
    -> HExp text filling
chunk = flip HExp emptyHoleProps . IChunk

-- | The empty expression.
emptyExp
    :: (Monoid text)
    => HExp text filling
emptyExp = chunk mempty

-- | Composition of `IHExp`.
(>+>)
    :: (Monoid text, Eq text)
    => IHExp text
    -> IHExp text
    -> IHExp text
(>+>) (IChunk leftChunk) (IChunk rightChunk) =
    IChunk $ leftChunk <> rightChunk
(>+>) (IChunk leftChunk) (ICompose prefix holeRun rest) =
    ICompose (leftChunk <> prefix) holeRun rest
(>+>) (ICompose prefix holeRun rest) right =
    case rest >+> right of
        ICompose nextPrefix nextRun nextRest
            | nextPrefix == mempty ->
                ICompose prefix (NL.append holeRun nextRun) nextRest
        composed -> ICompose prefix holeRun composed

-- | Composition of holey expressions. When both share a hole index, the
-- right one decides its kind and filling.
(+>)
    :: forall text filling
     . (Monoid text, Eq text)
    => HExp text filling
    -> HExp text filling
    -> HExp text filling
(HExp leftStructure leftProps) +> (HExp rightStructure rightProps) =
    HExp (leftStructure >+> rightStructure) (leftProps `union` rightProps)

instance (Monoid text, Eq text) => Semigroup (HExp text filling) where
    (<>) :: HExp text filling -> HExp text filling -> HExp text filling
    (<>) = (+>)

instance (Monoid text, Eq text) => Monoid (HExp text filling) where
    mempty :: HExp text filling
    mempty = emptyExp

    mconcat :: [HExp text filling] -> HExp text filling
    mconcat = foldr (<>) emptyExp

instance Functor (HExp text) where
    fmap :: (filling1 -> filling2) -> HExp text filling1 -> HExp text filling2
    fmap change (HExp structure (MkHProps emptyIndices filledMap pluggedMap)) =
        HExp structure $
            MkHProps
                { _emptyHolesHP = emptyIndices
                , _filledHolesHP = fmap change filledMap
                , _pluggedHoleHP = fmap change pluggedMap
                }

instance (IsString text) => IsString (HExp text filling) where
    fromString :: String -> HExp text filling
    fromString = Chunk . fromString

-- | A type is "text like" if it can be converted into t`Text`.
class TextLike text where
    toText :: text -> Text

instance TextLike Text where
    toText :: Text -> Text
    toText = id

instance TextLike String where
    toText :: String -> Text
    toText = DT.pack

instance TextLike Double where
    toText :: Double -> Text
    toText = DT.show

instance TextLike Int where
    toText :: Int -> Text
    toText = DT.show

instance TextLike Integer where
    toText :: Integer -> Text
    toText = DT.show

instance TextLike () where
    toText :: () -> Text
    toText = DT.show

-- | The raw structure of an expression and its hole properties, in the
-- style of a derived @Show@, one indent level per nesting. Nothing is
-- normalized. This is for debugging; @show@ renders the expression.
--
-- For @"a" +> empty 0 +> filled 1 "x" +> "b" +> plugged 2 "y" +> "c"@:
--
-- > HExp
-- >   (ICompose "a" (0 :| [1])
-- >     (ICompose "b" (2 :| [])
-- >       (IChunk "c")))
-- >   (MkHProps
-- >     { _emptyHolesHP = [0]
-- >     , _filledHolesHP = fromList [(1,"x")]
-- >     , _pluggedHoleHP = fromList [(2,"y")]
-- >     })
showAST
    :: forall text filling
     . (Show text, Show filling)
    => HExp text filling
    -> Text
showAST (HExp e hprops) =
    DT.intercalate "\n" $ "HExp" : map indent (structure "" e <> props)
  where
    structure :: Text -> IHExp text -> [Text]
    structure close (IChunk c) = [parens ("IChunk " <> arg c) <> close]
    structure close (ICompose p hs r) =
        ("(ICompose " <> arg p <> " " <> arg hs)
            : map indent (structure (")" <> close) r)

    props :: [Text]
    props =
        [ "(MkHProps"
        , "  { _emptyHolesHP = " <> emptySet (hprops ^. emptyHolesHP)
        , "  , _filledHolesHP = " <> holeMap (hprops ^. filledHolesHP)
        , "  , _pluggedHoleHP = " <> holeMap (hprops ^. pluggedHolesHP)
        , "  })"
        ]

    -- Shown by hole index, like the maps.
    emptySet :: NatSet -> Text
    emptySet holes = DT.show (S.toAscList holes)

    -- Shown by hole index; the map's own keys are an encoding of them.
    holeMap :: NatMap filling -> Text
    holeMap holes = "fromList " <> DT.show (M.foldrWithKey entry [] holes)

    entry
        :: HoleIndex
        -> filling
        -> [(HoleIndex, filling)]
        -> [(HoleIndex, filling)]
    entry index filling later = (index, filling) : later

    indent :: Text -> Text
    indent = ("  " <>)

    arg :: forall a. (Show a) => a -> Text
    arg x = DT.pack $ showsPrec 11 x ""

-- | Print 'showAST' of an expression.
printAST :: (Show text, Show filling) => HExp text filling -> IO ()
printAST = DT.putStrLn . showAST

-- | Get every hole index of an expression, of any kind, each once: the empty
-- holes, then the filled holes, then the plugged holes, each kind in
-- ascending order.
-- Time complexity: \( \mathcal{O}(n) \)
allHoles
    :: HExp text filling
    -- ^ HExp
    -> [HoleIndex]
allHoles e = emptyHoles e <> filledHoles e <> pluggedHoles e

-- | Get the empty-hole indices present in an expression, in ascending order.
-- Time complexity: \( \mathcal{O}(n) \)
emptyHoles
    :: HExp text filling
    -- ^ HExp
    -> [HoleIndex]
emptyHoles (HExp _ hprops) = S.toAscList (hprops ^. emptyHolesHP)

-- | Get the list of empty-hole indices present in an expression.
{-# DEPRECATED unfilledHoles "renamed to emptyHoles." #-}
unfilledHoles
    :: HExp text filling
    -- ^ HExp
    -> [HoleIndex]
unfilledHoles = emptyHoles

-- | Get the list of filled-hole indices present in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
filledHoles
    :: HExp text filling
    -- ^ HExp
    -> [HoleIndex]
filledHoles (HExp _ hprops) = keys $ hprops ^. filledHolesHP

-- | Get the list of plugged-hole indices present in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
pluggedHoles
    :: HExp text filling
    -- ^ HExp
    -> [HoleIndex]
pluggedHoles (HExp _ hprops) = keys $ hprops ^. pluggedHolesHP

-- | Get the filling of a hole. Returns @Nothing@ when the hole doesn't exist.
fillingInHole
    :: HExp text filling
    -- ^ HExp
    -> HoleIndex
    -- ^ Hole index
    -> Maybe filling
fillingInHole (HExp _ hprops) h =
    (hprops ^. filledHolesHP)
        !? h

-- | Get the text that is plugging a hole.
-- Returns 'Nothing' when the hole doesn't exist.
holePlug
    :: HExp text filling
    -> HoleIndex
    -> Maybe filling
holePlug (HExp _ hprops) h =
    (hprops ^. pluggedHolesHP)
        !? h

-- | Get the number of unfilled holes in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
{-# DEPRECATED numberOfUnfilledHoles "renamed to numberOfEmptyHoles." #-}
numberOfUnfilledHoles
    :: HExp text filling
    -- ^ HExp
    -> Int
numberOfUnfilledHoles = numberOfEmptyHoles

-- | Get the number of unfilled holes in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
numberOfEmptyHoles
    :: HExp text filling
    -- ^ HExp
    -> Int
numberOfEmptyHoles (HExp _ hprops) =
    S.size $ hprops ^. emptyHolesHP

-- | Get the number of filled holes in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
numberOfFilledHoles
    :: HExp text filling
    -- ^ HExp
    -> Int
numberOfFilledHoles (HExp _ hprops) =
    M.size $ hprops ^. filledHolesHP

-- | Get the number of plugged holes in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
numberOfPluggedHoles
    :: HExp text filling
    -- ^ HExp
    -> Int
numberOfPluggedHoles (HExp _ hprops) =
    M.size $ hprops ^. pluggedHolesHP

-- | Decide if an expression is filled or not.
-- Time complexity: \(\mathcal{O}(n)\)
isFilled :: HExp text filling -> Bool
isFilled t = numberOfEmptyHoles t == 0

-- | Convert an expression with no holes, a chunk, into a text.
-- Time complexity: \( \mathcal{O}(0) \)
chunkToText
    :: HExp text filling
    -> Maybe text
chunkToText (HExp (IChunk c) hprops)
    | isEmptyHProps hprops =
        Just c
chunkToText _ =
    Nothing

-- | Like `update`, but doesn't update an already filled hole's value.
place
    :: HExp text filling
    -> HoleIndex
    -- ^ Hole index to plug
    -> filling
    -- ^ Hole filling
    -> Maybe (HExp text filling)
place t@(HExp it hprops) i c =
    case (i, hprops) of
        EmptyHole -> Just . HExp it $ emptyHole2Filled hprops i c
        FilledHole _ -> Just t
        PluggedHole _ -> Nothing -- Pretend we didn't find the index.
        UndefHole -> Nothing

-- | Update a hole adding or removing a filling. If the hole is already filled,
-- then the filling is updated with the new value. Filling a hole doesn't
-- replace the hole, but simply puts the input @filling@ inside the hole.
-- Returns @Nothing@ if the hole doesn't exist or is plugged. If the input
-- filling is `Nothing`, then the hole is emptied. The complexity of
-- this operation is \(\mathcal{O}(\max(n_0,\min(n_1,W)))\), where \(n_0\) is
-- the number of empty holes, and \(n_1\) is the number of filled holes with a
-- max of \(W\) the number of bits in an `Int` (32 or 64).
update
    :: HExp text filling
    -> HoleIndex
    -- ^ Hole index to fill
    -> Maybe filling
    -- ^ Hole filling
    -> Maybe (HExp text filling)
update (HExp t hprops) i Nothing =
    case (i, hprops) of
        EmptyHole -> Just $ HExp t hprops
        FilledHole _ -> Just . HExp t $ filledHole2Empty hprops i
        PluggedHole _ -> Nothing
        UndefHole -> Nothing
update (HExp t hprops) i (Just c) =
    case (i, hprops) of
        EmptyHole -> Just . HExp t $ emptyHole2Filled hprops i c
        FilledHole _ -> Just . HExp t $ filledHolesHP %~ (insert i c) $ hprops
        PluggedHole _ -> Nothing
        UndefHole -> Nothing

-- | Case split over a 'Hole f'.
caseHole
    :: Hole f
    -> r
    -- ^ Undefined hole
    -> r
    -- ^ Empty hole
    -> (f -> r)
    -- ^ Filled hole
    -> (f -> r)
    -- ^ Plugged hole
    -> r
caseHole (i, hprops) onUndef onEmpty onFilled onPlugged =
    case (i, hprops) of
        EmptyHole -> onEmpty
        FilledHole f -> onFilled f
        PluggedHole f -> onPlugged f
        UndefHole -> onUndef

-- | Plug an empty hole in an expression with some filling. Returns 'Nothing'
-- when the hole index doesn't exist in the expression or is filled, otherwise
-- returns an expression with the hole plugged. Plugging a hole replaces the
-- hole with the value unlike 'update'.
plug
    :: HExp text filling
    -> HoleIndex
    -- ^ Hole index to fill
    -> filling
    -- ^ Hole filling
    -> Maybe (HExp text filling)
plug (HExp t hprops) i c =
    caseHole
        (i, hprops)
        Nothing
        (Just . HExp t $ emptyHole2Plugged hprops i c)
        (const Nothing)
        (const Nothing)

-- | Plug a filled hole with its filling (committing to the filling).
-- Returns 'Nothing' if the hole index is empty or undefined.
commit
    :: HExp text filling
    -> HoleIndex
    -> Maybe (HExp text filling)
commit (HExp e hprops) i =
    caseHole
        (i, hprops)
        Nothing
        Nothing
        (\_ -> Just . HExp e $ filledHole2Plugged i hprops)
        (const Nothing)

-- | Plugs every hole in an expression with no filled holes using the given plug
-- function. If the plug function is defined for every hole in the input
-- expression, then this function guarantees every hole is plugged. Return
-- 'Nothing' if the hole function yields 'Nothing' on any hole index. Use
-- 'plugSome' if this is undesirable. The plug function is given the empty
-- holes in ascending order.
plugAll
    :: forall text filling
     . HExp text filling
    -- ^ HExp to plug
    -> ([HoleIndex] -> (HoleIndex -> Maybe filling))
    -- ^ Plug function
    -> Maybe (HExp text filling)
plugAll (HExp structure hprops) plugFunction
    | M.null (hprops ^. filledHolesHP) =
        plugEvery <$> traverse fillingFor emptyIndices
    | otherwise = Nothing
  where
    emptyIndices :: [HoleIndex]
    emptyIndices = S.toAscList (hprops ^. emptyHolesHP)

    fillingFor :: HoleIndex -> Maybe (HoleIndex, filling)
    fillingFor holeIndex =
        (,) holeIndex <$> plugFunction emptyIndices holeIndex

    plugEvery :: [(HoleIndex, filling)] -> HExp text filling
    plugEvery newPlugs =
        HExp structure
            $ emptyHolesHP %~ const S.empty
            $ pluggedHolesHP %~ M.union (M.fromList newPlugs)
            $ hprops

-- | Plugs every empty hole that the plug function gives a filling for, and
-- leaves the other holes as they are: an empty hole it gives no filling for
-- stays empty, and filled and plugged holes are untouched. The plug
-- function is given the empty holes in ascending order. Unlike 'plugAll',
-- it never fails.
plugSome
    :: forall text filling
     . HExp text filling
    -- ^ HExp to plug
    -> ([HoleIndex] -> (HoleIndex -> Maybe filling))
    -- ^ Plug function
    -> HExp text filling
plugSome (HExp structure hprops) plugFunction =
    HExp structure $ L.foldl' plugOne hprops emptyIndices
  where
    emptyIndices :: [HoleIndex]
    emptyIndices = S.toAscList (hprops ^. emptyHolesHP)

    plugOne :: HoleProps filling -> HoleIndex -> HoleProps filling
    plugOne propsSoFar holeIndex =
        maybe
            propsSoFar
            (emptyHole2Plugged propsSoFar holeIndex)
            (plugFunction emptyIndices holeIndex)

-- | Commits every filled hole in the given expression.
-- Empty holes are left untouched.
commitAll
    :: forall text filling
     . HExp text filling
    -- ^ HExp to commit
    -> HExp text filling
commitAll (HExp structure hprops) =
    HExp structure
        $ filledHolesHP %~ const M.empty
        $ pluggedHolesHP %~ M.union (hprops ^. filledHolesHP)
        $ hprops

-- | How 'render' treats a filled hole.
data FilledAs
    = -- | A filled hole has no text yet, so 'render' gives 'Nothing'.
      FilledAsHole
    | -- | A filled hole gives the text of its filling. The hole stays
      -- filled.
      FilledAsPlugged
    deriving (Eq, Show)

-- | The text of an expression: its chunks and the text of its plugged
-- holes, in order. 'Nothing' if any hole is empty or undefined, or filled
-- under 'FilledAsHole'.
render
    :: forall text filling
     . (HoleFilling text filling)
    => FilledAs
    -> HExp text filling
    -> Maybe text
render mode = renderA mode (const Nothing)

-- | The text of an expression, with @ph i@ in place of each hole @i@ that
-- 'render' would give no text for.
renderWith
    :: forall text filling
     . (HoleFilling text filling)
    => FilledAs
    -> (HoleIndex -> text)
    -> HExp text filling
    -> text
renderWith mode ph = runIdentity . renderA mode (Identity . ph)

-- | Render in the applicative @f@, which the placeholder runs in: the
-- expression's chunks and hole texts joined in reading order, with
-- @placeholder i@ for each hole @i@ that has no text. One 'mconcat' of the
-- pieces.
renderA
    :: forall f text filling
     . (Applicative f, HoleFilling text filling)
    => FilledAs
    -> (HoleIndex -> f text)
    -> HExp text filling
    -> f text
renderA mode placeholder expression =
    mconcat <$> traverse pieceText (expressionPieces expression)
  where
    -- The text of one piece, or the placeholder's for a hole with none.
    pieceText :: Piece text filling -> f text
    pieceText (ChunkPiece chunkText) = pure chunkText
    pieceText (HolePiece hole) = case hole of
        NEmpty holeIndex -> placeholder holeIndex
        NFilled holeIndex filling -> case mode of
            FilledAsHole -> placeholder holeIndex
            FilledAsPlugged -> pure (fillingToText filling)
        NPlugged _ filling -> pure (fillingToText filling)
        NUndef holeIndex -> placeholder holeIndex

--------------------------------------------------------------------------------
-- True incremental parsing

-- | The result of running the incremental parser 'matchIncremental'. A
-- result carries two views of the match: the whole schema with every hole
-- reached so far filled in, and the prefix of the schema matched so far.
-- Once the schema is matched the two are equal, so 'IncDone' carries one.
data IncResult text filling
    = -- | More input is needed. Carries the schema view, the prefix view,
      -- and the continuation. Feed the empty t'Text' to signal the end of
      -- input.
      IncPartial
        (HExp text filling)
        (HExp text filling)
        (Text -> IncResult text filling)
    | -- | The whole schema was matched. Carries the schema with its empty
      -- holes filled, and the leftover input.
      IncDone (HExp text filling) Text
    | -- | Matching failed. Carries the schema view and the prefix view
      -- before the failure, the unconsumed input, and an error message.
      IncFail (HExp text filling) (HExp text filling) Text String

instance
    (TextLike text, HoleFilling text filling)
    => Show (IncResult text filling)
    where
    show :: IncResult text filling -> String
    show (IncPartial schemaView prefixView _) =
        "IncPartial " <> show (show schemaView) <> " " <> show (show prefixView)
    show (IncDone filledSchema rest) =
        "IncDone " <> show (show filledSchema) <> " " <> show rest
    show (IncFail schemaView prefixView rest message) =
        "IncFail "
            <> show (show schemaView)
            <> " "
            <> show (show prefixView)
            <> " "
            <> show rest
            <> " "
            <> show message

-- | The schema of an incremental result, with every hole matched so far
-- filled in. The hole being read is filled with its text so far, when that
-- text parses.
incSchema :: IncResult text filling -> HExp text filling
incSchema (IncPartial schemaView _ _) = schemaView
incSchema (IncDone filledSchema _) = filledSchema
incSchema (IncFail schemaView _ _ _) = schemaView

-- | The prefix of the schema matched so far by an incremental result, with
-- every hole reached so far filled in.
incPrefix :: IncResult text filling -> HExp text filling
incPrefix (IncPartial _ prefixView _) = prefixView
incPrefix (IncDone filledSchema _) = filledSchema
incPrefix (IncFail _ prefixView _ _) = prefixView

-- | Feed more input to an incremental result. Feeding the empty t'Text'
-- signals the end of input.
feedIncremental
    :: IncResult text filling
    -> Text
    -> IncResult text filling
feedIncremental (IncPartial _ _ onMore) more = onMore more
feedIncremental (IncDone filledSchema rest) more =
    IncDone filledSchema (rest <> more)
feedIncremental failed@IncFail{} _ = failed

-- | Signal the end of input to an incremental result.
finishIncremental :: IncResult text filling -> IncResult text filling
finishIncremental result = feedIncremental result DT.empty

-- | Like 'matchIncrementalWith', but reads hole fillings with the instance's
-- 'fillingFold'. Fails when the 'HoleFilling' instance defines none.
matchIncremental
    :: forall text filling
     . (TextLike text, IsString text, HoleFilling text filling)
    => HExp text filling
    -- ^ Schema to match on
    -> Text
    -- ^ First chunk of input
    -> IncResult text filling
matchIncremental schema input =
    case fillingFold @text @filling of
        Just holeFold -> matchIncrementalWith schema (const holeFold) input
        Nothing ->
            IncFail
                schema
                emptyExp
                input
                "matchIncremental: no fillingFold for this instance"

-- | Incremental parser for holey expressions. The input expression is used
-- as a schema: chunks, plugged holes, and filled holes are matched literally,
-- and the text of each empty hole @n@ is read by the t'FillingFold' the
-- function gives for @n@, started fresh when the match reaches the hole; a
-- hole that takes no filling can be given a 'rejectedFold'. The fold decides
-- where its hole's filling ends ('fillingEnded'); the match goes on from the
-- text it hands back, so the text after the hole only has to follow. A fold
-- that never ends, such as 'textFold', reads to the end of input. While a
-- fold could still read on, the result is 'IncPartial'; at the end of input
-- the filling ends there.
-- The fold reads each character of a filling once, so a step costs O(chunk)
-- however long the filling is, and the views cost nothing until they are
-- looked at.
--
-- Every result carries the schema with the holes matched so far filled in
-- ('incSchema') and the prefix of the schema matched so far ('incPrefix').
-- When the schema is fully matched the result is 'IncDone' with the schema
-- whose empty holes are filled, and any text after it. When the fold rejects
-- the filling of hole @n@, the match fails at once, and the 'IncFail' message
-- is the fold's reason prefixed with @hole n: @. A filling the fold doesn't
-- accept at the end of input fails the same way.
--
-- Matching is structural. Schemas equal under '==' with no ambiguous hole,
-- repeated indices included, differ only by a one-to-one renaming of their
-- indices, and match alike, up to the hole a failure names, when each hole
-- is read by the fold of the hole it pairs with. With an ambiguous hole they
-- may not: @$1()$2()a@ is ambiguous here, though '==' to @$1()a@. Match
-- @'normalize' schema@ to read such a stretch of empty holes as one hole.
matchIncrementalWith
    :: forall text filling
     . (TextLike text, IsString text, HoleFilling text filling)
    => HExp text filling
    -- ^ Schema to match on
    -> (HoleIndex -> FillingFold filling)
    -- ^ The fold of each hole, by its index
    -> Text
    -- ^ First chunk of input
    -> IncResult text filling
matchIncrementalWith (HExp schema schemaHP) holeFold =
    node id emptyHoleProps schemaHP schema
  where
    asSchemaText :: Text -> text
    asSchemaText = fromString . DT.unpack

    fillingText :: filling -> Text
    fillingText filling = toText (fillingToText filling :: text)

    -- The schema view, and the prefix view whose last node is a (partially
    -- matched) chunk.
    chunkView
        :: (IHExp text -> IHExp text)
        -> HoleProps filling
        -> HoleProps filling
        -> Text
        -> (HExp text filling, HExp text filling)
    chunkView context prefixProps schemaProps seen =
        ( HExp schema schemaProps
        , HExp (context (IChunk (asSchemaText seen))) prefixProps
        )

    -- The schema view, and the prefix view whose last node is a partially
    -- matched hole run.
    runView
        :: (IHExp text -> IHExp text)
        -> text
        -> [HoleIndex]
        -> HoleProps filling
        -> HoleProps filling
        -> (HExp text filling, HExp text filling)
    runView context nodePrefix doneHoles prefixProps schemaProps =
        (HExp schema schemaProps, HExp (context prefixExp) prefixProps)
      where
        prefixExp :: IHExp text
        prefixExp = case reverse doneHoles of
            [] -> IChunk nodePrefix
            (firstHole : laterHoles) ->
                ICompose nodePrefix (firstHole :| laterHoles) (IChunk mempty)

    -- Incrementally match a literal.
    lit
        :: Text -- Literal to match
        -> (Text -> (HExp text filling, HExp text filling))
        -- Views given the consumed part
        -> (Text -> IncResult text filling) -- Continuation on the rest
        -> Text -- Input
        -> IncResult text filling
    lit literal view onRest = go DT.empty literal
      where
        go :: Text -> Text -> Text -> IncResult text filling
        go seen want input
            | Just rest <- DT.stripPrefix want input =
                onRest rest
            | input `DT.isPrefixOf` want =
                let seen', want' :: Text
                    seen' = seen <> input
                    want' = DT.drop (DT.length input) want
                 in uncurry IncPartial (view seen') $ \more ->
                        if DT.null more
                            then
                                uncurry IncFail (view seen') DT.empty $
                                    "unexpected end of input, expecting "
                                        <> show want'
                            else go seen' want' more
            | otherwise =
                uncurry IncFail (view seen) input $ "expected " <> show want

    -- Match a node of the schema.
    node
        :: (IHExp text -> IHExp text) -- Output matched so far
        -> HoleProps filling -- Props of the holes reached so far
        -> HoleProps filling -- Schema props with fillings
        -> IHExp text -- Rest of the schema
        -> Text
        -> IncResult text filling
    node context prefixProps schemaProps (IChunk chunkText) =
        lit
            (toText chunkText)
            (chunkView context prefixProps schemaProps)
            (IncDone (HExp schema schemaProps))
    node context prefixProps schemaProps (ICompose nodePrefix holeRun rest) =
        lit
            (toText nodePrefix)
            (chunkView context prefixProps schemaProps)
            ( holes
                context
                nodePrefix
                holeRun
                []
                prefixProps
                schemaProps
                (NL.toList holeRun)
                rest
            )

    -- Match the hole run of a node.
    holes
        :: (IHExp text -> IHExp text)
        -> text -- Prefix of the node
        -> NonEmpty HoleIndex -- Hole run of the node
        -> [HoleIndex] -- Holes of the run matched (reversed)
        -> HoleProps filling
        -> HoleProps filling
        -> [HoleIndex] -- Holes of the run left to match
        -> IHExp text -- Rest of the schema
        -> Text
        -> IncResult text filling
    holes context nodePrefix holeRun _ prefixProps schemaProps [] rest =
        node
            (context . ICompose nodePrefix holeRun)
            prefixProps
            schemaProps
            rest
    holes
        context
        nodePrefix
        holeRun
        doneHoles
        prefixProps
        schemaProps
        (hole : laterHoles)
        rest =
            caseHole (hole, schemaProps) onUndef onEmpty onFilled onPlugged
          where
            here :: (HExp text filling, HExp text filling)
            here = runView context nodePrefix doneHoles prefixProps schemaProps

            next
                :: HoleProps filling
                -> HoleProps filling
                -> Text
                -> IncResult text filling
            next nextPrefixProps nextSchemaProps =
                holes
                    context
                    nodePrefix
                    holeRun
                    (hole : doneHoles)
                    nextPrefixProps
                    nextSchemaProps
                    laterHoles
                    rest

            onUndef :: Text -> IncResult text filling
            onUndef input =
                uncurry IncFail here input $
                    "undefined hole index " <> show hole

            onFilled :: filling -> Text -> IncResult text filling
            onFilled filling =
                lit
                    (fillingText filling)
                    (const here)
                    ( next
                        (filledHolesHP %~ insert hole filling $ prefixProps)
                        schemaProps
                    )

            onPlugged :: filling -> Text -> IncResult text filling
            onPlugged filling =
                lit
                    (fillingText filling)
                    (const here)
                    ( next
                        (pluggedHolesHP %~ insert hole filling $ prefixProps)
                        schemaProps
                    )

            onEmpty :: Text -> IncResult text filling
            onEmpty input
                | isNothing (delimiter schemaProps laterHoles rest) =
                    uncurry IncFail here input $
                        "ambiguous hole "
                            <> show hole
                            <> ": followed by another empty hole"
                | otherwise =
                    scan
                        hole
                        tentativeViews
                        (uncurry next . filledWith)
                        (holeFold hole)
                        []
                        input

            -- The props reached and the schema props, with the hole filled.
            filledWith :: filling -> (HoleProps filling, HoleProps filling)
            filledWith filling =
                ( filledHolesHP %~ insert hole filling $ prefixProps
                , emptyHole2Filled schemaProps hole filling
                )

            -- Tentatively fill the hole with what the fold has read so far.
            tentativeViews
                :: Either Text filling -> (HExp text filling, HExp text filling)
            tentativeViews reading =
                uncurry (runView context nodePrefix (hole : doneHoles)) $
                    either (const stillEmpty) filledWith reading

            -- The props reached and the schema props, with the hole empty.
            stillEmpty :: (HoleProps filling, HoleProps filling)
            stillEmpty =
                (emptyHolesHP %~ S.insert hole $ prefixProps, schemaProps)

    -- Incrementally read a hole filling with its fold, until the fold ends
    -- or the input does. The text read is kept in reverse, for a failure.
    scan
        :: HoleIndex -- Hole being filled
        -> (Either Text filling -> (HExp text filling, HExp text filling))
        -- Views for what the fold has read
        -> (filling -> Text -> IncResult text filling)
        -- Continuation on the filling and the text the fold handed back
        -> FillingFold filling -- Fold of the filling so far
        -> [Text] -- Filling so far, reversed
        -> Text -- Input
        -> IncResult text filling
    scan hole viewsOf onFilling = go
      where
        go :: FillingFold filling -> [Text] -> Text -> IncResult text filling
        go readSoFar fillingParts input =
            let readNow :: FillingFold filling
                readNow = foldMore readSoFar input

                fillingParts' :: [Text]
                fillingParts' = input : fillingParts
             in case (fillingRejected readNow, fillingEnded readNow) of
                    (Just reason, _) -> failure reason fillingParts'
                    (Nothing, Just (parsed, handedBack)) ->
                        onFilling parsed handedBack
                    (Nothing, Nothing) ->
                        uncurry IncPartial (viewsOf (fillingSoFar readNow)) $
                            \more ->
                                if DT.null more
                                    then finish readNow fillingParts'
                                    else go readNow fillingParts' more

        -- The input has ended, so the filling ends there, and so does the
        -- input of the rest of the schema.
        finish :: FillingFold filling -> [Text] -> IncResult text filling
        finish readNow fillingParts' =
            case fillingSoFar readNow of
                Left reason -> failure reason fillingParts'
                Right parsed -> finishIncremental (onFilling parsed DT.empty)

        -- The hole's filling is rejected: its text is unread.
        failure :: Text -> [Text] -> IncResult text filling
        failure reason fillingParts' =
            uncurry
                IncFail
                (viewsOf (Left reason))
                (concatReversed fillingParts')
                ("hole " <> show hole <> ": " <> DT.unpack reason)

-- | The literal ending the filling of an empty hole followed by the given
-- holes and rest: the first non-empty literal. 'Nothing' if an empty or
-- undefined hole comes first; 'mempty' at the end of the expression.
delimiter
    :: forall text filling
     . (HoleFilling text filling)
    => HoleProps filling
    -> [HoleIndex]
    -> IHExp text
    -> Maybe text
delimiter hp (i : is) r = caseHole (i, hp) Nothing Nothing litOr litOr
  where
    litOr :: filling -> Maybe text
    litOr f
        | isUnit (fillingToText f :: text) = delimiter hp is r
        | otherwise = Just (fillingToText f)
delimiter _ [] (IChunk c) = Just c
delimiter hp [] (ICompose p hs r)
    | isUnit p = delimiter hp (NL.toList hs) r
    | otherwise = Just p

-- | Hole indices that occur more than once, ascending.
repeatedHoles :: HExp text filling -> [HoleIndex]
repeatedHoles (HExp e _) =
    [i | (i : _ : _) <- L.group (L.sort (holeIndices e))]

-- | Empty holes, in reading order, with no delimiter: no non-empty literal
-- comes before the next empty hole. Exact when no empty index repeats: then
-- 'matchIncremental' fails at the first of them as soon as it reaches it.
-- With a repeated empty index it can list holes the matcher reads: the match
-- fills every occurrence of an index when it fills the first, so it reads a
-- later occurrence as a literal, which can also delimit the hole before it.
-- Such a later occurrence is listed all the same, since matching respects
-- '==' only on schemas with none listed: @$1()-$1()$3()@, whose second 1 is
-- listed, is '==' to @$1()-$1()@, and the two match differently. A repeated
-- filled or plugged index changes nothing. 'normalize' removes the holes
-- that are ambiguous because an empty hole comes right after them in their
-- run.
ambiguousHoles
    :: forall text filling
     . (HoleFilling text filling)
    => HExp text filling
    -> [HoleIndex]
ambiguousHoles (HExp e hp) = go e
  where
    go :: IHExp text -> [HoleIndex]
    go (IChunk _) = []
    go (ICompose _ hs r) = run (NL.toList hs) r <> go r

    run :: [HoleIndex] -> IHExp text -> [HoleIndex]
    run [] _ = []
    run (h : hs) r
        | isEmpty h && isNothing (delimiter hp hs r) = h : run hs r
        | otherwise = run hs r

    isEmpty :: HoleIndex -> Bool
    isEmpty h = caseHole (h, hp) False True (const False) (const False)

-- | No repeated and no ambiguous holes.
isLinearDelimited
    :: (HoleFilling text filling) => HExp text filling -> Bool
isLinearDelimited e = L.null (repeatedHoles e) && L.null (ambiguousHoles e)

--------------------------------------------------------------------------------
-- Filling folds

-- | Reads a hole's filling a chunk at a time, so that a matcher can look at
-- the filling read so far without reading its text again. Build one with
-- 'foldFilling', 'wholeFold' or 'textFold'.
--
-- A fold is a Moore machine over chunks of text: its outputs,
-- 'fillingSoFar' and 'fillingRejected', depend only on its current state,
-- and 'foldMore' is its transition. 'foldFilling' builds one from an
-- explicit state, a step and two output functions.
--
-- Laws:
--
-- * Chunking doesn't matter: reading @a@ then @b@ gives the same
--   'fillingSoFar', 'fillingRejected' and 'fillingEnded' as reading
--   @a <> b@.
-- * Reading the empty t'Text' changes nothing.
-- * A rejection is final: once 'fillingRejected' is 'Just', it stays 'Just'
--   for all further text, and 'fillingSoFar' is 'Left'.
-- * An end is final: once 'fillingEnded' is @Just (value, back)@, reading
--   @more@ gives @Just (value, back <> more)@, and the fold never rejects.
-- * A fold is never both rejected and ended.
-- * Where it ends: when the text read is @text@ and the fold has ended with
--   @(value, back)@, @back@ is a suffix of @text@, and reading @text@
--   without @back@ gives @Right value@.
data FillingFold filling = FillingFold
    { fillingSoFar :: Either Text filling
    -- ^ The filling the text read so far makes, or why it makes none yet.
    -- It costs nothing until it is looked at.
    , fillingRejected :: Maybe Text
    -- ^ Why no further text can make a filling, once that is so. A matcher
    -- looks at it after every chunk, so it is cheap.
    , fillingEnded :: Maybe (filling, Text)
    -- ^ The filling, once the fold has ended, and the text it read past its
    -- end. A matcher looks at it after every chunk, so it is cheap until
    -- the fold ends.
    , foldMore :: Text -> FillingFold filling
    -- ^ Read more text.
    }

instance Functor FillingFold where
    fmap :: (filling -> mapped) -> FillingFold filling -> FillingFold mapped
    fmap function (FillingFold soFar rejected ended more) =
        FillingFold
            (fmap function soFar)
            rejected
            (first function <$> ended)
            (fmap function . more)

-- | A fold from a state machine read a character at a time: the step on
-- one character, the filling a state makes, why a state is rejected for
-- good, and the first state. The fold is lawful whatever the machine.
--
-- The fold steps the characters in turn and stops at the first rejected
-- state: it never steps a rejected state. Then it ends at the longest text
-- it has read that makes a filling, and hands back the rest; with no such
-- text, it rejects. A rejected fold's 'fillingSoFar' is its reason; an
-- ended fold's is the result of the first rejected state. The rejection
-- function runs on every character, so keep it O(1). Deciding whether a
-- state makes a filling forces only the 'Either' constructor of its
-- result, so let the filling itself be lazy. An ended or rejected fold no
-- longer calls the step.
--
-- GHC can crash while it infers the state's type. Give the type with a
-- type application to prevent this; the state is the first type argument:
--
-- > foldFilling @IntReading readCharacter result rejection IntStart
foldFilling
    :: forall state filling
     . (state -> Char -> state)
    -> (state -> Either Text filling)
    -> (state -> Maybe Text)
    -> state
    -> FillingFold filling
foldFilling readCharacter result rejection =
    foldChunks (DT.foldl' readUnlessRejected) result rejection
  where
    -- A rejected state is never stepped, so the fold stops at the first
    -- rejection, wherever the chunks were cut.
    readUnlessRejected :: state -> Char -> state
    readUnlessRejected state character
        | isJust (rejection state) = state
        | otherwise = readCharacter state character

-- | A fold from a strict left fold over chunks, for the library's folds
-- that keep their text a chunk at a time: the step, the filling a state
-- makes, why a state is rejected for good, and the first state. The state
-- is forced after every chunk. Looking at 'fillingRejected' costs what the
-- rejection function costs, so keep it O(1).
--
-- It is lawful when the step reads in turn (from a state that isn't
-- rejected, reading two non-empty chunks one after the other gives a
-- state with the same result and rejection as reading them joined) and a
-- rejected state keeps its result and its reason, whatever non-empty
-- chunk it reads. Neither condition can be dropped: a step that breaks
-- either can make chunking matter. The step is never called on an empty
-- chunk. 'foldFilling' needs neither condition, so use it unless the step
-- must take whole chunks.
--
-- When a chunk takes the fold to a rejected state, the fold ends at the
-- longest text it has read that makes a filling, and hands back the rest;
-- with no such text, it rejects, and its 'fillingSoFar' is its reason. A
-- rejecting chunk is read again one character at a time to find where.
-- An ended or rejected fold no longer calls the step.
foldChunks
    :: forall state filling
     . (state -> Text -> state)
    -> (state -> Either Text filling)
    -> (state -> Maybe Text)
    -> state
    -> FillingFold filling
foldChunks step result rejection start =
    case rejection start of
        Just reason -> rejectedFold reason
        Nothing -> reading start (completeAt start)
  where
    -- The fold at a state that isn't rejected, with the last state that
    -- made a filling and the text read since it, in reverse.
    reading :: state -> Maybe (state, [Text]) -> FillingFold filling
    reading state lastComplete =
        FillingFold
            { fillingSoFar = result state
            , fillingRejected = Nothing
            , fillingEnded = Nothing
            , foldMore = more state lastComplete
            }

    -- The fold after a state that isn't rejected reads the new text, with
    -- the last state that made a filling and the text read since it.
    more :: state -> Maybe (state, [Text]) -> Text -> FillingFold filling
    more state lastComplete newText
        | DT.null newText = reading state lastComplete
        | otherwise =
            let next :: state
                next = step state newText

                -- The last complete point before the end of the chunk.
                sinceComplete :: Maybe (state, [Text])
                sinceComplete =
                    latestWithin state newText
                        <|> fmap (newText :) <$> lastComplete
             in next `seq` case rejection next of
                    Nothing -> reading next (completeAt next <|> sinceComplete)
                    Just reason -> case sinceComplete of
                        Just (endState, handedBack)
                            | Right value <- result endState ->
                                endedFold value (result next) handedBack
                        -- The whole reading of a rejected fold must be a
                        -- reason, whatever the state's result is.
                        _ -> rejectedFold reason

    -- The state, if it makes a filling, with nothing read since.
    completeAt :: state -> Maybe (state, [Text])
    completeAt state =
        either (const Nothing) (const (Just (state, []))) $
            result state

    -- The latest state that makes a filling after a non-empty proper
    -- prefix of the chunk, before the chunk is rejected, and the rest.
    latestWithin :: state -> Text -> Maybe (state, [Text])
    latestWithin = go Nothing
      where
        go
            :: Maybe (state, [Text])
            -> state
            -> Text
            -> Maybe (state, [Text])
        go found state remaining = case DT.uncons remaining of
            Just (character, later)
                | not (DT.null later)
                , afterCharacter <- step state (DT.singleton character)
                , isNothing (rejection afterCharacter) ->
                    go
                        ( (afterCharacter, [later]) <$ completeAt afterCharacter
                            <|> found
                        )
                        afterCharacter
                        later
            _ -> found

-- | A fold that has ended: its filling, what the whole text read makes,
-- and the text read past its end, in reverse.
endedFold :: filling -> Either Text filling -> [Text] -> FillingFold filling
endedFold value wholeReading handedBack =
    FillingFold
        { fillingSoFar = wholeReading
        , fillingRejected = Nothing
        , fillingEnded = Just (value, concatReversed handedBack)
        , foldMore = \newText ->
            endedFold value wholeReading (newText : handedBack)
        }

-- | A fold that has rejected its filling for good, with what the whole
-- text read makes.
rejectedWith
    :: forall filling. Either Text filling -> Text -> FillingFold filling
rejectedWith wholeReading reason = rejected
  where
    rejected :: FillingFold filling
    rejected =
        FillingFold
            { fillingSoFar = wholeReading
            , fillingRejected = Just reason
            , fillingEnded = Nothing
            , foldMore = const rejected
            }

-- | A fold for a parser that reads a whole filling: it keeps the text and
-- parses all of it each time 'fillingSoFar' is looked at, which is O(n). It
-- never rejects early.
wholeFold :: (Text -> Either Text filling) -> FillingFold filling
wholeFold parser =
    foldChunks (flip (:)) (parser . concatReversed) (const Nothing) []

-- | Every text is its own filling. Reading costs O(1) per chunk; looking at
-- 'fillingSoFar' builds the text, which is O(n).
textFold :: FillingFold Text
textFold = wholeFold Right

-- | A fold that has rejected its filling for good: use it for a hole that
-- takes no filling.
--
-- >>> runFold (rejectedFold "no filling here") "x"
-- Left "no filling here"
rejectedFold :: Text -> FillingFold filling
rejectedFold reason = rejectedWith (Left reason) reason

-- | Read a whole text with a fold.
runFold :: FillingFold filling -> Text -> Either Text filling
runFold holeFold text = fillingSoFar (foldMore holeFold text)

-- | Whether a fold has stopped: it has rejected its filling, or ended it.
-- Until it stops, it reads on: the next chunk 'foldMore' reads may still
-- belong to its filling. O(1).
--
-- >>> fillingStopped (rejectedFold "no filling here")
-- True
-- >>> fillingStopped (foldMore textFold "abc")
-- False
fillingStopped :: FillingFold filling -> Bool
fillingStopped holeFold =
    isJust (fillingRejected holeFold) || isJust (fillingEnded holeFold)

-- | Join chunks kept in reverse order.
concatReversed :: [Text] -> Text
concatReversed = DT.concat . reverse

--------------------------------------------------------------------------------

-- | In the simplest form, a type @filling@ is a hole filling if it
-- can be converted into @text@, because values of type @filling@ will
-- ultimately plug the hole they are filling. Optionally, a t'FillingFold'
-- that reads a @filling@ from t`Text` can be declared as well. The matcher
-- and the @$i(f)@ parser use it.
class (Monoid text, Eq text, Eq filling) => HoleFilling text filling where
    fillingToText :: filling -> text

    fillingFold :: Maybe (FillingFold filling)
    fillingFold = Nothing

-- | Read a whole filling with the instance's 'fillingFold', if it has one.
parseFilling
    :: forall text filling
     . (HoleFilling text filling)
    => Maybe (Text -> Either Text filling)
parseFilling = runFold <$> fillingFold @text @filling

instance HoleFilling Text String where
    fillingToText :: String -> Text
    fillingToText = DT.pack

    fillingFold :: Maybe (FillingFold String)
    fillingFold = Just (DT.unpack <$> textFold)

instance HoleFilling String Text where
    fillingToText :: Text -> String
    fillingToText = DT.unpack

    fillingFold :: Maybe (FillingFold Text)
    fillingFold = Just textFold

instance HoleFilling String String where
    fillingToText :: String -> String
    fillingToText = id

-- | This class is used to define generic combinators on holey expressions.
-- Simply, this is the class of types that can be converted into a t`HExp`.
class (HoleFilling text filling) => ToHExp text filling a where
    toHExp :: a -> HExp text filling

-- | Used to add `HoleFilling` constraints to functions that don't take in an
-- explicit t`HExp`. This is useful for writing generic functions.
data Proxy filling r = Proxy
    { runProxy :: r
    }

instance
    (ToHExp text filling a)
    => ToHExp text filling (Either (HExp text filling) a)
    where
    toHExp :: Either (HExp text filling) a -> HExp text filling
    toHExp (Left t) = t
    toHExp (Right a) = toHExp a

instance (Monoid text, Eq text) => HoleFilling text () where
    fillingToText :: () -> text
    fillingToText () = mempty

-- | Translates a list into an expression list where each expression in the
-- input list is separated by the input expression.
sepHExpsBy
    :: (ToHExp text filling a)
    => HExp text filling
    -- ^ Separator
    -> [a]
    -- ^ List of holey expressions
    -> HExp text filling
sepHExpsBy _ [] = chunk mempty
sepHExpsBy _ [v] = toHExp v
sepHExpsBy sep (v : vs) = toHExp v +> sep +> sepHExpsBy sep vs

-- | Add a prefix and suffix holey expressions to the given value.
betweenHExp
    :: (ToHExp text filling a)
    => HExp text filling
    -- ^ Prefix expression
    -> HExp text filling
    -- ^ Suffix expression
    -> a
    -- ^ Value to be converted into an expression
    -> HExp text filling
betweenHExp b a (toHExp -> t) = b +> t +> a
