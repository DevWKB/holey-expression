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
import Control.Lens               (Lens',
                                   lens,
                                   (^.))
import Control.Lens.Setter        qualified as L
import Data.Foldable              (fold)
import Data.Functor.Identity      (Identity (..))
import Data.HoleyExp.Text.Helpers (parens)
import Data.List                  qualified as L
import Data.List.NonEmpty         (NonEmpty (..))
import Data.List.NonEmpty         qualified as NL
import Data.Maybe                 (fromMaybe,
                                   isNothing)
import Data.NatMap                (NatMap,
                                   Natural,
                                   delete,
                                   insert,
                                   keys,
                                   (!),
                                   (!?))
import Data.NatMap                qualified as M
import Data.String                (IsString (..))
import Data.Text                  (Text)
import Data.Text                  qualified as DT
import Data.Text.IO               qualified as DT
import Prelude                    hiding (null)
{- FOURMOLU_ENABLE -}

-- | Internal properties of holes.
data HoleProps f
    = MkHProps
    { _emptyHolesHP :: [Natural]
    -- ^ Index list of all empty holes
    , _filledHolesHP :: NatMap f
    -- ^ Map of all filled holes
    , _pluggedHoleHP :: NatMap f
    -- ^ Map of all plugged holes
    }

-- | Lens for getting/setting the empty-holes hole property.
emptyHolesHP :: Lens' (HoleProps f) [Natural]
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
    L.null (hprops ^. emptyHolesHP)
        && M.null (hprops ^. filledHolesHP)
        && M.null (hprops ^. pluggedHolesHP)

-- | Union two `HoleProps`. A hole index defined in the second wins, in
-- kind and filling.
union :: HoleProps f -> HoleProps f -> HoleProps f
union hprops1 hprops2 =
    emptyHolesHP %~ (L.union $ hprops2 ^. emptyHolesHP)
        $ filledHolesHP %~ (M.union $ hprops2 ^. filledHolesHP)
        $ pluggedHolesHP %~ (M.union $ hprops2 ^. pluggedHolesHP)
        $ restrictHP (not . inRight) hprops1
  where
    inRight :: Natural -> Bool
    inRight i =
        i `elem` (hprops2 ^. emptyHolesHP)
            || M.member i (hprops2 ^. filledHolesHP)
            || M.member i (hprops2 ^. pluggedHolesHP)

-- | Keep only the holes whose index satisfies the predicate.
restrictHP :: (Natural -> Bool) -> HoleProps f -> HoleProps f
restrictHP keep =
    (emptyHolesHP %~ L.filter keep)
        . (filledHolesHP %~ M.filterKeys keep)
        . (pluggedHolesHP %~ M.filterKeys keep)

-- | Moves an empty hole to a filled hole.
emptyHole2Filled
    :: HoleProps f
    -- ^ Hole props to update
    -> Natural
    -- ^ Index of the empty hole
    -> f
    -- ^ Filling
    -> HoleProps f
emptyHole2Filled hprops hindex filling =
    emptyHolesHP %~ (L.delete hindex)
        $ filledHolesHP %~ (insert hindex filling)
        $ hprops

-- | The opposite of 'emptyHole2Filled'.
filledHole2Empty
    :: HoleProps f
    -> Natural
    -> HoleProps f
filledHole2Empty hprops hindex =
    emptyHolesHP %~ (L.insert hindex)
        $ filledHolesHP %~ (delete hindex)
        $ hprops

-- | Moves an empty hole to a plugged hole.
emptyHole2Plugged
    :: HoleProps f
    -> Natural
    -- ^ Index of the empty hole
    -> f
    -- ^ Filling
    -> HoleProps f
emptyHole2Plugged hprops hindex filling =
    emptyHolesHP %~ (L.delete hindex)
        $ pluggedHolesHP %~ (insert hindex filling)
        $ hprops

-- | Moves an empty hole to a plugged hole.
filledHole2Plugged
    :: Natural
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

-- | A hole that can be filled with a filling of type @f@ is essentially a
-- natural number and a set of hole properties (t`HoleProps`).
type Hole f = (Natural, HoleProps f)

-- ** Hole Patterns

-- | Pattern synonym for empty holes.
pattern EmptyHole :: Hole f
pattern EmptyHole <- (decomposeEmptyHole -> True)

-- | Determines if the input hole index @i@ is the index of an empty hole.
decomposeEmptyHole :: (Natural, HoleProps f) -> Bool
decomposeEmptyHole (i, hprops) = i `elem` hprops ^. emptyHolesHP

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
        { _emptyHolesHP = []
        , _filledHolesHP = M.empty
        , _pluggedHoleHP = M.empty
        }

-- | The underlying structure of t'HExp'.
data IHExp text where
    IChunk :: text -> IHExp text
    ICompose :: text -> NonEmpty Natural -> IHExp text -> IHExp text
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

<<<<<<< HEAD
instance (TextLike text, HoleFilling text filling) => Show (HExp text filling) where
    show :: HExp text filling -> String    
    show (HExp (IChunk t) _) = DT.unpack . toText $ t    
    show (HExp (ICompose prefix i rest) (emptyHoles, filledHoles))
        = (DT.unpack . toText $ prefix) 
        <> (if isEmpHoleIndexList (emptyHoles, filledHoles) i then 
                mconcat $ fmap (\x -> "$" <> show x <> "()") (NL.toList i)
            else show (NL.head i) <> "(" <> (DT.unpack . toText . fToT $ filledHoles ! NL.head i) <> ")")
        <> show (HExp rest (emptyHoles, filledHoles))
        where
            fToT :: filling -> text
            fToT = fillingToText
=======
-- | The characters a chunk escapes with @\\@ in the @$i(f)@ syntax.
chunkSpecial :: Char -> Bool
chunkSpecial c = c == '$' || c == '\\'
>>>>>>> main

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

instance
    (TextLike text, HoleFilling text filling)
    => Show (HExp text filling)
    where
    show :: HExp text filling -> String
    show (HExp (IChunk t) _) = chunkToS t
    show (HExp (ICompose prefix holeIndexList rest) hprops) =
        chunkToS prefix
            <> ( foldl
                    ( \acc hindex ->
                        case (hindex, hprops) of
                            EmptyHole ->
                                acc
                                    <> mkHoleText hindex hprops
                            FilledHole _ ->
                                acc
                                    <> (mkHoleText hindex hprops)
                            PluggedHole _ ->
                                acc
                                    <> ( chunkToS . fToT $
                                            (hprops ^. pluggedHolesHP) ! hindex
                                       )
                            UndefHole ->
                                error $
                                    "unrecognized hole index: "
                                        <> show hindex
                    )
                    ""
                    holeIndexList
               )
            <> show (HExp rest hprops)
      where
        fToT :: filling -> text
        fToT = fillingToText

        fToS :: filling -> String
        fToS = DT.unpack . escapeWith fillingSpecial . toText . fToT

        mkHoleText :: Natural -> HoleProps filling -> String
        mkHoleText hindex hprops' =
            let filling :: Maybe filling
                filling = (hprops' ^. filledHolesHP) !? hindex
             in "$"
                    <> show hindex
                    <> "("
                    <> maybe "" fToS filling
                    <> ")"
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

-- | Construct an t'HExp' from a hole-index list.
fromHoleIndexList
    :: (HoleFilling t f)
    => NonEmpty Natural
    -> HoleProps f
    -> HExp t f
fromHoleIndexList h hprops =
    foldl
        ( \acc hindex ->
            acc
                +> case (hindex, hprops) of
                    EmptyHole -> empty hindex
                    FilledHole f -> filled hindex f
                    PluggedHole t -> chunk . fillingToText $ t
                    UndefHole ->
                        error $
                            "unrecognized hole index: "
                                <> show hindex
        )
        emptyExp
        h

-- | Pattern synonym for the composition of holey expressions.
pattern Compose
    :: (Monoid text, Eq text)
    => text
    -> NonEmpty Natural
    -> HExp text filling
    -> HExp text filling
pattern Compose c h t <- (decompose -> Just (c, h, t))

{-# COMPLETE Chunk, Compose #-}

<<<<<<< HEAD
-- | Explicitly create a top-level composition expression.
compose :: (Monoid text, Eq text)
        => text                   -- ^ Prefix chunk
        -> (Natural,Maybe filling)           
        -> HExp text filling  -- ^ HExp branch
        -> HExp text filling
compose c (i, Nothing) t = chunk c +> empty i     +> t
compose c (i, Just f)  t = chunk c +> filled i f +> t

-- | Decompose an expression into the top-level compose.
decompose :: HExp text filling 
          -> Maybe (text, (Natural,Maybe filling), HExp text filling)
decompose (HExp (ICompose c i t') hlsProps) =   
     case (NL.head i,hlsProps) of
        (EmptyHole _ (uh,fh))    -> Just (c, ((NL.head i),Nothing), HExp t' ((NL.head i) `L.delete` uh,fh))
        (FilledHole _ f (uh,fh)) -> Just (c, (NL.head i,Just f),  HExp t' (uh,NL.head i `delete` fh))
        (UndefHole  _ _)         -> Nothing 
=======
-- | Decompose an expression into the top-level compose. The rest keeps only
-- the holes it uses.
decompose
    :: HExp text filling
    -> Maybe (text, NonEmpty Natural, HExp text filling)
decompose (HExp (ICompose c i t') hprops) =
    Just (c, i, HExp t' $ restrictHP (`elem` holeIndices t') hprops)
>>>>>>> main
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
holeRuns :: IHExp text -> [NonEmpty Natural]
holeRuns (IChunk _) = []
holeRuns (ICompose _ hs r) = hs : holeRuns r

-- | The hole indices of an expression, in order.
holeIndices :: IHExp text -> [Natural]
holeIndices = concatMap NL.toList . holeRuns

-- | A hole as '==' sees it.
data NHole f
    = NEmpty Natural
    | NFilled Natural f
    | NPlugged Natural f
    | NUndef Natural
    deriving (Eq)

-- | An expression as '==' sees it.
data NExp text f
    = NChunk text
    | NCompose text [NHole f] (NExp text f)
    deriving (Eq)

-- | The normal form of an expression: consecutive empty holes in a run are
-- merged, and indices are renumbered by first occurrence.
normalForm
    :: forall text filling
     . HExp text filling
    -> NExp text filling
normalForm (HExp e hprops) = go e
  where
    go :: IHExp text -> NExp text filling
    go (IChunk c) = NChunk c
    go (ICompose p hs r) = NCompose p (map relabel (run hs)) (go r)

    run :: NonEmpty Natural -> [NHole filling]
    run = merge . map kind . NL.toList

    kind :: Natural -> NHole filling
    kind i =
        caseHole
            (i, hprops)
            (NUndef i)
            (NEmpty i)
            (NFilled i)
            (NPlugged i)

    merge :: [NHole filling] -> [NHole filling]
    merge (NEmpty i : NEmpty _ : hs) = merge (NEmpty i : hs)
    merge (h : hs) = h : merge hs
    merge [] = []

    index :: NHole filling -> Natural
    index (NEmpty i) = i
    index (NFilled i _) = i
    index (NPlugged i _) = i
    index (NUndef i) = i

    table :: NatMap Natural
    table = L.foldl' add M.empty $ concatMap (map index . run) (holeRuns e)

    add :: NatMap Natural -> Natural -> NatMap Natural
    add m i
        | M.member i m = m
        | otherwise = insert i (M.intToNatural (M.size m)) m

    new :: Natural -> Natural
    new i = fromMaybe i (table !? i)

    relabel :: NHole filling -> NHole filling
    relabel (NEmpty i) = NEmpty (new i)
    relabel (NFilled i f) = NFilled (new i) f
    relabel (NPlugged i f) = NPlugged (new i) f
    relabel (NUndef i) = NUndef (new i)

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
    => Natural
    -- ^ Hole index
    -> HExp text filling
empty i =
    HExp (ICompose mempty (NL.singleton i) (IChunk mempty))
        $ emptyHolesHP %~ (i :)
        $ emptyHoleProps

-- | A hole with a filling.
filled
    :: (Monoid text)
    => Natural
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
    => Natural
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
    -> HoleProps fext
    -> IHExp text
(>+>) (IChunk chk1) (IChunk chk2) _ =
    IChunk $ chk1 <> chk2
(>+>) (IChunk chk) (ICompose p h r) _ =
    ICompose (chk <> p) h r
(>+>) (ICompose p h r) t hprops =
    case r >+> t $ hprops of
        ICompose p' h' t'
            | p' == mempty -> ICompose p (NL.append h h') t'
        exp -> ICompose p h exp

-- | Composition of holey expressions. When both share a hole index, the
-- right one decides its kind and filling.
(+>)
    :: forall text filling
     . (Monoid text, Eq text)
    => HExp text filling
    -> HExp text filling
    -> HExp text filling
(HExp t1 hprops1) +> (HExp t2 hprops2) = HExp (t1 >+> t2 $ hprops) hprops
  where
    hprops :: HoleProps filling
    hprops = hprops1 `union` hprops2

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
    fmap f (HExp t (MkHProps eHP fHP pHP)) =
        HExp t $
            MkHProps
                { _emptyHolesHP = eHP
                , _filledHolesHP = (M.map f fHP)
                , _pluggedHoleHP = (M.map f pHP)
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

<<<<<<< HEAD
-- | Convert a holey expression's AST into a `Text`. The `Show` instance for
-- t`HExp` is set to pretty print, but for debugging it is sometimes useful to
-- see the raw AST.
showAST :: (TextLike text, TextLike filling) => HExp text filling -> Text
showAST (HExp (IChunk x) _)                  = "IChunk "   <> (toText x)
showAST (HExp (ICompose p i r) hls@(_,fhls)) = "ICompose " <> (toText p) <> " " <> (DT.show i) <> " (" <> (DT.show . (fmap toText) $ fhls !? NL.head i) <> ") (" <> (showAST (HExp r hls)) <> ")"
=======
instance TextLike () where
    toText :: () -> Text
    toText = DT.show
>>>>>>> main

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
        , "  { _emptyHolesHP = " <> DT.show (hprops ^. emptyHolesHP)
        , "  , _filledHolesHP = " <> DT.show (hprops ^. filledHolesHP)
        , "  , _pluggedHoleHP = " <> DT.show (hprops ^. pluggedHolesHP)
        , "  })"
        ]

    indent :: Text -> Text
    indent = ("  " <>)

    arg :: forall a. (Show a) => a -> Text
    arg x = DT.pack $ showsPrec 11 x ""

-- | Print 'showAST' of an expression.
printAST :: (Show text, Show filling) => HExp text filling -> IO ()
printAST = DT.putStrLn . showAST

-- | Get every hole index of an expression, of any kind, each once.
-- Time complexity: \( \mathcal{O}(n) \)
allHoles
    :: HExp text filling
    -- ^ HExp
    -> [Natural]
allHoles e = emptyHoles e <> filledHoles e <> pluggedHoles e

-- | Get the list of empty-hole indices present in an expression.
-- Time complexity: \( \mathcal{O}(1) \)
emptyHoles
    :: HExp text filling
    -- ^ HExp
    -> [Natural]
emptyHoles (HExp _ hprops) = hprops ^. emptyHolesHP

-- | Get the list of empty-hole indices present in an expression.
{-# DEPRECATED unfilledHoles "renamed to emptyHoles." #-}
unfilledHoles
    :: HExp text filling
    -- ^ HExp
    -> [Natural]
unfilledHoles = emptyHoles

-- | Get the list of filled-hole indices present in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
filledHoles
    :: HExp text filling
    -- ^ HExp
    -> [Natural]
filledHoles (HExp _ hprops) = keys $ hprops ^. filledHolesHP

-- | Get the list of plugged-hole indices present in an expression.
-- Time complexity: \( \mathcal{O}(n) \)
pluggedHoles
    :: HExp text filling
    -- ^ HExp
    -> [Natural]
pluggedHoles (HExp _ hprops) = keys $ hprops ^. pluggedHolesHP

-- | Get the filling of a hole. Returns @Nothing@ when the hole doesn't exist.
fillingInHole
    :: HExp text filling
    -- ^ HExp
    -> Natural
    -- ^ Hole index
    -> Maybe filling
fillingInHole (HExp _ hprops) h =
    (hprops ^. filledHolesHP)
        !? h

-- | Get the text that is plugging a hole.
-- Returns 'Nothing' when the hole doesn't exist.
holePlug
    :: HExp text filling
    -> Natural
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
    length $ hprops ^. emptyHolesHP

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
    -> Natural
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
-- Returns @Nothing@ if the hole doesn't exist or has already been filled. If
-- the input filling is `Nothing`, then the hole is emptied. The complexity of
-- this operation is \(\mathcal{O}(\max(n_0,\min(n_1,W)))\), where \(n_0\) is
-- the number of empty holes, and \(n_1\) is the number of filled holes with a
-- max of \(W\) the number of bits in an `Int` (32 or 64).
update
    :: HExp text filling
    -> Natural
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

<<<<<<< HEAD
-- | Plug an unfilled hole in an expression with some filling. Returns @Nothing@ when
-- the hole index doesn't exist in the expression or is filled, otherwise returns
-- an expression with the hole plugged. Plugging a hole replaces the hole with the
-- value unlike `update`.
plugHoleI :: Semigroup text
          => (filling -> text)
          -> IHExp text
          -> [Natural]           -- ^ List of unfilled holes
          -> Natural             -- ^ Hole index to plug
          -> filling             -- ^ Text to replace hole
          -> Maybe (IHExp text)
plugHoleI toText (ICompose p h (IChunk s)) hls i c 
    | i == NL.head h && NL.head h `elem` hls = Just $ IChunk $ p <> toText c <> s
plugHoleI toText (ICompose p h r@(ICompose p' h' s)) hls i c
    | i == NL.head h && NL.head h `elem` hls = Just $ ICompose (p <> toText c <> p') h' s
    | otherwise = do r' <- plugHoleI toText r hls i c
                     Just $ ICompose p h r'
plugHoleI _ _ _ _ _ = Nothing       
=======
-- | Plug an empty hole in an expression with some filling. Returns 'Nothing'
-- when the hole index doesn't exist in the expression or is filled, otherwise
-- returns an expression with the hole plugged. Plugging a hole replaces the
-- hole with the value unlike 'update'.
plug
    :: HExp text filling
    -> Natural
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
>>>>>>> main

-- | Plug a filled hole with its filling (committing to the filling).
-- Returns 'Nothing' if the hole index is empty or undefined.
commit
    :: HExp text filling
    -> Natural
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
-- 'plugSome' if this is undesirable.
plugAll
    :: forall text filling
     . HExp text filling
    -- ^ HExp to plug
    -> ([Natural] -> (Natural -> Maybe filling))
    -- ^ Plug function
    -> Maybe (HExp text filling)
plugAll (HExp e hprops) plugFun'
    | M.null (hprops ^. filledHolesHP) =
        do
            let pf
                    :: Maybe (HoleProps filling)
                    -> Natural
                    -> Maybe (HoleProps filling)
                pf acc hindex =
                    do
                        hprops' <- acc
                        filling <- plugFun hindex
                        pure $ emptyHole2Plugged hprops' hindex filling
            hprops' <- foldl pf (Just hprops) eHP
            pure $ HExp e hprops'
    | otherwise = Nothing
  where
    eHP :: [Natural]
    eHP = hprops ^. emptyHolesHP

    plugFun :: Natural -> Maybe filling
    plugFun = plugFun' eHP

-- | Plugs every empty hole defined by the given plug function. Filled holes are
-- left untouched.
plugSome
    :: forall text filling
     . HExp text filling
    -- ^ HExp to plug
    -> ([Natural] -> (Natural -> Maybe filling))
    -- ^ Plug function
    -> Maybe (HExp text filling)
plugSome (HExp e hprops) plugFun' =
    do
        let pf
                :: Maybe (HoleProps filling)
                -> Natural
                -> Maybe (HoleProps filling)
            pf acc hindex =
                do
                    -- Just to 'Nothing' if we have a problem with the hole
                    -- props.
                    hprops' <- acc
                    -- Case splitting here instead of using bind ensures
                    -- that we keep trying to plug holes when the plug
                    -- function returns 'Nothing'.
                    pure $
                        maybe
                            hprops'
                            (emptyHole2Plugged hprops' hindex)
                            (plugFun hindex)
        hprops' <- foldl pf (Just hprops) eHP
        pure $ HExp e hprops'
  where
    eHP :: [Natural]
    eHP = hprops ^. emptyHolesHP

    plugFun :: Natural -> Maybe filling
    plugFun = plugFun' eHP

-- | Commits every filled hole in the given expression.
-- Empty holes are left untouched.
commitAll
    :: forall text filling
     . HExp text filling
    -- ^ HExp to commit
    -> HExp text filling
commitAll (HExp e hprops) = HExp e $ foldl pf hprops fHP
  where
    pf :: HoleProps filling -> Natural -> HoleProps filling
    pf acc hindex = filledHole2Plugged hindex acc

    fHP :: [Natural]
    fHP = keys (hprops ^. filledHolesHP)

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
    -> (Natural -> text)
    -> HExp text filling
    -> text
renderWith mode ph = runIdentity . renderA mode (Identity . ph)

-- | Render, asking @ph@ for each hole with no text.
renderA
    :: forall f text filling
     . (Applicative f, HoleFilling text filling)
    => FilledAs
    -> (Natural -> f text)
    -> HExp text filling
    -> f text
renderA mode ph (HExp e hprops) = go e
  where
    go :: IHExp text -> f text
    go (IChunk c) = pure c
    go (ICompose p hs r) =
        (\hts rt -> p <> fold hts <> rt) <$> traverse hole hs <*> go r

    hole :: Natural -> f text
    hole i =
        caseHole
            (i, hprops)
            (ph i)
            (ph i)
            (onFilled i)
            txt

    onFilled :: Natural -> filling -> f text
    onFilled i = case mode of
        FilledAsHole -> const (ph i)
        FilledAsPlugged -> txt

    txt :: filling -> f text
    txt = pure . fillingToText

--------------------------------------------------------------------------------
-- True incremental parsing

-- | The result of running the incremental parser 'matchIncremental'. Every
-- result carries the prefix of the schema expression matched so far, with
-- every hole reached so far filled in.
data IncResult text filling
    = -- | More input is needed. Carries the prefix matched so far, and the
      -- continuation. Feed the empty t'Text' to signal the end of input.
      IncPartial (HExp text filling) (Text -> IncResult text filling)
    | -- | The whole schema was matched. Carries the schema with its empty
      -- holes filled, and the leftover input.
      IncDone (HExp text filling) Text
    | -- | Matching failed. Carries the prefix matched before the failure,
      -- the unconsumed input, and an error message.
      IncFail (HExp text filling) Text String

instance
    (TextLike text, HoleFilling text filling)
    => Show (IncResult text filling)
    where
    show :: IncResult text filling -> String
    show (IncPartial e _) =
        "IncPartial " <> show (show e)
    show (IncDone e rest) =
        "IncDone " <> show (show e) <> " " <> show rest
    show (IncFail e rest msg) =
        "IncFail " <> show (show e) <> " " <> show rest <> " " <> show msg

-- | The partially constructed expression carried by an incremental result.
incPrefix :: IncResult text filling -> HExp text filling
incPrefix (IncPartial e _) = e
incPrefix (IncDone e _) = e
incPrefix (IncFail e _ _) = e

-- | Feed more input to an incremental result. Feeding the empty t'Text'
-- signals the end of input.
feedIncremental
    :: IncResult text filling
    -> Text
    -> IncResult text filling
feedIncremental (IncPartial _ k) s = k s
feedIncremental (IncDone e rest) s = IncDone e (rest <> s)
feedIncremental r@IncFail{} _ = r

-- | Signal the end of input to an incremental result.
finishIncremental :: IncResult text filling -> IncResult text filling
finishIncremental r = feedIncremental r DT.empty

-- | Like 'matchIncrementalWith', but uses 'parseFilling' to parse hole
-- fillings. Fails when the 'HoleFilling' instance defines no parser.
matchIncremental
    :: forall text filling
     . (TextLike text, IsString text, HoleFilling text filling)
    => HExp text filling
    -- ^ Schema to match on
    -> Text
    -- ^ First chunk of input
    -> IncResult text filling
matchIncremental e s =
    case parseFilling @text @filling of
        Just fp -> matchIncrementalWith e fp s
        Nothing ->
            IncFail
                emptyExp
                s
                "matchIncremental: no parseFilling for this instance"

-- | Incremental parser for holey expressions. The input expression is used
-- as a schema: chunks, plugged holes, and filled holes are matched literally,
-- and the text of each empty hole is parsed by the given filling parser. A
-- hole's filling ends at the first occurrence of the literal text that
-- follows it; a hole at the end of the schema extends to the end of input.
--
-- Every result carries the prefix of the schema matched so far. When the
-- schema is fully matched the result is 'IncDone' with the schema whose empty
-- holes are filled. When the parser rejects the filling of hole @n@, the
-- 'IncFail' message is the parser's error prefixed with @hole n: @.
--
-- Matching is structural. Schemas equal under '==' match alike when
-- 'isLinearDelimited' holds, but not always otherwise: @$1()$2()a@ is
-- ambiguous here, though '==' to @$1()a@.
matchIncrementalWith
    :: forall text filling
     . (TextLike text, IsString text, HoleFilling text filling)
    => HExp text filling
    -- ^ Schema to match on
    -> (Text -> Either Text filling)
    -- ^ Hole filling parser
    -> Text
    -- ^ First chunk of input
    -> IncResult text filling
matchIncrementalWith (HExp schema schemaHP) fillingParser =
    node id emptyHoleProps schemaHP schema
  where
    fromT :: Text -> text
    fromT = fromString . DT.unpack

    fText :: filling -> Text
    fText f = toText (fillingToText f :: text)

    cat :: [Text] -> Text
    cat = DT.concat . reverse

    -- Output whose last node is a (partially matched) chunk.
    chunkView
        :: (IHExp text -> IHExp text)
        -> HoleProps filling
        -> Text
        -> HExp text filling
    chunkView ctx out seen = HExp (ctx (IChunk (fromT seen))) out

    -- Output whose last node is a partially matched hole run.
    runView
        :: (IHExp text -> IHExp text)
        -> text
        -> [Natural]
        -> HoleProps filling
        -> HExp text filling
    runView ctx p done out =
        case reverse done of
            [] -> HExp (ctx (IChunk p)) out
            (x : xs) -> HExp (ctx (ICompose p (x :| xs) (IChunk mempty))) out

    -- Incrementally match a literal.
    lit
        :: Text -- Literal to match
        -> (Text -> HExp text filling) -- View given the consumed part
        -> (Text -> IncResult text filling) -- Continuation on the rest
        -> Text -- Input
        -> IncResult text filling
    lit want0 view k = go DT.empty want0
      where
        go :: Text -> Text -> Text -> IncResult text filling
        go seen want inp
            | Just rest <- DT.stripPrefix want inp =
                k rest
            | inp `DT.isPrefixOf` want =
                let seen', want' :: Text
                    seen' = seen <> inp
                    want' = DT.drop (DT.length inp) want
                 in IncPartial (view seen') $ \more ->
                        if DT.null more
                            then
                                IncFail (view seen') DT.empty $
                                    "unexpected end of input, expecting "
                                        <> show want'
                            else go seen' want' more
            | otherwise =
                IncFail (view seen) inp $ "expected " <> show want

    -- Match a node of the schema.
    node
        :: (IHExp text -> IHExp text) -- Output matched so far
        -> HoleProps filling -- Props of the holes reached so far
        -> HoleProps filling -- Schema props with fillings
        -> IHExp text -- Rest of the schema
        -> Text
        -> IncResult text filling
    node ctx out full (IChunk c) =
        lit (toText c) (chunkView ctx out) (IncDone (HExp schema full))
    node ctx out full (ICompose p hs r) =
        lit
            (toText p)
            (chunkView ctx out)
            (holes ctx p hs [] out full (NL.toList hs) r)

    -- Match the hole run of a node.
    holes
        :: (IHExp text -> IHExp text)
        -> text -- Prefix of the node
        -> NonEmpty Natural -- Hole run of the node
        -> [Natural] -- Holes of the run matched (reversed)
        -> HoleProps filling
        -> HoleProps filling
        -> [Natural] -- Holes of the run left to match
        -> IHExp text -- Rest of the schema
        -> Text
        -> IncResult text filling
    holes ctx p hs0 _ out full [] r =
        node (ctx . ICompose p hs0) out full r
    holes ctx p hs0 done out full (h : hs) r =
        caseHole (h, full) onUndef onEmpty onFilled onPlugged
      where
        here :: HExp text filling
        here = runView ctx p done out

        next
            :: HoleProps filling
            -> HoleProps filling
            -> Text
            -> IncResult text filling
        next out' full' = holes ctx p hs0 (h : done) out' full' hs r

        onUndef :: Text -> IncResult text filling
        onUndef inp =
            IncFail here inp $ "undefined hole index " <> show h

        onFilled :: filling -> Text -> IncResult text filling
        onFilled f =
            lit
                (fText f)
                (const here)
                (next (filledHolesHP %~ insert h f $ out) full)

        onPlugged :: filling -> Text -> IncResult text filling
        onPlugged f =
            lit
                (fText f)
                (const here)
                (next (pluggedHolesHP %~ insert h f $ out) full)

        onEmpty :: Text -> IncResult text filling
        onEmpty inp =
            case toText <$> delimiter full hs r of
                Nothing ->
                    IncFail here inp $
                        "ambiguous hole "
                            <> show h
                            <> ": followed by another empty hole"
                Just d ->
                    scan
                        h
                        d
                        mid
                        ( \f ->
                            next
                                (filledHolesHP %~ insert h f $ out)
                                (emptyHole2Filled full h f)
                        )
                        []
                        inp

        -- Tentatively fill the hole with the text read so far.
        mid :: Text -> HExp text filling
        mid acc =
            runView ctx p (h : done) $
                either
                    (const $ emptyHolesHP %~ (h :) $ out)
                    (\f -> filledHolesHP %~ insert h f $ out)
                    (fillingParser acc)

    -- Incrementally read a hole filling up to the delimiter. Text known to
    -- be part of the filling is kept in reverse; text which may be the start
    -- of the delimiter is held back until more input arrives.
    scan
        :: Natural -- Hole being filled
        -> Text -- Delimiter
        -> (Text -> HExp text filling) -- Tentative view
        -> (filling -> Text -> IncResult text filling)
        -> [Text] -- Filling so far
        -> Text -- Input
        -> IncResult text filling
    scan h d mid k = go
      where
        go :: [Text] -> Text -> IncResult text filling
        go accs t
            | DT.null d =
                let accs' :: [Text]
                    accs' = t : accs
                 in IncPartial (mid (cat accs')) $ \more ->
                        if DT.null more
                            then finish (cat accs') DT.empty
                            else go accs' more
            | (pre, post) <- DT.breakOn d t
            , not (DT.null post) =
                finish (cat (pre : accs)) post
            | otherwise =
                let n :: Int
                    n = overlap t

                    sure, pending :: Text
                    (sure, pending) = DT.splitAt (DT.length t - n) t

                    accs' :: [Text]
                    accs' = sure : accs
                 in IncPartial (mid (cat accs')) $ \more ->
                        if DT.null more
                            then
                                IncFail (mid (cat accs')) pending $
                                    "unexpected end of input, expecting "
                                        <> show d
                            else go accs' (pending <> more)

        -- Length of the longest suffix of the input that is a proper prefix
        -- of the delimiter.
        overlap :: Text -> Int
        overlap t =
            let m :: Int
                m = min (DT.length d - 1) (DT.length t)
             in case filter
                    (\n -> DT.takeEnd n t `DT.isPrefixOf` d)
                    [m, m - 1 .. 1] of
                    (n : _) -> n
                    [] -> 0

        finish :: Text -> Text -> IncResult text filling
        finish filling rest =
            case fillingParser filling of
                Left err ->
                    IncFail
                        (mid filling)
                        (filling <> rest)
                        ("hole " <> show h <> ": " <> DT.unpack err)
                Right f -> k f rest

-- | The literal ending the filling of an empty hole followed by the given
-- holes and rest: the first non-empty literal. 'Nothing' if an empty or
-- undefined hole comes first; 'mempty' at the end of the expression.
delimiter
    :: forall text filling
     . (HoleFilling text filling)
    => HoleProps filling
    -> [Natural]
<<<<<<< HEAD
    -> (Natural -> Maybe filling)  -- ^ Plug function.
    -> IHExp text              -- ^ IHExp to plug.
    -> Maybe (IHExp text)
plugAllI toText hls f (ICompose chk i r)  
    | NL.head i `elem` hls = do
    chk' <- f (NL.head i)
    IChunk chk'' <- plugAllI toText hls f r
    return . IChunk $ chk <> toText chk' <> chk''
plugAllI _ _ _ (ICompose _ _ _) = Nothing
plugAllI _ _ _ t@(IChunk _) = return t
=======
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
>>>>>>> main

-- | Hole indices that occur more than once, ascending.
repeatedHoles :: HExp text filling -> [Natural]
repeatedHoles (HExp e _) =
    [i | (i : _ : _) <- L.group (L.sort (holeIndices e))]

-- | Empty holes, in order, that 'matchIncremental' reports as ambiguous:
-- no non-empty literal comes before the next empty hole. Exact when
-- 'repeatedHoles' is empty.
ambiguousHoles
    :: forall text filling
     . (HoleFilling text filling)
    => HExp text filling
    -> [Natural]
ambiguousHoles (HExp e hp) = go e
  where
    go :: IHExp text -> [Natural]
    go (IChunk _) = []
    go (ICompose _ hs r) = run (NL.toList hs) r <> go r

    run :: [Natural] -> IHExp text -> [Natural]
    run [] _ = []
    run (h : hs) r
        | isEmpty h && isNothing (delimiter hp hs r) = h : run hs r
        | otherwise = run hs r

    isEmpty :: Natural -> Bool
    isEmpty h = caseHole (h, hp) False True (const False) (const False)

-- | No repeated and no ambiguous holes.
isLinearDelimited
    :: (HoleFilling text filling) => HExp text filling -> Bool
isLinearDelimited e = L.null (repeatedHoles e) && L.null (ambiguousHoles e)

--------------------------------------------------------------------------------

-- | In the simplest form, a type @filling@ is a hole filling if it
-- can be converted into @text@, because values of type @filling@ will
-- ultimately plug the hole they are filling. Optionally, a parser from t`Text`
-- into @filling@ can be declared as well. This makes it easier to plug a custom
-- parser in for @text@ making use of the existing parsers for the various
-- instances of t`HExp`.
class (Monoid text, Eq text, Eq filling) => HoleFilling text filling where
    fillingToText :: filling -> text

    parseFilling :: Maybe (Text -> Either Text filling)
    parseFilling = Nothing

instance HoleFilling Text String where
    fillingToText :: String -> Text
    fillingToText = DT.pack

    parseFilling :: Maybe (Text -> Either Text String)
    parseFilling = Just $ Right . DT.unpack

instance HoleFilling String Text where
    fillingToText :: Text -> String
    fillingToText = DT.unpack

    parseFilling :: Maybe (Text -> Either Text Text)
    parseFilling = Just $ Right

instance HoleFilling Text Integer where
    fillingToText :: Integer -> Text
    fillingToText = DT.show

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
<<<<<<< HEAD
betweenHExp :: (ToHExp text filling a) 
            => HExp text filling     -- ^ Prefix expression
            -> HExp text filling     -- ^ Suffice expression
            -> a                     -- ^ Value to be converted into an expression
            -> HExp text filling
betweenHExp b a (toHExp->t) = b +> t +> a
=======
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
>>>>>>> main
