{- |
Module      : HExp
Description : Holey Expressions
Copyright   : (c) Harley Eades, 2026
              (c) W⋊B, 2026
Maintainer  : harley@harleyeades.com

Holey expressions correspond to a monoid with two kinds of elements: i. chunks
and ii. holes. The former correspond to chunks of "text" which we leave
abstract, and the latter correspond to placeholders for values that will
eventually be translated into "text".

Suppose we have a monoid \((\mathsf{Txt},\otimes,\mathsf{e})\), where we call
elements of \(\mathsf{Txt}\) __text__. Furthermore, suppose we have a set
\(\mathsf{Fill}\) which we call its elements __fillings__.

We define the collection of __holey expressions__ to be:

\[
\mathsf{HExp}(\mathsf{Txt},\mathsf{Fill}) =
\Pi(\mathsf{Txt} + (\mathbb{N} \times \mathsf{Fill}_{\mathsf{?}}))
\]

We call elements of \( \mathbb{N} \times \mathsf{Fill}_{\mathsf{?}} \)
__holes__, and denote __filled holes__ by \($(i,f)\) and __empty holes__ by
\($(i,\mathsf{?})\). Lastly, composition of expressions, elements of
\(\mathsf{HExp}\), is concatenation of products denoted by
\(e_1 * \cdots * e_i \);
note that we leave injections implicit to make the expression more readable.

__Chunks__ are the pieces of text that sit between holes. It's quite simple to
define the function
\(\mathsf{chunk}(t) = t : \mathsf{HExp}(\mathsf{Txt},\mathsf{Fill})\). We
will leave the application of \(\mathsf{chunk}\) implicit.

Let's consider a few abstract example expressions:

1. \( t_1 * $(1,\mathsf{?}) * t_2 * $(2,\mathsf{?}) \), has chunks
   \(\{t_1,t_2\}\) and two empty holes indexed by \(1\) and \(2\).
2. \( t_1 * $(5,f_5) * $(3,\mathsf{?}) * t_2 * $(7,f_7) \), has chunks
   \(\{t_1,t_2\}\) and one empty holes indexed by \(3\) and two filled holes
   index by \(5\) whose filling is \(f_5\) and \(7\) whose filling is
   \(f_7\).

Now if we choose some concrete sets for \(\mathsf{Txt}\) and \(\mathsf{Fill}\)
then we can create more interesting expressions:

1. \(123 * $(1,?) * 456 * $(2,5) : \mathsf{HExp}(\mathbb{N},\mathbb{N})\), where
    \((\mathbb{N},0,+)\) is the monoid for \(\mathsf{Txt}\)
2. \(\text{"Hi, my name is "} * $(1,?) : \mathsf{HExp}(\Sigma^*,\Sigma^*)\),
   where \((\Sigma^*,\circ)\) is the monoid of words over the English
   alphabet.
3. \($(1,?) * \text{":"} * $(2,?) * \text{":"} * $(3,?)\)
   \(: \mathsf{HExp}(\Sigma^*,\mathbb{N})\), where
   \((\Sigma^*,\circ)\) is the monoid of words over
   \(\Sigma = \mathbb{N} \cup \{\text{":"}\}\).
    This could represent time.

Holey expressions are ultimately meant to be translated into \(\mathsf{Txt}\) by
filling in all of their holes. This implies that we must require the existence
of a function \(p : \mathsf{Fill} \to \mathsf{Txt} \). There are two operations
on holes: i. plugging a hole (replacing it with a filling) and ii. filling a
hole (placing a filling inside the hole).

Plugging a hole amounts to defining a function
\(\mathsf{plug} : \mathbb{N} \times \mathsf{Fill}_\mathsf{?}\)
\(\to \mathsf{Fill}_\perp\)
that chooses which filling to replace the hole with; note that this is a partial
function, and is defined per-expression. Then plugging an expression corresponds
to the function:
\[
\Pi(\mathsf{id} + (\mathsf{plug};p_\perp)) :
\mathsf{HExp}(\mathsf{Txt},\mathsf{Fill}) \to \mathsf{Txt}_\perp.
\]
If the plug function is defined for all holes in the input expression, then the
above composition will indeed yield a text (an element of \(\mathsf{Txt}\)).

Filling a hole is a bit more simple, and requires the definition of a function
\(\mathsf{place} : \mathsf{Fill}_\mathsf{?} \to \mathsf{Fill}_\mathsf{?}\)
that simply updates the filling in the hole. Then filling an expression
corresponds to the function:
\[
\Pi(\mathsf{id} + (\mathsf{id} \times \mathsf{place})) :
\mathsf{HExp}(\mathsf{Txt},\mathsf{Fill}) \to
\mathsf{HExp}(\mathsf{Txt},\mathsf{Fill}).
\]

Each one of these concepts map to a corresponding item in this module.

The holey expressions type, @exp :: t`HExp` text filling@, abstracts
over \(\mathsf{Txt}\) and \(\mathsf{Fill}\) using type variables @text@ and
@filling@. We enforce that @filling@ can be translated to @text@ using the type
class @`HoleFilling` text filling@. This requires that there is a function
@`fillingToText` :: filling -> text@.

There are four main combinators for creating holey expressions:

1. @`chunk` :: text -> t`HExp` text filling@ is a piece of @text@ that
sits between the holes in an expression;
2. An empty hole, @`empty` :: t`HoleIndex` -> t`HExp` text filling@,
   informally denoted @$i()@, simply corresponds to a natural number that acts
   as its index; and
3. a filled hole,
   @`filled` :: t`HoleIndex` -> filling -> t`HExp` text filling@, are
   also indexed by a natural number, but now contain a filling that /may/
   replace the hole when it's converted into a @text@; and
4. a plugged hole,
   @`plugged` :: t`HoleIndex` -> filling -> t`HExp` text filling@, has
   been replaced by the text of its filling, but keeps its index.

When @text@ is a monoid, then we can compose chunks and holes together using the
sequential composition @`(+>)` :: t`HExp` text filling -> t`HExp` text filling
-> t`HExp` text filling@.

== Kinds of holes

An index can occur any number of times in an expression, and it is exactly
one kind of hole: empty, filled or plugged. When two composed expressions
share an index, the right one decides its kind and filling. 'plug' plugs an
empty hole, and 'commit' plugs a filled hole with the filling already in it.

== Equality

'==' compares normal forms: consecutive empty holes in a run are merged, and
hole indices are equal up to a one-to-one renaming. 'normalize' does that
merge on the expression itself and keeps its indices.

== Rendering

'render' gives the text of an expression once every hole has text, and
'FilledAs' says whether a filled hole has the text of its filling.
'renderWith' is total: the caller gives a text for each hole that has none.

== Matching

An expression is also a schema. 'matchIncremental' reads text against it, a
piece at a time: chunks, filled holes and plugged holes are matched
literally, and the text of each empty hole is read by the instance's
'fillingFold'. A hole's filling ends at the first occurrence of the literal
that follows it. A t'FillingFold' reads a filling a chunk at a time, so each
step of a match costs only the new input, and a filling that can never be
valid fails the match as soon as it is read.

Matching is structural. It respects '==' on every schema with no ambiguous
hole, repeated indices included. Two such schemas that are '==' differ only
by a one-to-one renaming of their indices, and they match alike, up to the
hole a failure names, when each hole is read by the fold of the hole it pairs
with: 'matchIncremental' reads them all by the same fold. 'ambiguousHoles'
names the holes that break this: @$1()$2()a@ is ambiguous, though '==' to
@$1()a@. Match @'normalize' schema@ to read a stretch of empty holes in a run
as one hole. 'isLinearDelimited' checks a stricter condition: no ambiguous
hole, and no index repeated ('repeatedHoles').

Concrete examples are more interesting when we actually instantiate @text@ and
@filling@. For several using t`Data.Text.Text` as the @text@, see
"Data.HoleyExp.Text".
-}
module Data.HoleyExp.HExp (
    -- * Holey Expressions

    -- | The patterns 'Empty', 'Chunk' and 'Compose'
    -- match an expression's first chunk and hole run.
    HExp (Empty, Chunk, Compose),
    HoleIndex,
    TextLike (..),
    HoleFilling (..),
    ToHExp (..),

    -- * Combinators

    -- | The following combinators are the interface to
    -- holey expressions. First, there are three
    -- combinators for holes:
    --
    -- 1. Empty holes:
    --
    -- > empty 1
    --
    -- 2. Filled holes:
    --
    -- > filled 1 f
    --
    -- 3. Plugged holes:
    --
    -- > plugged 1 f
    --
    -- where @f@ is some hole filling of type @filling@.
    -- A hole index can occur any number of times, and
    -- each index is exactly one of empty, filled or
    -- plugged. When composed expressions share an
    -- index, the right one decides its kind and filling.
    --
    -- Secondly, we have a combinator for chunks of
    -- @text@:
    --
    -- > chunk t
    --
    -- where @t@ is some element of @text@.
    --
    -- Then we build larger expressions using
    -- composition:
    --
    -- > e1 +> e2 +> ... +> ei
    --
    -- for some expressions @e1,e2,...,ei@. This
    -- composition is associative, but non-commutative.
    empty,
    filled,
    plugged,
    chunk,
    (+>),

    -- * Plugging Holes

    -- | Holes can be either filled or plugged. The
    -- former simply places a value of type @filling@
    -- into the hole, but doesn't replace the hole. The
    -- latter, replaces the hole altogether with the
    -- value. There are two combinators for filling a
    -- hole: a destructive one 'update', and a
    -- non-destructive one 'place'. Finally,
    -- 'plugAll' plugs every hole the function is defined for.
    -- 'plugSome' is like 'plugAll', but leaves a hole
    -- empty where the function is undefined instead of
    -- failing. 'commit' plugs a filled hole with the
    -- filling already in it, and 'commitAll' does this
    -- for every filled hole.
    plug,
    plugAll,
    plugSome,
    commit,
    commitAll,
    update,
    place,
    fillingInHole,
    holePlug,

    -- * Rendering

    -- | 'render' gives the text of an expression whose
    -- holes are all plugged, and 'Nothing' otherwise.
    -- 'FilledAs' says whether a filled hole gives the
    -- text of its filling. 'renderWith' is total: it
    -- shows a text chosen by the caller for each hole
    -- 'render' would give no text for.
    FilledAs (..),
    render,
    renderWith,

    -- * Incremental Matching

    -- | 'matchIncremental' matches input against an
    -- expression used as a schema, one chunk of input
    -- at a time. Each step gives an 'IncResult': more
    -- input is needed, the schema is matched, or the
    -- match failed. Use 'feedIncremental' to give it
    -- more input, and 'finishIncremental' to signal the
    -- end of input. 'incSchema' gives the whole schema
    -- with the holes matched so far filled in, and
    -- 'incPrefix' the part of the schema matched so far.
    -- 'matchIncrementalWith' takes a t'FillingFold' for
    -- each hole, by its index, instead of using
    -- 'fillingFold'. 'isLinearDelimited' says a schema
    -- has no repeated hole index and no ambiguous empty
    -- hole; 'repeatedHoles' and 'ambiguousHoles' name
    -- the offending holes.
    IncResult (..),
    matchIncremental,
    matchIncrementalWith,
    feedIncremental,
    finishIncremental,
    incSchema,
    incPrefix,
    repeatedHoles,
    ambiguousHoles,
    isLinearDelimited,

    -- * Filling Folds

    -- | A t'FillingFold' reads a hole's filling a
    -- chunk at a time. Build one with 'foldFilling'
    -- from a step per character, with 'wholeFold' from a
    -- parser of a whole filling (O(n) each time its
    -- result is looked at), or use 'textFold'.
    -- 'rejectedFold' is for a hole that takes no
    -- filling. A fold says where its filling ends
    -- ('fillingEnded'), and 'fillingStopped' says whether it
    -- has rejected or ended. 'runFold' and 'parseFilling' read
    -- a whole text.
    FillingFold,
    fillingSoFar,
    fillingRejected,
    fillingEnded,
    fillingStopped,
    foldMore,
    foldFilling,
    wholeFold,
    textFold,
    rejectedFold,
    runFold,
    parseFilling,

    -- * Hole Properties
    allHoles,
    emptyHoles,
    filledHoles,
    pluggedHoles,
    numberOfEmptyHoles,
    numberOfFilledHoles,
    numberOfPluggedHoles,

    -- ** Deprecated
    unfilledHoles,
    numberOfUnfilledHoles,

    -- * Equality
    (==>),
    normalize,

    -- * Useful Helpers
    sepHExpsBy,
    betweenHExp,
    chunkToText,

    -- * Debugging
    showAST,
    printAST,
) where

{- FOURMOLU_DISABLE -}
-- The instances of the number fillings.
import Data.HoleyExp.FillingFolds ()
import Data.HoleyExp.HExpInternal
{- FOURMOLU_ENABLE -}
