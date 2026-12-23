# holeyexp

[![Hackage](https://img.shields.io/hackage/v/holeyexp.svg)](https://hackage.haskell.org/package/holeyexp)
[![License BSD-3](https://img.shields.io/badge/license-BSD3-brightgreen.svg)](http://opensource.org/licenses/BSD-3-Clause)

Holes for any monoid. A holey expression is a sequence of chunks, which are
elements of a monoid such as `Text`, and holes. Each hole has a natural-number
index, and is one of three kinds:

- **empty**: nothing in it yet;
- **filled**: it holds a value, but is still a hole;
- **plugged**: it has been replaced by its value's text, and keeps its index.

You can fill and plug holes and render the result as text. You can print and
parse expressions in a small `$i(f)` syntax. You can also use an expression
as a schema, and match text against it.

- [Building](#building)
- [Building expressions](#building-expressions)
- [Filling, plugging and rendering](#filling-plugging-and-rendering)
- [The `$i(f)` syntax](#the-if-syntax)
- [Matching](#matching)
- [Debugging](#debugging)
- [QuickCheck](#quickcheck)
- [Documentation](#documentation)

## Building

```
cabal build all && cabal test
stack build && stack test
make wasm   # GHC's WebAssembly backend (wasm32-wasi), through Nix
```

holeyexp is also tested on GHC's WebAssembly backend (wasm32-wasi), where
`Word` and `Int` are 32 bits. `make wasm` builds it with a pinned
ghc-wasm-meta Nix flake and runs the tests under wasmtime; it needs Nix,
and stack for a native `hspec-discover`.

To use the library, add `holeyexp` to `build-depends`. For the QuickCheck
generators, add `holeyexp:quickcheck` as well.

## Building expressions

The examples use `Data.HoleyExp.Text` and `OverloadedStrings`.
`chunk`, `empty i` and `filled i f` build the parts, and `+>` (or `<>`)
composes them. A string literal is a chunk.

```
ghci> :set -XOverloadedStrings
ghci> import Data.HoleyExp.Text
ghci> let e = "Dear " +> empty 1 +> ", order " +> filled 2 "#42" +> " shipped." :: HExp Text Text
ghci> e
Dear $1(), order $2(#42) shipped.
ghci> (emptyHoles e, filledHoles e)
([1],[2])
```

When two composed expressions share a hole index, the right one decides the
hole's kind and filling. Equality (`==`) is up to a renaming of hole indices.

## Filling, plugging and rendering

`update` and `place` put a value in a hole. `plug` replaces an empty hole with
a value, and `commit` and `commitAll` plug filled holes with the value already
in them. `plugAll` and `plugSome` plug many holes at once.

`render` gives the text once every hole has text. With `FilledAsPlugged`, a
filled hole counts as its value; with `FilledAsHole`, it counts as a hole.
`renderWith` is total: you choose the text of each hole that has none.

```
ghci> plug e 1 "Ada"
Just Dear Ada, order $2(#42) shipped.
ghci> plug e 1 "Ada" >>= render FilledAsPlugged
Just "Dear Ada, order #42 shipped."
ghci> plug e 1 "Ada" >>= render FilledAsHole
Nothing
ghci> plug e 1 "Ada" >>= render FilledAsHole . commitAll
Just "Dear Ada, order #42 shipped."
ghci> import qualified Data.Text as T
ghci> renderWith FilledAsHole (\i -> "<hole " <> T.pack (show i) <> ">") e
"Dear <hole 1>, order <hole 2> shipped."
```

## The `$i(f)` syntax

`show` prints an expression, and `parseHExp` reads it back. An empty hole is
`$i()`, and a filled hole is `$i(f)`. A chunk escapes `$` and `\` with `\`; a
filling escapes `$`, `(`, `)` and `\`.

```
ghci> "a$b" +> filled 1 "x)y" :: HExp Text Text
a\$b$1(x\)y)
ghci> parseHExp "a\\$b$1(x\\)y)" :: Either Text (HExp Text Text)
Right a\$b$1(x\)y)
```

A filling is read by its type's `parseFilling`. `Text` takes the text as it
is, `Int` an optional `-` and digits, and `Double` what `show` prints.

```
ghci> parseHExp "Lift $1(-3) kg" :: Either Text (HExp Text Int)
Right Lift $1(-3) kg
ghci> parseHExp "Lift $1(1.0e-2) kg" :: Either Text (HExp Text Double)
Right Lift $1(1.0e-2) kg
```

## Matching

An expression is also a schema. `matchIncremental` reads text against it, a
piece at a time. Chunks, filled holes and plugged holes are matched as they
are, and the text of each empty hole is read by the filling type's
`FillingFold`. An empty hole's text ends where the text that follows it in the
schema begins.

```
ghci> let schema = "add " +> empty 1 +> " sets of " +> empty 2 :: HExp Text Int
ghci> finishIncremental (matchIncremental schema "add 3 sets of 10")
IncDone "add $1(3) sets of $2(10)" ""
```

The input can come in pieces. `incSchema` shows the whole schema with the
holes matched so far filled in, `incPrefix` shows the part of the schema
matched so far, and `feedIncremental` gives more input.

```
ghci> let r = matchIncremental schema "add 3 se"
ghci> incSchema r
add $1(3) sets of $2()
ghci> incPrefix r
add $1(3)
ghci> finishIncremental (feedIncremental r "ts of 10")
IncDone "add $1(3) sets of $2(10)" ""
```

A failure names the hole. A `FillingFold` reads a filling a piece at a time,
so a filling that can never be valid fails the match as soon as it is read,
before its delimiter arrives:

```
ghci> finishIncremental (matchIncremental schema "add x sets of 10")
IncFail "add $1() sets of $2()" "add $1()" "x sets of 10" "hole 1: unexpected 'x', expecting '-' or a digit"
ghci> matchIncremental schema "add 1x"
IncFail "add $1() sets of $2()" "add $1()" "1x" "hole 1: unexpected 'x', expecting a digit"
```

Each character of a filling is read once, so a step of the match costs only
the new input, however long the filling grows. `matchIncrementalWith` takes
a fold for each hole, by its index; `rejectedFold` is for a hole that takes
no filling. `foldFilling` builds one from a state machine that reads a
character at a time, and the fold it builds keeps the fold laws whatever
the machine does; `wholeFold` wraps a parser of a whole filling, which
reads the filling again each time its result is looked at.

GHC can crash while it infers the type of a `foldFilling` state. Give the
type with a type application to prevent this; the state is the first type
argument:

```haskell
foldFilling @IntReading readCharacter result rejection IntStart
```

Matching is structural. It respects `==` on every schema with no ambiguous
hole, repeated indices included. Two such schemas that are `==` differ only by
a one-to-one renaming of their indices, and they match alike when each hole
is read by the fold of the hole it pairs with, up to the hole a failure
names. `ambiguousHoles` names the holes that break this: `$1()$2()a` is
ambiguous, though `==` to `$1()a`. Match `normalize schema` to read such a
stretch of empty holes as one hole. `isLinearDelimited` checks a stricter
condition: no ambiguous hole, and no hole index repeated (`repeatedHoles`).

```
ghci> isLinearDelimited schema
True
ghci> let loose = empty 1 +> empty 2 +> "a" :: HExp Text Int
ghci> isLinearDelimited loose
False
ghci> ambiguousHoles loose
[1]
```

## Debugging

`showAST` and `printAST` show the raw structure of an expression and its holes.

```
ghci> printAST ("Hi " +> empty 1 +> "!" :: HExp Text Text)
HExp
  (ICompose "Hi " (1 :| [])
    (IChunk "!"))
  (MkHProps
    { _emptyHolesHP = [1]
    , _filledHolesHP = fromList []
    , _pluggedHoleHP = fromList []
    })
```

## QuickCheck

The public sublibrary `holeyexp:quickcheck` has the module
`Test.QuickCheck.HExp`: generators such as `genHExp`, `genReachable` and
`genLinearDelimited`, and an `Arbitrary` instance for `HExp`.

```
ghci> import Test.QuickCheck
ghci> import Test.QuickCheck.HExp (genReachable)
ghci> quickCheck (forAll genReachable (\x -> x +> mempty === (x :: HExp Text Text)))
+++ OK, passed 100 tests.
ghci> quickCheck (\x -> x <> mempty == (x :: HExp Text Text))
+++ OK, passed 100 tests.
```

## Documentation

The full API documentation is on [Hackage](https://hackage.haskell.org/package/holeyexp).
The source is on [GitHub](https://github.com/DevWKB/holey-expression).

## License

BSD-3-Clause. See [LICENSE.md](LICENSE.md).
