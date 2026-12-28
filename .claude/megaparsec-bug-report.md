# Number parsers silently return wrong values where `Word` is 32 bits (10.0.0)

In megaparsec 10.0.0, `decimal`, `binary`, `octal`, `hexadecimal` and
`float` return wrong numbers on platforms where `Word` has 32 bits, such as
GHC's wasm32 backend. The parse succeeds, so nothing signals the error.
9.8.3 is not affected.

## To reproduce

```haskell
module Main (main) where

import Data.Void (Void)
import Text.Megaparsec (Parsec, parseMaybe)
import Text.Megaparsec.Char.Lexer qualified as L

main :: IO ()
main = do
  print (maxBound :: Word)
  print (parseMaybe (L.decimal :: Parsec Void String Integer) "4294967296")
  print (parseMaybe (L.decimal :: Parsec Void String Integer) "12345678901234567890")
  print (parseMaybe (L.float :: Parsec Void String Double) "0.6767261870611452")
  print (parseMaybe (L.binary :: Parsec Void String Integer) ('1' : replicate 32 '0'))
  print (parseMaybe (L.octal :: Parsec Void String Integer) "40000000000")
  print (parseMaybe (L.hexadecimal :: Parsec Void String Integer) "100000000")
```

| Parser and input | Expected | 10.0.0 on wasm32 |
|---|---|---|
| `decimal`, `4294967296` | `4294967296` | `0` |
| `decimal`, `12345678901234567890` | `12345678901234567890` | `21124549330` |
| `float`, `0.6767261870611452` | `0.6767261870611452` | `4.024851452e-7` |
| `binary`, 2^32 | `4294967296` | `0` |
| `octal`, `40000000000` | `4294967296` | `0` |
| `hexadecimal`, `100000000` | `4294967296` | `0` |

The same program prints the expected values with 9.8.3 on wasm32, and with
10.0.0 on 64-bit aarch64-darwin.

This is not the documented lack of range checks (#478): the results here are
an `Integer` and a `Double`, which can hold every one of these values.

## Cause

`digitsToInteger` in `Text.Megaparsec.Lexer` accumulates digits in a `Word`,
and takes "how many digits always fit in a `Word`" as an argument. Its
callers, in both `Text.Megaparsec.Char.Lexer` and
`Text.Megaparsec.Byte.Lexer`, pass limits that hold only for a 64-bit
`Word`: 19 decimal, 64 binary, 21 octal and 16 hexadecimal digits. A 32-bit
`Word` holds 9, 32, 10 and 8, so longer numbers wrap around.

The function was added in #634, and `master` still has it as of 2026-12-27.

## Possible fix

Accumulating in a `Word64` keeps the current limits correct on every
platform. That means changing `Word` to `Word64` in:

- the type of `digitsToInteger` and the `Acc` type, in
  `Text.Megaparsec.Lexer`;
- `digitValue` and `hexDigitValue`, in `Text.Megaparsec.Char.Lexer` and
  `Text.Megaparsec.Byte.Lexer`.

With that change to 10.0.0, the program above prints the expected values on
wasm32. I have not run megaparsec's test suite or benchmarks with it.

The alternative is to work out the limits from `finiteBitSize (0 :: Word)`.

## Environment

- megaparsec 10.0.0 (affected) and 9.8.3 (not affected)
- wasm32: GHC 9.14.1.20261206 from ghc-wasm-meta, run with wasmtime
- 64-bit: GHC 9.14.1, aarch64-darwin

I only tested wasm32. Other targets with a 32-bit `Word`, such as i386, arm
and the JavaScript backend, should behave the same way.
