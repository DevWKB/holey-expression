# holeyexp on GHC's wasm32 backend: number folds and a 32-bit `Word`

## Question

Does holeyexp build with GHC's WebAssembly backend (wasm32-wasi), and does
its test suite pass there? On wasm32, `Word` and `Int` are 32 bits, while
every native build so far had 64-bit ones.

Run on 2026-12-17, on an aarch64-darwin machine, against the commit before
the fix described below.

## Toolchain

- ghc-wasm-meta commit `6e9d734da53488b229f9340ab90a96a26e2ea621` (GitHub
  mirror, 2026-12-13), Nix flake output `all_9_14`.
- `wasm32-wasi-ghc` 9.14.1.20261206, its cabal 3.18.2.0, wasmtime 51.0.1.
- The wasm cabal store is `~/.ghc-wasm/.cabal`.

## Steps and results

Each step ran in a copy of the repo (`git archive HEAD`), with the toolchain
on `PATH`. Logs are in `logs/`. The home folder is shown as `~`, and the
temporary working folder as `<scratchpad>`.

| Step | Command | Result | Log |
|---|---|---|---|
| Toolchain | `nix build 'github:haskell-wasm/ghc-wasm-meta/6e9d734…#all_9_14'` | already in the Nix store | `01` |
| Library | `wasm32-wasi-cabal build lib:holeyexp` | builds, no warnings | `02` |
| Generators | `wasm32-wasi-cabal build holeyexp:quickcheck` | builds | `03` |
| Tests | `wasm32-wasi-cabal build test:holey-expression-test` | fails: "could not execute: hspec-discover" | `04` |
| Probe 1 | the same, with a native `hspec-discover` (stack's) on `PATH` | every test module compiles; linking fails: `unable to find library -lHSrts-1.0.3_thr` | `05` |
| Probe 2 | also without `-threaded -with-rtsopts=-N` | builds and links | `06` |
| Run | `wasmtime holey-expression-test.wasm`, three times | 235 examples, 12, 13 and 12 failures; 3–4 s each | `07` |

Findings:

- **`hspec-discover`.** cabal builds a `build-tool-depends` executable for
  the target. The store held `hspec-discover.wasm`, which cannot run as
  GHC's preprocessor.
- **The threaded runtime.** It doesn't exist on wasm32, so `-threaded` fails
  at link time.
- **The failures are all in number reading.**
  - They hit `naturalFold`, `integerFold`, `boundedFold @Int` and `@Word`,
    `decimalFold`, and the `Natural` and `Integer` round trips.
  - The unit test "Long numbers: Integer, across blocks" read
    `9999999999999999999` as `2313682943`.
  - "an index up to maxBound" failed: `parseHExp "$4294967296()"` gave hole
    index 0 instead of failing.

## Cause

`Data.HoleyExp.FillingFolds` read decimal digits in blocks of 19 held in a
`Word`, on the assumption that any 19 digits fit in 64 bits. In a 32-bit
`Word`, a block of more than 9 digits wraps silently. The hole-index parser
reads with `boundedFold @HoleIndex`, so an index above `maxBound` wrapped to
a smaller index instead of being rejected.

A native build can't show this, because there a 19-digit block always
fits.

## Fix and results after it

- The digit block is a `Word64`, which has the same width on every target.
- In `holeyexp.cabal`, these apply only when not on wasm32:
  - `-threaded -with-rtsopts=-N`;
  - `build-tool-depends: hspec-discover`. A wasm32 build takes a native
    `hspec-discover` from `PATH`, as `make wasm` arranges.

With the fix:

| Step | Result | Log |
|---|---|---|
| `wasm32-wasi-cabal build all` | builds, no warnings | `08` |
| `wasm32-wasi-cabal test --test-wrapper=wasmtime`, three times | 235 examples, 0 failures; 2.8–3.9 s each | `09` |

The native builds (stack, GHC 9.10.3; cabal, GHC 9.14.1) also pass, and
their test binary still uses the threaded runtime.

## The native suite now guards the block width

The suite was run three times natively against each of two mutations of
`FillingFolds.hs`:

| Mutation | Result |
|---|---|
| block held in a `Word32` (the 32-bit case, natively) | caught 3 of 3: 21 failures, including "an index up to maxBound" |
| `blockDigits = 20` (overflows even a `Word64`) | caught 3 of 3: 12 failures |

## How a run reports failure

`wasmtime <test binary>`, `wasm32-wasi-cabal test --test-wrapper=wasmtime`
and `make wasm` all exit non-zero when a test fails, and 0 when every test
passes. A filter that matches nothing (`0 examples`) also exits 0, so check
the example count.
