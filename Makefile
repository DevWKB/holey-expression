b build:
	stack build

t test:
	stack test

bt build-test:
	stack test --no-run-tests

d docs:
	stack haddock

cl clean:
	stack clean --full

# ghc-wasm-meta, pinned: wasm32-wasi-ghc 9.14.1, its cabal, and wasmtime.
WASM_TOOLCHAIN = github:haskell-wasm/ghc-wasm-meta/6e9d734da53488b229f9340ab90a96a26e2ea621\#all_9_14

# Builds and tests on GHC's wasm32 backend. A wasm build can't run the
# hspec-discover that cabal builds for it, so a native one comes from stack.
w wasm:
	stack build hspec-discover
	PATH="$$(dirname "$$(stack exec -- which hspec-discover)"):$$PATH" \
	nix shell '$(WASM_TOOLCHAIN)' --command sh -c \
	  'wasm32-wasi-cabal --builddir=dist-wasm build all && \
	   wasm32-wasi-cabal --builddir=dist-wasm test --test-wrapper=wasmtime'

# Builds the metatheory PDF. Undefined references fail the build.
metatheory:
	latexmk -pdf -Werror -halt-on-error -interaction=nonstopmode \
	  -outdir=docs/metatheory/build docs/metatheory/metatheory.tex

hackage: 
	rm -f dist-newstyle/*-docs.tar.gz
	rm -f dist-newstyle/sdist/*.tar.gz
	stack clean --full
	cabal build
	cabal sdist
	cabal v2-haddock --haddock-for-hackage --enable-doc lib:holeyexp