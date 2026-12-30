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

# Options for the wasm32 test binary, such as hspec's --times; none by
# default.
TEST_OPTIONS ?=

# Builds and tests on GHC's wasm32 backend. A wasm build can't run the
# hspec-discover that cabal builds for it, so a native one comes from stack.
# The test output is shown as it runs (--test-show-details=direct), so that
# a run with nothing to rebuild still prints its example count.
w wasm:
	stack build hspec-discover
	PATH="$$(dirname "$$(stack exec -- which hspec-discover)"):$$PATH" \
	nix shell '$(WASM_TOOLCHAIN)' --command sh -c \
	  'wasm32-wasi-cabal update && \
	   wasm32-wasi-cabal --builddir=dist-wasm build all && \
	   wasm32-wasi-cabal --builddir=dist-wasm test --test-wrapper=wasmtime \
	     --test-show-details=direct \
	     $(if $(TEST_OPTIONS),--test-options="$(TEST_OPTIONS)")'

# How many times make nightly runs each suite.
NIGHTLY_RUNS ?= 3

# Runs each suite NIGHTLY_RUNS times, one after another, for an overnight
# check (scripts/nightly.sh); the logs go to logs/nightly/. caffeinate, when
# there is one, keeps a Mac awake until it ends.
n nightly:
	NIGHTLY_RUNS=$(NIGHTLY_RUNS) \
	$$(command -v caffeinate >/dev/null && echo caffeinate -i) \
	  sh scripts/nightly.sh

# Builds the Rocq proofs and checks they rest on nothing: no admitted proof
# or axiom in the sources, and Print Assumptions finds no assumption. The
# target is phony, since it shares its name with the rocq folder.
.PHONY: rocq
rocq:
	cd rocq && rocq makefile -f _RocqProject -o Makefile.rocq
	$(MAKE) -C rocq -f Makefile.rocq
	! grep -rnwE 'Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture' rocq/theories
	cd rocq && rocq compile -Q theories HoleyExp Assumptions.v > .assumptions.out
	test -s rocq/.assumptions.out
	! grep -vx 'Closed under the global context' rocq/.assumptions.out

# Builds the metatheory PDF. Undefined references fail the build.
metatheory:
	latexmk -pdf -Werror -halt-on-error -interaction=nonstopmode \
	  -outdir=docs/metatheory/build docs/metatheory/metatheory.tex

# Builds the sdist and the Hackage docs tarball of the main library. It
# starts from an empty dist-newstyle: Haddock leaves the pages of modules
# it no longer documents, and they would ship in the tarball. The
# quickcheck sublibrary's docs can't go in, since cabal packs one
# library's docs per tarball.
hackage:
	cabal clean
	stack clean --full
	cabal build
	cabal sdist
	cabal v2-haddock --haddock-for-hackage --enable-doc lib:holeyexp
