---
name: verify
description: Full check of holeyexp before closing a task - stack, cabal and wasm32 test runs, the metatheory and Rocq builds, warnings, fourmolu, 80 columns, cabal module lists; each build only when the change touches what it builds.
---

# Verify

Run from the repo root. Report each step as pass or fail, with output for
any failure. Don't fix anything without saying so.

Properties use `checkCoverage`, so one green run isn't enough. Steps 1 to
3 are three runs, one per build (stack, cabal, wasm32): each draws its own
random cases, so together they count as the three runs the global testing
rule asks for.

**Run only what the change touches.** First list the changed files, tracked
and untracked:

```sh
{ git diff --name-only HEAD; git ls-files --others --exclude-standard; }
```

Then run each step only when one of its files is in the list:

| Steps | Run when a file changed in |
|---|---|
| 1 to 3 (stack, cabal, wasm) and 6, 7 | `src/`, `quickcheck/`, `test/`, `holeyexp.cabal`, `cabal.project*`, `stack.yaml*`, `package.yaml`, `fourmolu.yaml`, `*.nix`, `flake.lock`, or the `Makefile` |
| 4 (metatheory) | `docs/metatheory/`, or the `Makefile` |
| 5 (Rocq) | `rocq/` (but not its generated files), or the `Makefile` |
| 8 (plan references) | always |

When no Haskell file feeds the suite, steps 1 to 3 are skipped together,
three runs and all: no run is needed, so no repeat is either. Report each
skipped step and why ("skipped: no file under `src/`, `quickcheck/` or
`test/` changed"). If unsure whether a file feeds a step, run it.

**Steps 1 to 3 run in the background.** Each takes minutes, so start all
three first, each with the Bash tool's `run_in_background` and its output
in a log in the session scratchpad. Do steps 4 to 8 meanwhile, and read
each result when its notification arrives; don't poll. They use separate
build folders (`.stack-work`, `dist-newstyle`, `dist-wasm`), so they can
run at once, but they share the machine: report each "Finished in" as
measured beside the others. This project rule overrides the global one
against backgrounding slow runs, for these three steps only.

1. **Stack, once.**
   ```sh
   stack test 2>&1 | grep -aE 'examples|Finished in'
   ```
   It must show `N examples, 0 failures`. Report "Finished in". Tests
   take as long as they take: there is no time limit.
2. **Cabal, once** (GHC 9.14.1, separate build dir):
   ```sh
   cabal build all 2>&1 | grep -iE "warning|error"
   cabal test --test-show-details=direct 2>&1 \
     | grep -aE 'examples|Finished in|Test suite'
   ```
   It must show `N examples, 0 failures`, with N equal to stack's count.
   Without `--test-show-details=direct`, a run with nothing to rebuild
   prints no count. Report any warning in a file you changed.
3. **wasm32, once** (GHC's wasm backend, where `Word` and `Int` are 32
   bits).
   ```sh
   make wasm 2>&1 | grep -aE 'examples|Finished in|Test suite|rror'
   ```
   It must show `N examples, 0 failures`, with N equal to stack's count, and
   `Test suite holey-expression-test: PASS`. Report "Finished in". A run
   that matches nothing (`0 examples`) also exits 0, so check N.
4. **Metatheory** (`docs/metatheory/metatheory.tex`) builds, with no
   errors or undefined references:
   ```sh
   make metatheory 2>&1 | tail -3; echo "exit=${pipestatus[1]}"
   ```
   It must show `exit=0`. latexmk's `-Werror` makes an undefined reference
   on the last pass, or a LaTeX error, exit 2.
5. **Rocq proofs** (`rocq/`) build, with no admitted proof and no
   assumption:
   ```sh
   make rocq 2>&1 | grep -aE 'ROCQ|Error|Warning|rocq/theories'
   echo "exit=${pipestatus[1]}"; sort rocq/.assumptions.out | uniq -c
   ```
   It must show `exit=0`, and only `Closed under the global context`, once
   per `Print Assumptions` in `rocq/Assumptions.v`. A proof error, an
   `Admitted` or `Axiom` in `rocq/theories`, or an axiom found by
   `Print Assumptions` (such as one from a Stdlib import) each exit 2.
6. **Changed Haskell files.** Take the list from
   `git diff --name-only HEAD -- '*.hs'` plus untracked `.hs` files
   (`git ls-files --others --exclude-standard -- '*.hs'`).
   - `fourmolu --mode check <files>`
   - `awk 'length > 80 {print FILENAME":"FNR": "length}' <files>`
   - If a file's imports changed, its import block follows
     `/import-style` (aligned columns, inside the fourmolu guards).
   - For each `where` and `let` binding added, check it has a type
     signature (by reading the diff).
   - Names follow `/naming-style` (term-level names, and short type
     names documented): run its check command,
     and read the diff.
7. **Module lists.** Every new module under `src`, `quickcheck` or `test`
   is listed in `holeyexp.cabal` (`exposed-modules` or `other-modules`),
   and every new test spec is in the test suite's `other-modules`.
8. **No plan references** in the changed files, tracked or not:
   ```sh
   ~/.claude/hooks/plan-reference-check.sh --changed
   { git diff --name-only HEAD; git ls-files --others --exclude-standard; } \
     | grep -v '^\.claude/\|^CLAUDE\.md$' \
     | xargs grep -nE 'P[0-9]+\.[0-9]+|R[0-9]+\.[0-9]+|\b[TLM][0-9]+\b'
   ```
   The hook must report nothing. The grep catches this repo's task ids,
   which the hook doesn't know (there is no
   `.claude/plan-references.conf`); every hit must be real text, not
   an id.
9. **Summary.** Example count of each of the three runs, failures,
   warnings, metatheory, Rocq, format, column and plan-reference results;
   each skipped step, with why.
