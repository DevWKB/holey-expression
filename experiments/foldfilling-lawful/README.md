# foldFilling: when is the fold it builds lawful?

## Question

`foldFilling step result rejection start` builds a `FillingFold` from a
state machine: `step` reads input, `result` is what a state makes, and
`rejection` says why a state is rejected for good. On this code, `step`
read whole chunks. When a chunk took the machine to a rejected state, the
fold ended at the longest text read that made a filling, or rejected,
and showed `result` and `rejection` of the state at the end of that
chunk.

The fold laws ask, among others, that chunking doesn't matter and that a
rejected fold's whole reading (`fillingSoFar`) is a `Left`. Which
machines give a lawful fold, and can `foldFilling` be changed so that
every machine does?

**Guesses, written down before running.**

1. First: fixing the outputs at the first rejected state would leave
   only two conditions on a machine. The step must read in turn, and a
   rejected state must stay rejected.
2. Then, after the review pointed out that those conditions still put
   the bug on users: if `foldFilling` takes a step per character, reads
   the characters itself and never steps a rejected state, the fold is
   lawful for every machine.

Run on 2026-12-18 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55). The code was that of commit `8d3ef66`, before `foldFilling`
took a step per character.

## Method

`probe.ghci` is a GHCi script. It loads the internals of
`Data.HoleyExp.FillingFoldsSpec`, so it reuses the suite's
`prop_foldLaws` (the six fold laws), `genFoldInput` and `genShortText`
without copying them. It defines:

- `foldChunks`: a copy of that code's `foldFilling`, with one change. A
  rejected fold's whole reading, and a rejected start's, is its reason.
- `foldByCharacter`: the candidate public builder. It takes a step per
  character, and builds on `foldChunks` with a chunk step that reads the
  characters in turn and never steps a rejected state.
- `TextMachine`: generated machines whose state is the text read. Each
  has a kind of rejection: past a limit or at a z, which stays; at
  exactly the limit, which goes away; or at odd lengths past the limit,
  which comes and goes. Its limit runs from -1 to 5. Its reason is fixed
  or echoes the text. Its result is the text at chosen lengths, rejected
  or not.
- `atMostThree`: every state's result is `Right` of its text, and a text
  of more than 3 characters is rejected with "too long".

The script then runs:

1. `prop_foldLaws` on folds of the generated machines and of
   `atMostThree`, built by that code's `foldFilling` with the step
   `(<>)`, and two traces of `atMostThree`.
2. The same, built by `foldByCharacter` with the step `DT.snoc`.
3. The matcher, on the schema `empty 1 +> "bc"`. The hole's machine
   takes any non-empty text and rejects exactly 2 characters. The input
   `abc` is fed pasted (one chunk) and typed (`a`, `b`, `c`), then
   ended, under each builder.

From the repo root, on that code:

```sh
stack ghci holeyexp:test:holey-expression-test \
  < experiments/foldfilling-lawful/probe.ghci
```

`logs/run.txt` holds the output from the first heading on, with GHCi's
prompts and the build lines removed.

## Results

1. **That code's `foldFilling` breaks the laws.**
   - On the generated machines it failed after 5 tests: a rejected start
     whose result is a `Right` breaks "a rejection is final".
   - On `atMostThree` it also failed after 5 tests. `abcde` read whole
     gave `Right "abcde"`, ended `("abc", "de")`; read as `abcd` and
     then `e`, it gave `Right "abcd"`, ended the same way.
2. **A step per character keeps the laws.** On the generated machines,
   `foldByCharacter` passed 5000 tests (94.86% read in pieces). On
   `atMostThree` it passed 3000. Both readings of `abcde` gave
   `Right "abcd"`, ended `("abc", "de")`: the fold stops at its first
   rejected state, `abcd`.
3. **Under that code, where a hole ended depended on how the input
   arrived.**

   | Builder | `abc` pasted | `a`, `b`, `c` typed |
   |---|---|---|
   | that code's `foldFilling` | `IncFail "$1(abc)bc" … "unexpected end of input, expecting \"bc\""` | `IncDone "$1(a)bc" ""` |
   | `foldByCharacter` | `IncDone "$1(a)bc" ""` | `IncDone "$1(a)bc" ""` |

## Findings

- The first guess was partly right: fixing the outputs at the first
  rejected state removes the conditions on `result` and on the reason.
  But the two conditions it leaves can't be checked, so they remain a
  trap for users.
- The second guess held on every machine tried. With a step per
  character, `foldFilling` reads the characters itself, so how the input
  is cut can't matter. It never steps a rejected state, so a rejection
  stays. A rejected fold shows its reason, so its whole reading is a
  `Left`.
- For incremental matching this means that pasted and typed input fill
  a hole alike, whatever the user's machine is.
- The library now does this. `foldFilling` takes a step per character.
  The internal `foldChunks` serves the three library folds that keep
  their text a chunk at a time (`wholeFold`, `spanFold` and
  `realFloatFold`), and they meet its two conditions. The suite's
  property "foldFilling over any machine" tests the new `foldFilling`
  against the same kinds of machine. On later code this script's
  `foldFilling` lines don't load, since the step's type has changed.
