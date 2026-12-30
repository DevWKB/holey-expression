---
name: nightly-report
description: Read the latest make nightly logs of holeyexp (stack, cabal and wasm32 suites, three runs each) and report whether the run is green, which tree it tested, warnings, times against the previous nightly run, and covers that settle late. Use at the start of a session when logs/nightly/ holds a run newer than the handoff, or when asked how last night's run went.
---

# Nightly report

`make nightly` (`scripts/nightly.sh`) first pulls the branch from its
upstream (`git pull --ff-only`), then runs each suite `NIGHTLY_RUNS` times
(3 by default), one after another: stack, then a cabal build and the cabal
suite, then wasm32. Each night's logs are in `logs/nightly/<date>-<time>/`:
`summary.txt`, `pull.log`, `stack-<n>.log`, `cabal-build.log`,
`cabal-<n>.log` and `wasm-<n>.log`. This skill reads them and reports. It
runs no suite, and writes only findings to `.claude/plan.md`, as step 7
says.

Use `grep -a` on every log: a counterexample with random `Text` can hold
bytes that aren't valid UTF-8, and then plain `grep` silently finds
nothing. Quote every glob (zsh).

## 1. Find the run

```sh
ls -d logs/nightly/*/ | sort | tail -2
```

The last folder is the run to report on; the one before it, if any, is
the previous run for step 5. With no folder, say so and stop.

## 2. Is it green?

Read `summary.txt`. It is green when:

- its last line is `result: PASS`;
- every run line says `PASS`, and there is one for each of `pull`,
  `stack-1` … `stack-N`, `cabal-build`, `cabal-1` … `cabal-N` and
  `wasm-1` … `wasm-N`, with N its `runs per suite` (a line missing
  means the run was cut short: the machine slept or the script was
  stopped);
- every suite line shows `N examples, 0 failures` with the same N.

A `pull: FAIL` line means the branch wasn't brought up to date (no
network, a diverged branch, an uncommitted change in a pulled file, or ssh
wanting a passphrase): read `pull.log` and say why. The suites then tested
the local tree that `commit` names, and their own lines still say how it
did, but the night says nothing about the pushed commit.

The script marks a run FAIL on a non-zero exit, or when the log has no
`examples,` line, since an hspec run that matches nothing exits 0. A wasm
or cabal run with nothing to rebuild that shows `no example count`, while
its log shows the tests passing, is a script problem, not a test failure:
report it as such.

## 3. Which tree did it test?

Compare the summary's `commit` and `tree hash` with the current tree, by
the same commands the script uses, from the repo root:

```sh
git rev-parse --short HEAD
{ git diff HEAD
  git ls-files --others --exclude-standard -z | xargs -0 shasum
} | shasum | cut -d' ' -f1
```

If both match, the run speaks for the current tree. If not, say what
changed since (`git log --oneline <commit>..HEAD` and the summary's
`changed` list), and that the result speaks for the tree in the summary
only. Then name the tasks whose Done notes say "nightly pending" and whose
changes the tested tree held: those are now green (or failed).

## 4. Warnings

```sh
grep -aiE 'warning' logs/nightly/<run>/cabal-build.log
grep -aiE '^[^ ].*warning' logs/nightly/<run>/stack-1.log
```

Report each warning in project code (`src/`, `quickcheck/`, `test/`).
Stack's notes about Nix on the PATH and the linker's `-U` warning are
known, and not from this code.

## 5. Times

From the summary, each run's `Finished in` (hspec) and wall time, per
build. With a previous run, compare each build's times against it. The
script runs hspec with `--times --print-slow-items=20`, so each log
ends with the 20 slowest items, each with its full spec path and time:

```sh
sed -n '/^Slow spec items:/,$p' logs/nightly/<run>/stack-1.log
```

Compare those lists between the two nights, by path. Items under 1 ms
print no time; the others print `[✔] (14ms)` on their own line.

- A spec item more than 20% slower in every run of a build than in the
  previous night's is a finding: an unexpected slowdown is a bug, by the
  engineering rule. Name the item and its times.
- A slowdown that a task meant to cause (wider domains, more cases) is
  not a bug: say which task, from its Done notes.

## 6. Covers that settle late

A property with `checkCoverage` runs past 1000 tests until its coverage
settles:

This prints, for one log, each property that passed more than 1000
tests, with its count, most first:

```sh
grep -aB1 -E '\+\+\+ OK, passed [0-9]+ tests' logs/nightly/<run>/cabal-1.log \
  | awk '/\[✔\]/ {property = $0; next}
         /passed/ {match($0, /passed [0-9]+/)
                   testCount = substr($0, RSTART + 7, RLENGTH - 7)
                   if (testCount + 0 > 1000) print testCount, property}' \
  | sort -rn
```

Run it on every suite log. List each property that passed more than 1000
tests in any run, with its counts per run. One that settles late in every run is near a minimum: a
candidate for a biased generator branch, never for a lower minimum. Note
which ones a task in `.claude/plan.md` already covers.

## 7. Failures

For each failed run: the spec and property, the counterexample, the seed
(hspec prints `--seed` to rerun it), and whether the same property failed
in the other runs or builds. Record each as a finding in the
`.claude/plan.md` section that owns the code (or under Tooling), dated,
with the log path. Change no code: the user decides what follows.

## 8. Report

Briefly:

- **Run:** folder, the tree it tested, and whether that is the current
  tree.
- **Result:** green, or which runs failed and why.
- **Counts and times:** N per run; hspec and wall time per run, against
  the previous night's.
- **Warnings:** from step 4, or none.
- **Slowdowns:** from step 5, or none.
- **Late covers:** from step 6.
- **Tasks now green:** the "nightly pending" tasks this run covers.
