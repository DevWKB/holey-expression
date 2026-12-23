# Does foldFilling's forcing of states show?

## Question

`foldFilling` forces each state it reaches with `seq`. The metatheory's
lemma `lem:fold-filling-visited` (a machine's fold depends only on the
states it visits) assumes that every state the machine visits converges:
evaluating it to weak head normal form finishes. Is that hypothesis
needed? If a machine's step diverges, does its fold differ from that of a
machine whose functions agree with it at the states it visits?

**Guess, written down before running.** Yes. After reading "a", the
machine whose step always diverges has a fold that diverges, while its
copy over `Int`, with step `const 0`, shows `Left "none"`.

Run on 2026-12-23 on an aarch64-darwin machine, with stack's GHC 9.10.3
(lts-24.55), on top of commit `4efe226`.

## Method

`run.ghci` builds two folds with `foldFilling`:

- `divergentFold`: the machine whose step is always `error "divergent
  step"`, whose result is always `Left "none"`, and which never rejects;
- `copyFold`: the same result and rejection over `Int`, with the step
  `const 0`.

It reads "a" with each, and evaluates the filling so far. For the first,
it catches the error that evaluating raises.

```sh
stack ghci holeyexp:lib < experiments/divergent-step/run.ghci 2>&1 \
  | sed -E 's/^(ghci> )+//' | grep -aE '^(Left|Right)'
```

## Results

`logs/run.txt`:

```
Left divergent step
Left "none"
```

The first line is the caught error: the divergent machine's filling so
far diverges. The second is the copy's filling so far.

## Conclusion

The guess holds. The two machines agree at every state the divergent
machine visits, except that its state after "a" diverges, and their folds
differ. So `lem:fold-filling-visited` needs its hypothesis that every
visited state converges. This is the counterexample the metatheory gives
for it.
