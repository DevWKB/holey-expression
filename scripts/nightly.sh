#!/bin/sh
# First pulls the branch from its upstream (git pull --ff-only), so that
# the night tests the latest pushed commit; a failed pull is a failed run,
# and the suites then test the local tree. Then runs each test suite
# several times, one after another: stack (GHC
# 9.10.3), then cabal (GHC 9.14.1), then wasm32 under wasmtime. Each suite
# runs NIGHTLY_RUNS times (3 by default), and cabal's build runs once
# before its tests, so that its warnings have a log of their own. Each run
# writes its own log to logs/nightly/<date>-<time>/, and a failed run
# doesn't stop the next. summary.txt records the tree tested and, for each
# run, whether it passed, its exit status, example count, hspec time and
# wall time. Exits 1 if any run failed. Started by `make nightly`, from the
# repo root; leave the tree alone until it ends.
set -u

# How many times each suite runs.
runCount=${NIGHTLY_RUNS:-3}
# The folder of this night's logs.
runFolder="logs/nightly/$(date +%Y-%m-%d-%H%M)"
# The one-page result: the tree tested, then a line per run.
summaryFile="$runFolder/summary.txt"
# Becomes 1 when any run fails.
anyFailed=0

mkdir -p "$runFolder"

# Runs a command with its output in the named log, and sets exitStatus,
# wallSeconds and logFile for the caller.
runLogged() {
    logName=$1
    shift
    logFile="$runFolder/$logName.log"
    startSeconds=$(date +%s)
    "$@" > "$logFile" 2>&1
    exitStatus=$?
    wallSeconds=$(($(date +%s) - startSeconds))
}

# Records one run in the summary: its verdict (PASS or FAIL), exit status,
# details, and wall time. A FAIL sets anyFailed.
recordRun() {
    verdict=$1
    details=$2
    if [ "$verdict" = FAIL ]; then
        anyFailed=1
    fi
    echo "$logName: $verdict, exit $exitStatus, $details," \
        "wall $wallSeconds s" >> "$summaryFile"
}

# Records the last logged run as PASS on a zero exit and FAIL otherwise,
# with the given details.
recordExit() {
    if [ "$exitStatus" -eq 0 ]; then
        recordRun PASS "$1"
    else
        recordRun FAIL "$1"
    fi
}

# Runs a build once. It fails on a non-zero exit.
runBuild() {
    runLogged "$@"
    recordExit build
}

# Runs a test suite once. It fails on a non-zero exit, and also when no
# "N examples" line is printed: an hspec run that matches nothing exits 0.
runSuite() {
    runLogged "$@"
    # The last example count and hspec time the log shows, if any.
    exampleLine=$(grep -a 'examples, ' "$logFile" | tail -n 1)
    finishedLine=$(grep -a '^Finished in' "$logFile" | tail -n 1)
    if [ "$exitStatus" -eq 0 ] && [ -n "$exampleLine" ]; then
        verdict=PASS
    else
        verdict=FAIL
    fi
    recordRun "$verdict" \
        "${exampleLine:-no example count}, ${finishedLine:-no hspec time}"
}

# Runs a test suite runCount times, logging run n as <prefix>-n.
runRepeated() {
    logPrefix=$1
    shift
    runNumber=1
    while [ "$runNumber" -le "$runCount" ]; do
        runSuite "$logPrefix-$runNumber" "$@"
        runNumber=$((runNumber + 1))
    done
}

# Brings the branch up to date with its upstream, so the night tests the
# latest pushed commit. --ff-only never makes a merge commit: a branch that
# has diverged, or a pull that would overwrite uncommitted changes, fails
# and leaves the tree as it was. BatchMode makes ssh fail rather than wait
# for a passphrase or a host-key answer that nobody is there to give. The
# variables go through env because a prefix assignment on a shell function
# call doesn't behave the same in every sh. The verdict is recorded after
# the summary's header, which this pull must come before.
runLogged pull env GIT_SSH_COMMAND="ssh -o BatchMode=yes" \
    GIT_TERMINAL_PROMPT=0 git pull --ff-only

# The tree under test: the commit, the changed files, and a hash of the
# uncommitted diff and of the untracked files' contents, so that a later
# session can tell whether the tree has changed since. logs/ is ignored by
# git, so this night's logs don't count.
{
    echo "commit: $(git rev-parse --short HEAD)"
    echo "tree hash: $( {
        git diff HEAD
        git ls-files --others --exclude-standard -z | xargs -0 shasum
    } | shasum | cut -d' ' -f1)"
    echo "runs per suite: $runCount"
    echo "changed:"
    git status --short
    echo "runs:"
} > "$summaryFile"

recordExit pull

# hspec's options for every run: each item's time, and the 20 slowest
# items with their full spec paths, so that nights can be compared.
hspecOptions="--times --print-slow-items=20"

runRepeated stack stack test --ta "$hspecOptions"
runBuild cabal-build cabal build all
runRepeated cabal cabal test --test-show-details=direct \
    --test-options="$hspecOptions"
runRepeated wasm make wasm TEST_OPTIONS="$hspecOptions"

echo "result: $([ "$anyFailed" -eq 0 ] && echo PASS || echo FAIL)" \
    >> "$summaryFile"
exit "$anyFailed"
