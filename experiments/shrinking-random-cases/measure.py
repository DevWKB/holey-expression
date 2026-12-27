"""How much smaller are failing cases with shrinking, and what does it cost?

Plants three bugs, one at a time, in a copy of the repository, and runs
properties that catch them, with shrinking and without. The README gives the
question, the method and the results. Run from the repository root, with an
empty folder for the copy:

    python3 experiments/shrinking-random-cases/measure.py <empty folder>
"""

import re
import statistics
import subprocess
import sys
from pathlib import Path

# The library's internals and its folds, from the copy's root.
MATCHER_FILE = "src/internal/Data/HoleyExp/HExpInternal.hs"
FOLDS_FILE = "src/public/Data/HoleyExp/FillingFolds.hs"

# Each bug: its name, the file it is planted in, the code it replaces, the
# code it puts there, and the properties to run, by hspec's match text.
BUGS = [
    (
        "listFold hands back one character too few after 3 items",
        FOLDS_FILE,
        "fillingEnded = Just (items, concatReversed handedBack)",
        "fillingEnded = Just (items, (if length items >= 3 then DT.drop 1"
        " else id) (concatReversed handedBack))",
        ["listFold over any lawful fold"],
    ),
    (
        "a literal read in pieces skips a character after 3 are read",
        MATCHER_FILE,
        "want' = DT.drop (DT.length input) want",
        "want' = DT.drop (DT.length input + (if DT.length seen' >= 3"
        " && not (DT.null input) then 1 else 0)) want",
        [
            "a delimited schema matches with no ambiguous hole",
            "the matcher recovers fillings",
            "ambiguousHoles agrees with the matcher",
            "a rejecting fold fails the match",
        ],
    ),
    (
        "a filling read in 3 or more pieces loses a handed-back character",
        MATCHER_FILE,
        "onFilling parsed handedBack\n",
        "onFilling parsed (if length fillingParts' >= 3 then"
        " DT.drop 1 handedBack else handedBack)\n",
        [
            "an empty hole read in pieces",
            "the matcher recovers fillings",
            "a rejecting fold fails the match",
        ],
    ),
]

# The seeds each property runs with.
SEEDS = range(1, 11)


def copy_repository(copy_dir):
    """Copy what a build needs of the working tree's tracked files."""
    listed_files = subprocess.run(
        ["git", "ls-files", "-z", "--", ".", ":!docs", ":!rocq", ":!.claude",
         ":!experiments"],
        check=True, capture_output=True,
    ).stdout
    archive = subprocess.run(
        ["xargs", "-0", "tar", "cf", "-"],
        input=listed_files, check=True, capture_output=True,
    ).stdout
    subprocess.run(
        ["tar", "xf", "-", "-C", copy_dir], input=archive, check=True
    )


def built_binary(copy_dir):
    """Build the copy's tests, and return the path of the test binary."""
    subprocess.run(
        ["stack", "build", "--test", "--no-run-tests"],
        cwd=copy_dir, check=True, capture_output=True,
    )
    return next(
        found
        for found in Path(copy_dir, ".stack-work/dist").rglob(
            "holey-expression-test"
        )
        if found.is_file()
    )


def failing_case(test_binary, property_label, seed, extra_options):
    """Run a property; return its failing case and time, or None.

    The case is the text hspec prints between the line that says how the
    property failed and the line that says how to rerun it.
    """
    output = subprocess.run(
        [test_binary, "-m", property_label, f"--seed={seed}", "--no-color",
         *extra_options],
        capture_output=True,
    ).stdout.decode("utf-8", "replace")
    failure = re.search(
        r"(?:Falsified|Falsifiable)[^\n]*\n(.*?)\n\s*To rerun use", output,
        re.DOTALL,
    )
    seconds = re.search(r"Finished in ([0-9.]+) seconds", output)
    if failure is None or seconds is None:
        return None
    shown_case = "\n".join(
        line.strip() for line in failure.group(1).splitlines()
    ).strip()
    return shown_case, float(seconds.group(1))


def report(test_binary, property_label):
    """Print a property's failing cases without shrinking, then with it."""
    print(f"  {property_label}")
    for way, extra_options in [
        ("without", ["--qc-max-shrinks=0"]),
        ("with", []),
    ]:
        failures = [
            failure
            for seed in SEEDS
            if (failure := failing_case(
                test_binary, property_label, seed, extra_options
            )) is not None
        ]
        if not failures:
            print(f"    {way:8} no failure")
            continue
        lengths = [len(shown_case) for shown_case, _ in failures]
        times = [seconds for _, seconds in failures]
        print(
            f"    {way:8} failed {len(failures)}/{len(SEEDS)};"
            f" characters shown: median {statistics.median(lengths):.0f},"
            f" largest {max(lengths)};"
            f" seconds: median {statistics.median(times):.2f},"
            f" longest {max(times):.2f}",
            flush=True,
        )
        if way == "with":
            smallest = min((shown_case for shown_case, _ in failures), key=len)
            print("    smallest case:")
            print("\n".join(f"      {line}" for line in smallest.splitlines()))


def main():
    """Plant each bug in turn, run its properties, and restore the file."""
    copy_dir = sys.argv[1]
    copy_repository(copy_dir)
    for bug_name, file_name, old_code, new_code, property_labels in BUGS:
        file_path = Path(copy_dir, file_name)
        original_text = file_path.read_text()
        if original_text.count(old_code) != 1:
            raise SystemExit(f"{file_name} no longer holds: {old_code}")
        file_path.write_text(original_text.replace(old_code, new_code))
        print(bug_name, flush=True)
        test_binary = built_binary(copy_dir)
        for property_label in property_labels:
            report(test_binary, property_label)
        file_path.write_text(original_text)


main()
