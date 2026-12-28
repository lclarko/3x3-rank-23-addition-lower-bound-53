"""Regenerate all four list inclusions. Use an empty destination and check the exit status."""

import argparse
import ast
import hashlib
import math
import re
import shutil
import subprocess
import time
from collections import Counter, defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without optimization. Assertions are essential.")
here = Path(__file__).resolve().parent
formal = here.parent / "proof"
names = ["mkspace", "starts", "marks", "high_gen", "filter", "wires"]
official = "7cf2e071cb52d18cf2d9cc040c967b0945f8bb83904407dc37c344cd8dc1263d"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def lean_sources(path):
    data = (path / "SOURCES.sha256").read_bytes()
    assert sha(data) == official
    sources = {}
    for row in data.decode("ascii").splitlines():
        h, n = row.split("  ")
        assert re.fullmatch(r"[A-Za-z0-9_/]+\.lean", n)
        assert n not in sources and not n.startswith("/") and not (path / n).is_symlink()
        b = (path / n).read_bytes()
        assert h == sha(b)
        sources[n] = b.decode()
    assert len(sources) == 448
    return sources


def read(sources, out=None):
    def src(name):
        return sources["Mission53/" + name + ".lean"]

    rows = ast.literal_eval(
        src("Original")
        .split("def rows : List BoundRow := ")[1]
        .split("def Inputs")[0]
        .replace("⟨", "(")
        .replace("⟩", ")")
    )
    assert len(rows) == 496 and rows[-1][1] == []
    assert "∀ x ∈ [511,504,455,384,320,256], 2 ≤ occupancy [x] u" in src("Orbit305")
    for i, (idx, b, lb, cap) in enumerate(rows):
        assert i == idx and len(b) <= 9 and all(0 < x < 512 for x in b)
    if out is not None:
        with (out / "geom/conditions.in").open("x") as f:
            for i, b, lb, cap in rows:
                print(i, len(b), lb, *b, file=f)
        assert (
            digest(out / "geom/conditions.in")
            == "60850ea4b78780cdb206626c899b0b756b764de3ac40dca88f5b6f81a6fbfced"
        )
    goals = [set() for _ in range(4)]
    for group, m in [("Short", 0), ("Extras", 0), ("Triples", 1), ("Doubles", 2), ("Direct", 3)]:
        blocks = (
            src(group)
            .split("def " + group + " : List (List Nat) := [")[1]
            .split("]")[0]
            .split(", ")
        )
        assert blocks == sorted(
            n.split("/")[-1][:-5] for n in sources if n.startswith("Mission53/Compact/" + group)
        )
        i = 0
        for j, block in enumerate(blocks):
            assert block == group + str(j).zfill(4)
            raw = (
                src("Compact/" + block)
                .split("def " + block + " : List Nat := ")[1]
                .split("theorem")[0]
            )
            for entry in ast.literal_eval(raw):
                assert type(entry) is int and 0 <= entry < 2**401 and entry % (2**32) == i
                w = tuple((entry >> (32 + 9 * k)) & 511 for k in range(23))
                i += 1
                if m == 2:
                    assert w[-1] == 1
                    w = w[:-1]
                assert min(w) > 0 and w == tuple(sorted(w)) and w not in goals[m]
                goals[m].add(w)
    four = tuple(
        ast.literal_eval(
            src("FourTests")
            .split("def exceptionWords : List Nat :=")[1]
            .split("theorem")[0]
            .strip()
        )
    )
    assert len(four) == 23 and tuple(sorted(four)) == four and four not in goals[3]
    goals[3].add(four)
    assert list(map(len, goals)) == [47569, 730, 92, 30595]
    if out is not None:
        with (out / "checks/high.txt").open("x") as f:
            for w in sorted(goals[3]):
                print(*w, file=f)
    return rows, goals


def limits(out, rows):
    with (out / "checks/orbits.tsv").open() as f:
        for line, (i, b, r, c) in zip(f, rows, strict=True):
            j, orb, stab, ordinary, triple, short = map(int, line.split())
            assert i == j and 56448 == orb * stab and c == triple
            assert ordinary == (min(2, c) if len(b) == 1 else c)
            assert short == (c - 1 if b else 0)


def tag(w):
    hist = Counter(w)
    return (
        sum(x for x in hist if x.bit_count() == 1),
        min((x for x, n in hist.items() if n >= 3), default=0),
        tuple(sorted(x for x, n in hist.items() if n >= 2)),
    )


# Comparisons are made after generation. No starting set or list of survivors
# is supplied to the recursive programs. Digests check order and diagnostics.
COUNTS = (400035, 309, 414)
EMPTY = (398984, 301, 411)
KEYS = (
    "b1a2bc0f41f8f669d4de12b2fc799e1246d12514c8148856061ee3c63839d4fd",
    "f547d04e7eeb3be1f3bedc7d0a72dd8a9bac054adb773514ed7a163352436517",
    "03a993083558cf08686deb59bc8a3e60a7aeba33d6fb6713f1026ca0dd89a333",
)
DIAGNOSTICS = (
    "3679c7ba222a221652ed865ca5831e4b37ade3742584ad644533f6366838fe23",
    "c9fae7f1b98b0d057cd5877aa8a57336d43a31eceaf6cb68e249f31ab1eaa771",
    "382113de266f57b457a4f5cc621bdd6839649fdbf5c6477645808f47d386c2aa",
)
MARKS = "718e8a8d6d70ef3bcb770e8ae5cb905b36d4b2261afc7d314615bc1d5ca70a37"
HIGH = "497521e2a7ba3b1d676bde64552aa80a60d8079881e19fbd625a108c81b09d97"
RAW = "ff62c26b15bf96531109fd915df33a570848ea40837c141311d73dd8050f5d51"


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def numbers(fields):
    assert all(x.isascii() and x.isdecimal() for x in fields)
    return tuple(map(int, fields))


def stamp(raw, before):
    assert re.fullmatch(r"[0-9]+(?:\.[0-9]+)?(?:e[+-]?[0-9]+)?", raw)
    x = float(raw)
    assert math.isfinite(x) and x >= before
    return x


def low_row(k, rec, i, m, last):
    assert k.endswith("\n") and rec.endswith("\n")
    index, grid, triple, pool, need, *d = numbers(k.split())
    assert index == i and 1 <= len(d) <= (5 if m == 0 else 3)
    assert d == sorted(set(d)) and 0 < d[0] <= d[-1] < 512
    assert triple in d if m == 1 else triple == 0
    assert all(x.bit_count() != 1 or x & grid for x in d)
    assert need == (22 if m == 2 else 23) - grid.bit_count() - sum(
        2 + (x == triple) - (x.bit_count() == 1) for x in d
    )
    assert 0 <= pool <= 502 and 0 <= need <= 13
    full, *vals, timestamp = rec.rstrip("\n").split("\t")
    assert full == k[:-1]  # includes the triple, also on empty cases
    visits, ends, count, helpers, pruned, misses = nums = numbers(vals)
    assert visits >= ends >= count and visits > 0 and misses > 0
    return (grid, triple, tuple(d)), nums, stamp(timestamp, last)


def low_footer(text, mode, n, total, last, grids):
    assert text.endswith("\n")
    *lines, final = text.splitlines()
    assert len(lines) == len(grids)
    t = 0
    for line, grid in zip(lines, grids, strict=True):
        word, x, at, tm = line.split()
        assert (word, x, at) == ("grid", str(grid), "at")
        t = stamp(tm, t)
    end, *values, tm, policy = final.split()
    assert (end, policy) == ("complete", "min-target-max-helper")
    assert numbers(values) == (mode, 0, n, n, *total)
    stamp(tm, max(t, last))


def payload(lists, i, key, count, expected):
    found = []
    for _ in range(count):
        line = lists.readline()
        assert line.endswith("\n")
        addr, *w = numbers(line.split())
        assert addr == i and tag(w) == key
        found.append(tuple(w))
    assert found == sorted(expected), (i, key)


def check_low(out, m, goal, log):
    expected = defaultdict(set)
    for w in goal:
        expected[tag(w)].add(w)
    keyfile = out / f"geom/keys-{m}.txt"
    assert digest(keyfile) == KEYS[m]
    stream = out / f"low{m}"
    n = COUNTS[m]
    totals = [0] * 6
    last = empty = 0
    checksum = hashlib.sha256()
    prev, grids = None, []
    with (
        keyfile.open() as keys,
        stream.with_suffix(".tsv").open() as report,
        stream.with_suffix(".out").open() as lists,
    ):
        for i, k, rec in zip(range(n), keys, report, strict=True):
            key, nums, last = low_row(k, rec, i, m, last)
            assert prev is None or prev < key
            if not grids or grids[-1] != key[0]:
                grids.append(key[0])
            prev = key
            checksum.update((" ".join(map(str, (i, key[0], *nums))) + "\n").encode())
            totals = [a + b for a, b in zip(totals, nums, strict=True)]
            empty += nums[2] == 0
            payload(lists, i, key, nums[2], expected.pop(key, ()))
        assert lists.read() == ""
    low_footer(log, m, n, totals, last, grids)
    assert not expected and totals[2] == len(goal) and empty == EMPTY[m]
    assert checksum.hexdigest() == DIAGNOSTICS[m]
    print(
        "checked mode",
        m,
        "keys",
        n,
        "empty",
        empty,
        "visits",
        totals[0],
        "leaves",
        totals[1],
        "distinct lists",
        totals[2],
        flush=True,
    )


def high_footer(text, records, nodes, forced, last):
    assert text.endswith("\n")
    lines = text.splitlines()
    assert [x for x in lines if x.startswith("analytic")] == ["analytic 111"]
    *prefix, tm = lines[-1].split()
    assert (
        prefix
        == (
            "complete 0 736 computed 735 analytic 1 records "
            f"{records} nodes {nodes} forced {forced} time"
        ).split()
    )
    stamp(tm, last)


def check_high(out, log):
    doubled = out / "checks/least-doubled.txt"
    assert digest(doubled) == MARKS
    keys = [numbers(x.split()) for x in doubled.read_text().splitlines()]
    assert Counter(x[0] for x in keys) == dict(
        enumerate((3, 12, 37, 96, 156, 200, 238, 210, 88), 1)
    )
    keys = [x[1:] for x in keys if x[0] >= 6]
    assert len(keys) == 736
    visits = forces = records = empty = last = 0
    checksum = hashlib.sha256()
    with (out / "high.tsv").open() as f:
        for i, line in zip((j for j in range(736) if j != 111), f, strict=True):
            assert line.endswith("\n")
            fields = line.split()
            k, d, size, nodes, forced, n = numbers(fields[:6])
            last = stamp(fields[6], last)
            words = numbers(fields[7:])
            assert i == k and len(words) == d + size and words[:d] == keys[i]
            assert (
                size <= 124 and len(set(words)) == len(words) and 0 < min(words) <= max(words) < 512
            )
            assert (nodes > 0) == (size >= 23 - 2 * d) and n <= nodes
            assert nodes or not forced
            empty += n == 0
            records += n
            visits += nodes
            forces += forced
            # The order of equally urgent demands may change across C++ libraries.
            checksum.update((" ".join(map(str, (k, d, size, n, *words))) + "\n").encode())
    assert checksum.hexdigest() == HIGH
    assert (empty, records) == (670, 7497752)
    assert digest(out / "high.bin") == RAW
    high_footer(log, records, visits, forces, last)
    print("checked high rows 735 empty", empty, "raw lists", records, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new destination outside this companion")
    parser.add_argument("--cxx", required=True, help="C++20 compiler executable")
    parser.add_argument("--seconds", type=int, required=True, help="elapsed time limit in seconds")
    args = parser.parse_args()
    start = time.monotonic()
    out = args.out.resolve()
    assert not out.exists() and args.seconds > 0 and not out.is_relative_to(here.parent.parent)
    compiler = shutil.which(args.cxx)
    assert compiler
    compiler = str(Path(compiler).absolute())
    sources = lean_sources(formal)
    inputs = {
        s: (here / s).read_bytes() for s in ["space.hpp", "cover.py", *(t + ".cpp" for t in names)]
    }
    out.mkdir()
    assert shutil.disk_usage(out).free > 4 * 2**30
    for d in ("geom", "checks", "src", "logs"):
        (out / d).mkdir()
    for s, b in inputs.items():
        print(sha(b), s, flush=True)
        (out / "src" / s).write_bytes(b)

    def run(label, *cmd):
        elapsed = time.monotonic() - start
        remain = args.seconds - elapsed
        print(f"{elapsed:.2f}s", label, *cmd, flush=True)
        if remain <= 0:
            raise TimeoutError(label)
        if shutil.disk_usage(out).free < 2**30:
            raise OSError("disk reserve")
        path = out / f"logs/{label}.txt"
        with path.open("xb") as log:
            result = subprocess.run(
                cmd,
                cwd=out,
                stdin=subprocess.DEVNULL,
                stdout=log,
                stderr=subprocess.STDOUT,
                timeout=remain,
            )
        text = path.read_text()
        if text:
            print(text[-550:].strip(), flush=True)
        result.check_returncode()
        return text

    run("compiler", compiler, "--version")
    rows, goals = read(sources, out)
    for name in names:
        run(
            "build-" + name,
            compiler,
            "-std=c++20",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Wpedantic",
            "src/" + name + ".cpp",
            "-o",
            name,
        )
    run("mkspace", "./mkspace")
    limits(out, rows)
    counts = run("starts", "./starts")
    assert [x for x in counts.splitlines() if x.startswith("mode ")] == [
        "mode 2 raw 1282 normalized 414",
        "mode 1 raw 1341 normalized 309",
        "mode 0 raw 1759748 normalized 400035",
    ]
    for m in range(3):
        assert digest(out / f"geom/keys-{m}.txt") == KEYS[m]
    marks = run("marks", "./marks")
    assert (
        marks.splitlines()[-1].split()[:-1]
        == "size 10 tried 44176 passed 0 orbits 0 seconds".split()
    )
    high = run("high", "./high_gen", "0", "736", "high")
    check_high(out, high)
    filtered = run("filter", "./filter")
    assert filtered.strip() == "high keys 735 raw 7497752 all-cap images 228582 Lean records 30595"
    for mode in (1, 2, 0):
        label = f"low{mode}"
        log = run(label, "./wires", str(mode), "0", str(COUNTS[mode]), label)
        check_low(out, mode, goals[mode], log)
    assert lean_sources(formal) == sources
    for s, b in inputs.items():
        assert b == (out / "src" / s).read_bytes() == (here / s).read_bytes()
    elapsed = time.monotonic() - start
    if elapsed > args.seconds:
        raise TimeoutError("final comparison")
    print("PASS four finite inclusions by fresh generation, seconds", round(elapsed, 2), flush=True)
    print(
        "Review the coverage argument and implementation separately from the kernel and cited bounds."
    )


if __name__ == "__main__":
    main()
