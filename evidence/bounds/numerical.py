"""Compare the cited restrictions and check the finite obstruction certificates.

No search outputs are used. This file neither proves the cited ranks nor
certifies that every necessary list was generated.
"""

import argparse
import ast
import csv
import hashlib
import math
import re
import zipfile
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")
K = Path(__file__).resolve().parents[1]
M = K / "proof/Mission53"
paper = (K.parent / "reading/manuscript.tex").read_text()


def expand_ranges(spec):
    result = []
    for term in spec.split(","):
        k, *rest = map(int, term.strip().split("--"))
        assert len(rest) <= 1 and (not rest or rest[0] > k)
        result.extend(range(k, rest[0] + 1) if rest else (k,))
    return result


def span(xs):
    s = {0}
    for a in xs:
        s |= {a ^ b for b in s}
    return s


def orth(xs):
    return {i for i in range(512) if all((i & x).bit_count() % 2 == 0 for x in xs)}


def matmul(a, b):
    bits = 0
    for i, k in product(range(3), repeat=2):
        for j in range(3):
            bits ^= ((a >> (3 * i + j)) & (b >> (3 * j + k)) & 1) << (3 * i + k)
    return bits


def tr(x):
    return sum(((x >> (3 * i + j)) & 1) << (3 * j + i) for i, j in product(range(3), repeat=2))


@cache
def rank(x):
    return len(span([(x >> k) & 7 for k in [0, 3, 6]])).bit_length() - 1


def source(n):
    return (M / (n + ".lean")).read_text()


def literal(text):
    return ast.literal_eval(
        text.replace("⟨", "(").replace("⟩", ")").replace("true", "True").replace("false", "False")
    )


def provenance():
    with RR.open("rb") as f:
        assert (
            hashlib.file_digest(f, "sha256").hexdigest()
            == "1ddce8accb9c6fe7d9d8246c48dcb9d955a2e22de4317c231352a42314e37fb0"
        )
    with RR.open("rb") as f:
        assert hashlib.file_digest(f, "md5").hexdigest() == "c72def5ec5a272b3a60f6a43b2f99066"
    with zipfile.ZipFile(RR) as z, (R / "checks/rr-members.sha256").open("w") as rec:
        assert len(z.namelist()) == len(set(z.namelist()))

        def get(n):
            p = "lb22_zenodo/" + n + ".lean"
            b = z.read(p)
            print(hashlib.sha256(b).hexdigest(), p, sep="  ", file=rec)
            return b.decode().splitlines()

        wang = get("FullTable_02_Wang")
        results = get("FullTable_03_Theorems")
        for n in [
            "FullTable_01_Defs",
            "FullTable_02_Defs",
            "FullTable_02_Theorems",
            "FullTable_03_Defs",
            "aux/aux_FullTable_01",
            "aux/aux_FullTable_03_Table",
            "aux/aux_FullTable_08c2f_c2f/C2S487",
            "aux/aux_FullTable_08e488_e488/E8S488",
        ]:
            get(n)
    reps = literal("\n".join(line.split("--")[0] for line in wang[12:520]).split(":=")[1])
    assert len(reps) == 496
    names = {}
    ranklb = [None] * len(reps)
    for k, x in enumerate(results, 1):
        if x.startswith("theorem "):
            th = "FullTable." + x.split()[1]
        for typ, i, v in re.findall(
            r"(TableAtLeast|TableExactly)\s*\(conditions_of_element\s+(\d+)\)\s+(\d+)", x
        ):
            i = int(i)
            assert i not in names and i < 496
            ranklb[i] = int(v)
            names[i] = (k, th, typ)
    assert None not in ranklb
    actual = literal(
        source("Original").split("def rows : List BoundRow := ")[1].split("def Inputs")[0]
    )
    assert len(actual) == 496
    keys = literal(source("CoverTable").split("def cited : List Nat := ")[1].splitlines()[0])
    keys.remove(321)
    assert keys == sorted(set(keys)) and len(keys) == 167 and not {303, 321, 492, 495} & set(keys)
    assert "def sources : List Nat := cited.erase 321" in source("QTransfer")
    cited = list(csv.reader((K / "bounds/cited167.tsv").read_text().splitlines(), delimiter="\t"))[
        1:
    ]
    for row, i in zip(cited, keys, strict=True):
        j, d, r, basis, bline, tline, name, which = row
        assert (int(j), int(d), int(r), list(map(int, basis.split(",")))) == (
            i,
            len(reps[i]),
            ranklb[i],
            reps[i],
        )
        assert literal(wang[int(bline) - 1].split("--")[0].strip().rstrip(",")) == reps[i]
        assert (int(tline), name, which) == names[i]
    assert (
        Counter(names[i][2] for i in keys) == {"TableExactly": 134, "TableAtLeast": 33}
        and len({names[i][1] for i in keys}) == 12
    )
    print(
        "Source components",
        Counter(names[i][2] for i in keys),
        "theorems",
        len({names[i][1] for i in keys}),
    )
    print("Release theorem projection", sorted(Counter(names[i][1] for i in keys).items()))
    spaces = []
    out = []
    for i, (v, r) in enumerate(zip(reps, ranklb, strict=True)):
        s = span(v)
        t = orth(v)
        assert len(s) == 1 << len(v) and len(s) * len(t) == 512 and orth(t) == s
        spaces.append(s)
        cap = 23 - r
        if i == 18:
            assert r == 9 and v == [1, 2, 4, 8, 16, 32]
            cap = 12
        if i in [28, 88, 91, 92, 248, 249, 410]:
            assert r >= 13 and {1, 2, 4} <= s
            cap -= 1
        if not v:
            cap = 0
        assert actual[i] == (i, v, r, cap)
        out.append(" ".join(map(str, [i, len(v), r, *v])))
    data = ("\n".join(out) + "\n").encode()
    assert (
        hashlib.sha256(data).hexdigest()
        == "60850ea4b78780cdb206626c899b0b756b764de3ac40dca88f5b6f81a6fbfced"
    )
    (R / "geom/conditions.in").write_bytes(data)
    print(
        "496 ordered lower bounds, bases, annihilators, double annihilators, Lean caps verified",
        hashlib.sha256(data).hexdigest(),
    )
    assert spaces[321] & orth(reps[321]) == {0, 170}
    print("321 intersection with its annihilator", sorted(spaces[321] & orth(reps[321])))
    # Match the ranges printed in the paper with the actual citations.
    body = paper.split(r"\label{cited}")[1].split(r"\bottomrule")[0].split(r"\midrule")[1]
    selected = []
    for row in body.strip().splitlines():
        dim, count, spec = row.rstrip("\\").split("&")
        ids = expand_ranges(spec)
        assert int(count) == len(ids) and all(len(reps[i]) == int(dim) for i in ids)
        selected += ids
    assert selected == keys
    return reps, ranklb, spaces, keys


def graph(reps, lb, spaces, keys):
    gl = [i for i in range(512) if rank(i) == 3]
    assert len(gl) == 168
    frames = literal(source("Points").split("def gl : List (Nat × Nat) := ")[1].split("]")[0] + "]")
    assert [x for x, y in frames] == gl and all(
        matmul(x, y) == matmul(y, x) == 273 for x, y in frames
    )

    def moved(i, p, q, t):
        return span(matmul(matmul(gl[p], tr(x) if t else x), tr(gl[q])) for x in reps[i])

    rules = {}
    for path in sorted((M / "Cores").glob("Step*.lean")):
        raw = path.read_text().split("List Rule := ")[1].split("theorem")[0]
        for i, ts in literal(raw):
            assert i not in rules and i not in keys
            rules[i] = ts
    moves = [(i, j, p, q, int(t)) for i, ts in rules.items() for j, p, q, t in ts]
    listed = [
        tuple(map(int, row.split()))
        for row in (K / "bounds/transports.tsv").read_text().splitlines()[1:]
    ]
    assert len(moves) == 2003 and moves == listed
    dep = {i: set() for i in keys}
    kcount = Counter()
    assert rules.pop(0) == [] and lb[0] == 0
    dep[0] = set()
    for i, ts in rules.items():
        union = set()
        s = 0
        for j, p, q, t in ts:
            assert 0 <= j < i and 0 <= p < 168 and 0 <= q < 168 and type(t) is bool
            W = moved(j, p, q, t)
            assert spaces[i] <= W and len(W) == len(spaces[j])
            union |= W
            s += lb[j]
        if len(ts) == 1:
            assert s >= lb[i]
            kcount["inclusion"] += 1
        else:
            assert len(ts) > 1 and len(union) == 512 and s > (len(ts) - 1) * (lb[i] - 1)
            kcount["cover"] += 1
        if i in {303, 492}:
            print(
                "cover",
                i,
                "target",
                lb[i],
                "terms",
                len(ts),
                "sum",
                s,
                "threshold",
                (len(ts) - 1) * (lb[i] - 1),
            )
        dep[i] = {j for j, p, q, t in ts}
    print("Backward cover graph", kcount, "moves", len(moves))
    assert set(range(496)) - dep.keys() == {321, 495}
    q = (
        source("QBind")
        .split("def witnesses : List (Move × (List Nat × Nat)) := ")[1]
        .split("\n\n")[0]
    )
    witnesses = literal(q)
    qs = literal(source("QData").split("def cuts : List (List Nat × Nat) := ")[1].split("\n\n")[0])
    assert len(qs) == len(witnesses) == 89
    table = re.findall(r"\\basisrow\{(\d+)\}\{(\d+)\}\{([0-9,]+)\}", paper)
    assert len(table) == 27
    pairs = {int(i): (int(bound), list(map(int, xs.split(",")))) for i, bound, xs in table}
    assert pairs == {i: (lb[i], reps[i]) for (i, p, q, t), xs, lim in witnesses}
    moves = re.findall(r"\\transport\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\*?)\}", paper)
    assert Counter((int(j), int(p), int(q), bool(t)) for j, p, q, t in moves) == Counter(
        (j, gl[p], gl[q], t) for (j, p, q, t), xs, lim in witnesses
    )
    V = span([2, 4, 16, 32, 64])
    dep[321] = set()
    for (move, sel, quota), cut in zip(witnesses, qs, strict=True):
        j, p, q, t = move
        assert (
            0 <= j < 321
            and 0 <= p < 168
            and 0 <= q < 168
            and type(t) is bool
            and (sel, quota) == cut
            and lb[j] + quota == 17
        )
        W = moved(*move)
        fiber = {x ^ y for x in [0] + sel for y in spaces[321]}
        assert fiber <= W and W & V == {0, *sel}
        dep[321].add(j)
    assert max(lb[j] for j in dep[321]) == 17 and lb[132] == 17
    assert len(dep[321]) == 27 and max(dep[321]) == 218
    assert ((132, 77, 132, False), [4], 0) in witnesses
    assert Counter(j for j, _, _, _ in rules[303]) == {2: 1, 127: 4, 180: 4, 208: 4, 211: 4}
    assert len(rules[492]) == 129 and sum(lb[j] for j, _, _, _ in rules[492]) == 2433
    print("321 projected cuts", len(qs), "sources", len(dep[321]), "maximum source", max(dep[321]))
    for i in [493, 494]:
        assert lb[i] == 21
        assert {matmul(matmul(p, reps[i][0]), q) for p, q in product(gl, repeat=2)} == {
            x for x in range(512) if rank(x) == i - 491
        }
    assert lb[495] == 22
    dep[495] = {493, 494}
    leaves = {}
    ancestors = {}
    with (R / "checks/graph.tsv").open("w") as fp:
        print(
            "i",
            "lower",
            "rule",
            "direct_sources",
            "citation_leaves",
            "transitive_sources",
            sep="\t",
            file=fp,
        )
        for i in range(496):
            direct = dep[i]
            assert all(j < i for j in direct)
            ancestors[i] = direct.union(*(ancestors[j] for j in direct))
            leaves[i] = {i} if i in keys else set().union(*(leaves[j] for j in direct))
            name = (
                "cited"
                if i in keys
                else {0: "zero", 321: "project", 495: "point"}.get(
                    i, "cover" if len(rules.get(i, [])) > 1 else "contain"
                )
            )
            print(
                i,
                lb[i],
                name,
                *[",".join(map(str, sorted(A))) for A in (direct, leaves[i], ancestors[i])],
                sep="\t",
                file=fp,
            )
    for i in [303, 321, 492, 495]:
        print(
            "row",
            i,
            "direct",
            sorted(dep[i]),
            "leaves",
            len(leaves[i]),
            "descendants",
            [j for j in ancestors if i in ancestors[j]],
        )
    print(
        "Local proof graph only. Upstream proof bodies of direct citations can use other rows of the original table."
    )
    gp = [x for x in gl if x.bit_count() == 3]
    acts = source("GridData").split("def actions : List Move := ")[1].split("\n\n")[0]
    rows = literal(acts)
    assert len(rows) == 72 and set(rows) == {
        (0, gl.index(x), gl.index(y), t) for x, y, t in product(gp, gp, [False, True])
    }
    orbits = [
        {matmul(matmul(p, tr(m) if t else m), q) for p, q, t in product(gp, gp, [False, True])}
        for m in (427, 497, 500, 504, 501, 508, 510, 511)
    ]
    assert sum(map(len, orbits)) == 130 and set().union(*orbits) == {
        x for x in range(512) if x.bit_count() >= 6
    }
    assert {303, 321} <= ancestors[492] and len(leaves[321]) == 21
    assert [len(x) for x in orbits] == [6, 36, 36, 6, 18, 18, 9, 1]
    print("Coordinate grid sizes", [len(x) for x in orbits])


def rankbits(rows):
    pivot = {}
    for w in rows:
        while w:
            j = w.bit_length() - 1
            if j in pivot:
                w ^= pivot[j]
            else:
                pivot[j] = w
                break
    return len(pivot)


def linear(rows, selector):
    ans = 0
    while selector:
        i = selector.bit_length() - 1
        ans ^= rows[i]
        selector ^= 1 << i
    return ans


def op9(op):
    return tuple(
        sum(((op[3 * (i // 3) + j // 3] >> (3 * (i % 3) + j % 3)) & 1) << j for j in range(9))
        for i in range(9)
    )


@cache
def check_op(op, inv):
    rows = op9(op)
    assert rankbits(rows) == 9
    assert all(linear(rows, inv[k]) == 1 << k and linear(inv, rows[k]) == 1 << k for k in range(9))
    # Substitute on the first leg of the actual tensor. Row (k,i,a) of the
    # trace third leg, column (j,l,b) of the second. No block diagonal permutation assumed.
    big = []
    for k in range(3):
        for i in range(3):
            for a in range(3):
                big.append(
                    sum(
                        ((op[3 * i + j] >> (3 * a + b)) & 1) << (9 * j + 3 * k + b)
                        for j in range(3)
                        for b in range(3)
                    )
                )
    assert rankbits(big) == 27
    return tuple(rank(linear(op, x)) for x in range(512))


def check_block(words, z):
    assert z.bit_length() <= 9 * 41
    op = tuple(z >> (9 * (23 + i)) & 511 for i in range(9))
    inv = tuple(z >> (9 * (32 + i)) & 511 for i in range(9))
    sizes = check_op(op, inv)
    cost = sum(sizes[x] for x in words)
    assert cost < 27
    return op, cost


def direct_scalars(words, mark, tests, ann=()):
    assert mark in words
    remain = list(range(512**2))
    hist = []
    for q in tests:
        assert all((x & q).bit_count() % 2 == 0 for x in ann) and (mark & q).bit_count() % 2
        used = sum((x & q).bit_count() % 2 for x in words)
        cols = [matmul(q, 1 << i) for i in range(9)]
        assert rankbits(cols) == 3 * rank(q)

        # All 262144 possibilities for v and Z, including zero. Filter the
        # actual updated 9-column maps. No kernel/image certificate data read.
        def ok(code):
            v, Z = divmod(code, 512)
            return rankbits([val ^ (Z if v >> i & 1 else 0) for i, val in enumerate(cols)]) < used

        remain = list(filter(ok, remain))
        hist.append((q, used, len(remain)))
    assert not remain
    return hist


def surplus_tests():
    # A cross consists of two rank-one spaces, meeting in their common point.
    # In a forbidden cross there are exactly six occurrences on either arm,
    # none in the centre and no mixed label in the span of the arms.
    def outer(a, b):
        return sum((b << (3 * i)) for i in range(3) if a >> i & 1)

    for a, b in product(range(1, 8), repeat=2):
        row = {outer(a, x) for x in range(1, 8)} - {outer(a, b)}
        col = {outer(x, b) for x in range(1, 8)} - {outer(a, b)}
        cross = span(row | col)
        assert len(cross) == 32 and not row & col
        yield row, col, cross - (row | col)


def packets():
    sums = Counter()
    bygrp = Counter()
    nops = set()
    crosses = list(surplus_tests())
    surplus = set()
    seen = set()
    for group in ("Direct", "Triples", "Short", "Extras", "Doubles"):
        count = 0
        names = (
            source(group)
            .split("def " + group + " : List (List Nat) := [")[1]
            .split("]")[0]
            .split(", ")
        )
        assert names == [p.stem for p in sorted((M / "Compact").glob(group + "*.lean"))]
        for idx, stem in enumerate(names):
            assert stem == group + str(idx).zfill(4)
            bounds = (
                source("Compact/" + stem)
                .split("def " + stem + " : List Nat := ")[1]
                .split("theorem")[0]
            )
            for v in literal(bounds):
                ordinal = v % (2**32)
                z = v >> 32
                assert ordinal == count
                w = tuple(z >> (9 * i) & 511 for i in range(23))
                if group == "Doubles":
                    assert w[-1] == 1
                    w = w[:-1]
                assert 0 < min(w) and tuple(sorted(w)) == w and w not in seen
                seen.add(w)
                op, cost = check_block(w, z)
                if group == "Doubles":
                    assert rank(op[0]) == 1 and cost + 1 < 27
                if group == "Direct":
                    for left, right, mixed in crosses:
                        if (
                            sum(x in left for x in w) == 6
                            and sum(x in right for x in w) == 6
                            and not any(x in mixed for x in w)
                        ):
                            surplus.add(ordinal)
                nops.add(op)
                sums[cost] += 1
                count += 1
        bygrp[group] = count
        print("Checked", group, count, flush=True)
    assert len(surplus) == 17 and 6170 in surplus
    assert bygrp == dict(Direct=30594, Triples=730, Short=47462, Extras=107, Doubles=92)
    assert len(nops) == 5093
    print("Direct records violating the additional cross condition", sorted(surplus))
    exc = tuple(
        literal(
            source("FourTests")
            .split("def exceptionWords : List Nat :=")[1]
            .split("theorem")[0]
            .strip()
        )
    )
    assert exc.count(192) == 1 and exc not in seen
    print("Strict", bygrp, sums, "distinct operators", len(nops))
    assert sums == {23: 1912, 24: 10511, 25: 28148, 26: 38414}
    hist = direct_scalars(exc, 192, [84, 95, 186, 83])
    assert hist == [(84, 9, 130816), (95, 9, 66304), (186, 6, 448), (83, 7, 0)]
    print("Distinguished slot, all companion pairs", hist)
    # The analytic equivalent, including the correct side of the column maps.
    a, b, c, d, r = 84, 95, 186, 83, 224
    assert matmul(a, a) == matmul(b, 244) == matmul(244, b) == 273
    assert matmul(matmul(c, r), c) == c and matmul(matmul(d, a ^ 244 ^ r), c) == 0

    def im(q):
        return {matmul(q, x) & 73 for x in [0, 1, 8, 9, 64, 65, 72, 73]}

    assert im(c) & im(d) == {0, 65} and matmul(c, matmul(a, 65)) == 0
    print("Analytic matrices and column-line intersection checked.")


def at321():
    pivot = (1, 10, 160, 306)
    S = span(pivot)
    V = span((2, 4, 16, 32, 64))
    assert len(S) * len(V) == 512 and S & V == {0}
    assert {x ^ y for x in V for y in S} == set(range(512))
    X = source("QData")
    choices = literal(X.split("def choices : List Nat := ")[1].splitlines()[0])
    assert sorted(V - {0}) == choices
    cuts = literal(X.split("def cuts : List (List Nat × Nat) := ")[1].split("\n\n")[0])
    targets = literal(X.split("def survivors : List (List Nat) := ")[1].split("\n\n")[0])
    slots = {v[0]: k for v, k in cuts if len(v) == 1}
    assert slots.keys() == V - {0} and Counter(slots.values()) == {0: 11, 1: 16, 2: 4}
    pool = [x for x in choices for _ in range(slots[x])]
    assert len(pool) == 24
    print("Quotient point caps", {k: sorted(x for x in choices if slots[x] == k) for k in range(3)})
    # Translate all 89 bounds to demands on the seven DELETED token indices.
    requirements = []
    for v, lim in cuts:
        mask = sum(1 << i for i, x in enumerate(pool) if x in v)
        need = mask.bit_count() - lim
        if need > 0:
            requirements.append((mask, need))
    raw = 0
    possible = Counter()
    steps = 0
    for opts in combinations(range(24), 7):
        bits = sum(1 << j for j in opts)
        steps += 1
        if all((bits & mask).bit_count() >= need for mask, need in requirements):
            possible[tuple(x for j, x in enumerate(pool) if not (bits >> j) & 1)] += 1
            raw += 1
    assert (
        steps == math.comb(24, 7) == 346104
        and raw == 296
        and len(possible) == 99
        and sorted(possible) == list(map(tuple, targets))
    )
    print("321 token completions", steps, "passed", raw, "distinct", len(possible))
    data = literal(
        source("QOperators").split("def operators : List (List Nat × Nat) := ")[1].split("\n\n")[0]
    )
    assert [a for a, z in data] == targets
    left = []
    counts = Counter()
    ops = set()
    for w, z in data:
        if not z:
            left.append(w)
            continue
        op, cost = check_block(w, z)
        assert all(not linear(op, x) for x in S)
        counts[cost] += 1
        ops.add(op)
    assert counts == {25: 8, 26: 75} and len(ops) == 30
    print("321 distinct vanishing operators", len(ops), "strict", counts)
    displayed = re.findall(r"\\qop\{([0-9,]+)\}", paper)
    assert len(displayed) == 30 and {tuple(map(int, s.split(","))) for s in displayed} == {
        tuple(op[i] for i in (1, 2, 4, 5, 6)) for op in ops
    }
    best = [min(sum(rank(linear(op, x)) for x in w) for op in ops) for w in targets]
    assert Counter(best) == {25: 8, 26: 75, 27: 14, 28: 2}
    assert [w for w, cost in zip(targets, best, strict=True) if cost >= 27] == left
    src = source("QScalarData")
    assert left == literal(src.split("def residual : List (List Nat) := ")[1].split("\n\n")[0])
    tests = {}
    for number, info, ker in re.findall(r"def test(\d+) : Test := ⟨⟨([0-9,]+)⟩,(\[[\d,]*\])⟩", src):
        q, h, a, b, c = map(int, info.split(","))
        assert int(number) == q
        ks = literal(ker)
        assert (
            h == rank(q) * 3
            and len(span(ks)) == 2 ** (9 - h)
            and all(matmul(q, x) == 0 for x in ks)
        )
        tests[q] = (ks, (a, b, c))
    assert len(tests) == 19 and tests.keys() <= orth(pivot)
    cases = re.findall(
        r"def case(\d+) : ScalarCase := ⟨residual.getD (\d+) \[\],(\d+),\[([a-z0-9,]+)\],(\[[\d,]+\])⟩",
        src,
    )
    assert len(cases) == len(left) == 16
    printed = []
    body = paper.split(r"\label{probes}")[1].split(r"\bottomrule")[0].split(r"\midrule")[1]
    for row in body.strip().splitlines():
        indexes, label, tests_row = row.rstrip("\\").split("&")
        for number in expand_ranges(indexes):
            assert number == len(printed) + 1
            printed.append((int(label), list(map(int, re.findall("[0-9]+", tests_row)))))
    assert len(printed) == 16
    nimage = nequations = nuses = 0
    for m, (i, j, slot, qs, coeff) in enumerate(cases):
        assert int(i) == int(j) == m
        w = left[m]
        tests_used = [int(x[4:]) for x in qs.split(",")]
        assert printed[m] == (int(slot), tests_used)
        co = literal(coeff)
        assert len(co) == 512
        hist = direct_scalars(w, int(slot), tests_used, pivot)
        nuses += len(hist)
        print("321 direct map ranks", m, "slot", slot, hist, flush=True)
        for Z in range(512):
            gens = []
            for q, hits, _ in hist:
                assert hits - 3 * rank(q) in (0, 1)
                ks, params = tests[q]
                pre = matmul(params[2], Z)
                in_image = matmul(q, pre) == Z
                if hits == 3 * rank(q):
                    if not in_image:
                        break
                    gens.extend([512 + pre, *ks])
                elif not in_image:
                    gens.extend(ks)
            else:
                assert linear(gens, co[Z]) == 512
                nequations += 1
                continue
            nimage += 1
    print("Printed citation list, 27 bases, 89 frames, 30 operators and 16 rows of probes agree.")
    print("321 image failures", nimage, "XOR witnesses", nequations, "uses", nuses)
    assert (nimage, nequations, nuses) == (5376, 2816, 76)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="original lb22_zenodo.zip")
    parser.add_argument("output", type=Path, help="new directory outside the companion")
    a = parser.parse_args()
    R = a.output.resolve()
    RR = a.archive.resolve()
    assert not R.is_relative_to(K.parent)
    R.mkdir()
    (R / "checks").mkdir()
    (R / "geom").mkdir()
    graph(*provenance())
    at321()
    packets()
    print(
        "PASS numerical correspondence, quotient and obstruction checks. No enumeration coverage claim."
    )
