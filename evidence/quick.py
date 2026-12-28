"""Read the printed circuit, verify it over Z and reproduce the two small examples."""

import ast
import re
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "proof/Mission53"


def printed(text):
    # The four display columns use the same five fields after the wire letter.
    pattern = r"\\gate\{([abz])\}\{(\d+)\}\{(-?)\}\{(\d+)\}\{([+-])\}\{(\d+)\}"
    records = re.findall(pattern, text)
    assert len(records) == 55
    stages = []
    for letter, size, cost in [("a", 9, 14), ("b", 9, 13), ("z", 23, 28)]:
        gates = {}
        for x, dest, left, i, right, j in records:
            if x != letter:
                continue
            n, a, b = int(dest), int(i), int(j)
            assert n not in gates and 0 <= a < n and 0 <= b < n
            gates[n] = (a, b, -1 if left == "-" else 1, -1 if right == "-" else 1)
        assert sorted(gates) == list(range(size, size + cost))
        if letter == "z":
            (row,) = re.findall(r"\\outputwires\{([0-9, ]+)\}", text)
            ports = list(map(int, row.split(",")))
        else:
            (row,) = re.findall(r"\\portrow\{" + letter + r"\}\{([0-9& ]+)\}", text)
            ports = list(map(int, row.split("&")))
        assert len(ports) == (9 if letter == "z" else 23)
        assert all(0 <= i < size + cost for i in ports)
        stages.append(([gates[n] for n in sorted(gates)], ports))
    (slots,) = re.findall(r"\\portrow\{t\}\{([0-9& ]+)\}", text)
    assert list(map(int, slots.split("&"))) == list(range(23))
    return stages


def evaluate(stage, inputs):
    gates, ports = stage
    w = list(inputs)
    for i, j, a, b in gates:
        w.append(a * w[i] + b * w[j])
    return [w[i] for i in ports]


def circuit():
    stages = printed((ROOT.parent / "reading/manuscript.tex").read_text())
    source = (PROOF / "Upper.lean").read_text()

    def values(name):
        (raw,) = re.findall(r"^def " + name + r" : [^\n]*? := (\[.*?\])\n\n", source, re.M | re.S)
        return ast.literal_eval(raw)

    def basis(i, n):
        return [int(i == j) for j in range(n)]

    factors = []
    for idx, (letter, name, n) in enumerate(
        [("A", "uRows", 9), ("B", "vRows", 9), ("C", "directWRows", 23)]
    ):
        gates, ports = stages[idx]
        assert gates == values("P" + letter)[::-1]  # Lean stores the last gate first.
        assert ports == values("P" + letter + "Outputs")
        table = [evaluate(stages[idx], basis(i, n)) for i in range(n)]
        assert list(map(list, zip(*table, strict=True))) == values(name)
        factors.append(table)

    u, v, d = factors

    def outputs(i, j):
        a = evaluate(stages[0], basis(i, 9))
        b = evaluate(stages[1], basis(j, 9))
        return evaluate(stages[2], [x * y for x, y in zip(a, b, strict=True)])

    tests = []
    for i, j in product(range(9), repeat=2):
        want = [int(i // 3 == k // 3 and i % 3 == j // 3 and j % 3 == k % 3) for k in range(9)]
        tensor = [sum(u[i][t] * v[j][t] * d[t][k] for t in range(23)) for k in range(9)]
        assert tensor == outputs(i, j) == want
        tests.append((i, j, want))
    for t in range(23):
        assert all(any(f[i][t] % 2 for i in range(9)) for f in (u, v))
        assert any(x % 2 for x in d[t])
    print("Printed program and Lean agree. 14 + 13 + 28 = 55 gates, 23 live slots.")
    print("729 integer coefficient equations and 729 evaluated coordinates verified.")

    detected = 0
    for gates, _ in stages:
        for j, old in enumerate(gates):
            for s in (2, 3):
                test = list(old)
                test[s] *= -1
                gates[j] = tuple(test)
                assert any(outputs(a, b) != answer for a, b, answer in tests)
                detected += 1
                gates[j] = old
    assert detected == 110
    print("Detected all 110 single gate-input sign faults.")


def mul(u, v):
    return sum(
        (sum((u >> (3 * i + j) & 1) * (v >> (3 * j + k) & 1) for j in range(3)) % 2) << (3 * i + k)
        for i, k in product(range(3), repeat=2)
    )


def tr(u):
    return sum(((u >> (3 * i + j)) & 1) << (3 * j + i) for i, j in product(range(3), repeat=2))


def rank(x):
    rows = [x & 7, (x >> 3) & 7, x >> 6]
    span = {0}
    for y in rows:
        span |= {y ^ v for v in span}
    return len(span).bit_length() - 1


def examples():
    def orth(v, x):
        return (v & x).bit_count() % 2 == 0

    cond = (1, 2, 8, 20, 32, 68, 128, 256)
    assert [x for x in range(512) if all(orth(x, v) for v in cond)] == [0, 84]
    for x in range(512):
        assert mul(84, x) == ((x & 7) << 6) + (x & 56) + (x >> 6)
    special = (PROOF / "FourTests.lean").read_text()
    last = ast.literal_eval(
        special.split("def exceptionWords : List Nat :=")[1].split("theorem")[0].strip()
    )
    assert last.count(192) == 1
    assert [(sum(not orth(q, x) for x in last), 3 * rank(q)) for q in (84, 95, 186, 83)] == [
        (9, 9),
        (9, 9),
        (6, 6),
        (7, 6),
    ]
    assert [mul(mul(84, x), tr(428)) for x in (511, 504, 455, 384, 320, 256)] == [
        73,
        9,
        65,
        3,
        5,
        7,
    ]
    print("Restriction 84, crossed-arm change of frame and exceptional hit counts verified.")

    block = (PROOF / "Compact/Short0177.lean").read_text()
    row = ast.literal_eval(block.split("def Short0177 : List Nat := ")[1].split("theorem")[0])[58]
    assert row % 2**32 == 45370
    words = [(row >> (32 + 9 * i)) & 511 for i in range(23)]
    assert words == [
        1,
        1,
        2,
        4,
        8,
        16,
        24,
        32,
        56,
        56,
        63,
        63,
        64,
        72,
        73,
        128,
        256,
        288,
        292,
        294,
        320,
        511,
        511,
    ]
    assert [(row >> (32 + 9 * i)) & 511 for i in range(23, 32)] == [tr(1 << i) for i in range(9)]
    assert sum(map(rank, words)) == 24
    units = {1 << i for i in range(9)}
    target = set(words) - units
    assert len(target) == 10
    base = {0} | units | (target - {63, 511})

    def offers(known):
        return {a ^ b for a, b in combinations(known, 2)} - known

    def close(known):
        while new := offers(known) & target:
            known = known | new
        return known

    assert close({0} | units) == base
    assert len(offers(base)) == 96 and 383 not in offers(base)
    pairs = set()
    for p in offers(base):
        assert not (offers(base | {p}) & target)
        for q in offers(base | {p}):
            if target <= close(base | {p, q}):
                pairs.add((p, q))
    assert pairs == {(89, 383), (310, 383), (367, 383)}
    for p, q in pairs:
        known = set(units)
        for x in (320, 288, 292, 294, 72, 73, 24, 56, p, q, 511, 63):
            assert x in offers(known)
            known.add(x)
        assert target <= known
    print("Short 45370: helper pairs", sorted(pairs), "and transpose rank sum 24 < 27.")


if __name__ == "__main__":
    circuit()
    examples()
    print("PASS quick checks only. No conclusion about completeness of the enumeration.")
