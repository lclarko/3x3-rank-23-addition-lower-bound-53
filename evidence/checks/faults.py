"""Small destructive tests on in-memory copies. No scientific generation."""

import io
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "coverage"), str(ROOT)]
import cover  # noqa: E402
import verify  # noqa: E402


def rejected(name, call, *args):
    try:
        call(*args)
    except (AssertionError, ValueError):
        print("Rejected", name)
    else:
        raise RuntimeError("corruption accepted: " + name)


def records():
    # Two ways to triple a mark on the same grid would have the same sizes.
    key = "0 508 73 136 9 73 219 511\n"
    row = key[:-1] + "\t12\t0\t0\t4\t1\t3\t1.5\n"
    signature, totals, last = cover.low_row(key, row, 0, 1, 0)
    assert signature == (508, 73, (73, 219, 511))
    rejected("tripled word", cover.low_row, key, row.replace("508 73", "508 511"), 0, 1, 0)
    rejected("negative counter", cover.low_row, key, row.replace("\t4\t", "\t-4\t"), 0, 1, 0)
    rejected("missing field", cover.low_row, key, row.replace("\t4\t", "\t"), 0, 1, 0)
    rejected("nonfinite time", cover.low_row, key, row.replace("1.5", "nan"), 0, 1, 0)
    footer = "grid 508 at 0.9\ncomplete 1 0 1 1 12 0 0 4 1 3 1.6 min-target-max-helper\n"
    cover.low_footer(footer, 1, 1, totals, last, [508])
    for name, old, new in [
        ("range", "1 0 1 1", "1 1 2 1"),
        ("totals", "12 0 0", "11 0 0"),
        ("order", "min-target", "max-target"),
        ("truncated footer", " 1.6 min-target-max-helper", ""),
        ("trailing status", "helper\n", "helper\nstopped\n"),
    ]:
        assert footer.count(old) == 1
        rejected(name, cover.low_footer, footer.replace(old, new), 1, 1, totals, last, [508])
    high = "analytic 111\ncomplete 0 736 computed 735 analytic 1 records 9 nodes 15 forced 2 time 8.1\n"
    cover.high_footer(high, 9, 15, 2, 8)
    rejected("analytic orbit", cover.high_footer, high.replace("111", "305"), 9, 15, 2, 8)
    rejected("high totals", cover.high_footer, high.replace("nodes 15", "nodes 14"), 9, 15, 2, 8)
    a = (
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
    )
    b = tuple(25 if x == 24 else x for x in a)
    tag = cover.tag(a)
    assert tag == cover.tag(b)

    def stream(w):
        return io.StringIO(" ".join(map(str, (397366, *w))) + "\n")

    cover.payload(stream(a), 397366, tag, 1, [a])
    rejected("other list with same marks", cover.payload, stream(b), 397366, tag, 1, [a])
    rejected("wrong key", cover.payload, stream(a), 397365, tag, 1, [a])
    rejected("omitted list", cover.payload, io.StringIO(), 397366, tag, 0, [a])


def dependencies():
    # Exercise the declaration reader on a non-whitelisted dependency.
    text = (
        "MOD\tTest\nDECL\tT\tTest\ttheorem\tfalse\tfalse\tunproved\n"
        "DECL\tunproved\tTest\taxiom\tfalse\tfalse\t\nDONE\t2\n"
    )
    rejected("extra axiom", verify.audit, text, {"Test"}, ["T"], None)


if __name__ == "__main__":
    records()
    dependencies()
    print("PASS reader fault controls. This does not test generation.")
