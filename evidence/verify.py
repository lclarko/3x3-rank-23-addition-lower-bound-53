"""Clean Lean builds, fresh kernel replay and dependency checks. See evidence/README.md."""

import argparse
import hashlib
import os
import re
import subprocess
import sys
import time
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
ROOT = Path(__file__).resolve().parent
BASE = ROOT / "proof"
BOUNDS = ROOT / "bounds"
MANIFEST = "7cf2e071cb52d18cf2d9cc040c967b0945f8bb83904407dc37c344cd8dc1263d"
VERSION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CASES = {
    "kernel": (
        "ProgramProof.Interval",
        448,
        [
            "Mission53.Run.interval",
            "Mission53.Run.lower",
            "Mission53.Run.weighted",
            "Mission53.Run.stages",
            "Mission53.Run.at53",
            "Mission53.Run.at54",
            "Mission53.RR.Reduced.interval",
            "Mission53.RR.Reduced.sharp",
            "Mission53.RR.Q321.at321",
            "Mission53.RR.Grid.suffices_for_lists",
            "Mission53.Run.upper",
            "Mission53.upper55",
        ],
    ),
    "upper": (
        "ProgramProof.Selectors",
        11,
        ["Mission53.Run.upper", "Mission53.upper55", "Mission53.Run.possible_iff"],
    ),
    "bounds": (
        "Checks",
        92,
        [
            "Cited.output",
            "Cited.equivalent",
            "Cited.source_iff",
            "Cited.from_twelve",
            "Cited.right_slot",
            "Cited.equal_values",
        ],
    ),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inputs(mode, archive):
    table = (BASE / "SOURCES.sha256").read_bytes()
    assert digest(table) == MANIFEST
    files = {}
    for row in table.decode("ascii").splitlines():
        h, rel = row.split("  ")
        assert re.fullmatch(r"(AddLB|Mission53|ProgramProof)/[a-zA-Z0-9_/]+\.lean", rel)
        p = BASE / rel
        assert p.is_file() and not p.is_symlink()
        name = rel[:-5].replace("/", ".")
        assert name not in files
        files[name] = p.read_bytes()
        assert digest(files[name]) == h, p
    assert len(files) == 448
    assert {p.relative_to(BASE).as_posix() for p in BASE.rglob("*.lean")} == {
        k.replace(".", "/") + ".lean" for k in files
    }
    if mode == "bounds":
        sys.path.insert(0, str(BOUNDS))
        from extract import extract
        from index import render

        for name in (
            "Emitter",
            "Execute",
            "Column",
            "Program",
            "Cells",
            "Equivalence",
            "Conjuncts",
            "SourceBridge",
            "Checks",
        ):
            files[name] = (BOUNDS / "lean" / (name + ".lean")).read_bytes()
        assert extract(archive) == files["Emitter"]
        assert render(archive, BASE) == files["Conjuncts"]
        print("Matched the pinned ZIP, specialized program and twelve theorem types.", flush=True)

    # Import closure in dependency order. Never import a compiled project module.
    target, size, _ = CASES[mode]
    order, active = {}, set()

    def visit(m):
        if m == "Init" or m in order:
            return
        assert m not in active, m
        active.add(m)
        for dep in re.findall(
            r"(?m)^(?:public )?import (?:all )?([A-Za-z0-9_.]+)$", files[m].decode()
        ):
            visit(dep)
        active.remove(m)
        order[m] = files[m]

    visit(target)
    assert len(order) == size
    return order


def audit(text, modules, roots, work):
    origins, graph, kinds, axioms, bad, actual = {}, {}, {}, set(), set(), set()
    rows = text.splitlines()
    assert rows[-1].startswith("DONE\t")
    for row in rows[:-1]:
        tag, *fields = row.split("\t")
        if tag == "MOD":
            assert len(fields) == 1 and fields[0] not in actual
            actual.add(fields[0])
            continue
        assert tag == "DECL"
        name, origin, kind, unsafe, partial, *refs = fields
        assert name not in graph
        assert unsafe in ("true", "false") and partial in ("true", "false")
        graph[name] = set(refs) - {""}
        origins[name] = origin
        kinds[name] = kind
        if kind == "axiom":
            axioms.add(name)
        if "true" in (unsafe, partial):
            bad.add(name)
    assert actual == set(modules), actual ^ set(modules)
    assert len(graph) == int(rows[-1].split("\t")[1])
    assert set.union(*graph.values()) <= graph.keys()
    assert axioms <= ALLOWED, axioms - ALLOWED
    bad.update(
        {
            "sorryAx",
            "Lean.ofReduceBool",
            "Lean.ofReduceNat",
            "AddLB.noDecomp22",
            "Mission53.profile",
            "Mission53.Numerical",
            "Mission53.RR.Census",
        }
    )
    for root in roots:
        assert kinds[root] == "theorem"
        reached, todo = set(), [root]
        while todo:
            name = todo.pop()
            if name not in reached:
                reached.add(name)
                todo.extend(graph[name])
        assert not (reached & bad), (root, reached & bad)
        assert all(origins[n] in actual or origins[n].split(".")[0] == "Init" for n in reached)
        if root in (
            "Mission53.Run.interval",
            "Mission53.Run.lower",
            "Mission53.RR.Reduced.interval",
        ):
            assert {
                "Mission53.RR.Grid.Exhaustive",
                "Mission53.RR.Q321.Used167",
                "Mission53.RR.Q321.at321",
                "Mission53.RR.rows",
            } <= reached
        if root in ("Mission53.Run.upper", "Mission53.upper55"):
            assert not any(n.startswith("Mission53.RR.") for n in reached)
        print(root, "declarations", len(reached), "axioms", sorted(axioms & reached), flush=True)
        (work / (root + ".tsv")).write_text(
            "".join(f"{origins[n]}\t{n}\n" for n in sorted(reached))
        )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=CASES)
    p.add_argument("output", type=Path, help="new directory outside this companion")
    p.add_argument("--lean-bin", required=True, type=Path)
    p.add_argument("--seconds", required=True, type=int)
    p.add_argument("--archive", type=Path, help="original lb22_zenodo.zip for bounds")
    a = p.parse_args()
    if (a.mode == "bounds") != bool(a.archive):
        p.error("supply --archive exactly for bounds")
    work, tools = a.output.resolve(), a.lean_bin.resolve()
    assert not work.is_relative_to(ROOT.parent) and a.seconds > 0
    start = time.monotonic()
    target, count, roots = CASES[a.mode]
    modules = inputs(a.mode, a.archive)
    work.mkdir()
    src, build, log = (work / name for name in ("src", "build", "logs"))
    for path in (src, build, log):
        path.mkdir()
    env = dict(
        os.environ,
        LEAN_PATH=str(build),
        LEAN_NUM_THREADS="1",
        LEAN_ABORT_ON_PANIC="1",
        PATH=str(tools) + os.pathsep + os.environ["PATH"],
    )
    for k in ("LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(k, None)
    lean = tools / "lean"
    check = tools / "leanchecker"
    assert lean.is_file() and check.is_file()

    def run(name, *cmd, negative=None):
        left = a.seconds - (time.monotonic() - start)
        if left <= 0:
            raise TimeoutError(name)
        dest = log / (name + ".txt")
        with dest.open("xb") as f:
            proc = subprocess.run(
                cmd,
                env=env,
                cwd=src,
                stdin=subprocess.DEVNULL,
                stdout=f,
                stderr=subprocess.STDOUT,
                timeout=left,
            )
        text = dest.read_text()
        if negative is not None:
            assert proc.returncode > 0 and "is false" in text and "decide" in text
            assert negative in text and "timeout" not in text and "PANIC" not in text
            print("Expected rejection", name, flush=True)
        else:
            if proc.returncode or any(
                x in text for x in ("sorryAx", "error:", "uses 'sorry'", "PANIC")
            ):
                raise RuntimeError((name, proc.returncode, text[-1500:]))
            for ax in re.findall(r"depends on axioms: \[(.*?)\]", text):
                assert set(ax.split(", ")) <= ALLOWED, (name, ax)
        return text

    version = run("version", lean, "--version")
    assert "version 4.36.0," in version and VERSION in version
    print(version.strip(), flush=True)
    cmd = [lean, "-j1", "-s", "65536"]
    for i, (name, data) in enumerate(modules.items(), 1):
        rel = Path(name.replace(".", "/") + ".lean")
        obj = build / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        (src / rel).parent.mkdir(parents=True, exist_ok=True)
        (src / rel).write_bytes(data)
        print(f"{time.monotonic() - start:7.1f}s {i}/{count}", name, flush=True)
        text = run(name, *cmd, "-o", obj, rel)
        assert obj.is_file()
        if name == target:
            print(text.strip(), flush=True)
    if a.mode == "bounds":
        for name, key in [("WrongAddress", "swapped"), ("WrongOutput", "joined (mask_matrix")]:
            file = name + ".lean"
            (src / file).write_bytes((BOUNDS / "fault" / file).read_bytes())
            run(name, *cmd, file, negative=key)
    print("Starting leanchecker --fresh", target, flush=True)
    out = run("fresh", check, "--fresh", "-v", target)
    assert "replaying " + target + " with --fresh" in out
    print(out.strip(), flush=True)
    diag = ROOT / "checks/Inspect.lean"
    decls = run("dependencies", *cmd, "--run", diag, target)
    audit(decls, modules, roots, work)
    assert modules == inputs(a.mode, a.archive)
    for name, data in modules.items():
        assert (src / (name.replace(".", "/") + ".lean")).read_bytes() == data
    print(
        f"PASS {a.mode}: {count} modules, fresh replay, dependency audit, "
        f"{time.monotonic() - start:.2f} seconds"
    )
    if a.mode != "upper":
        print("The published rank proofs are cited. Finite coverage is a separate computation.")


if __name__ == "__main__":
    main()
