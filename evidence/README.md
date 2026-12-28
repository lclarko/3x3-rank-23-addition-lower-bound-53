# Checking the proof in Version 1

**A lower bound of 53 additions**

*Rank-23 multiplication of 3 × 3 integer matrices in the ordinary basis*

Lane Clark · 27 December 2026 · [DOI 10.5281/zenodo.25701317](https://doi.org/10.5281/zenodo.25701317)

Read §§2–9 of the [paper](../reading/manuscript.pdf) for the mathematical argument. The most consequential code review is the preservation of a path to any successful list in §6.4. A correct checker of individual obstructions cannot compensate for a missing path.

## One route through the proof

| Question | Where to look | Executable check |
|---|---|---|
| What counts as a program and a gate? | §2 and [RunWires](proof/ProgramProof/RunWires.lean). [Coefficients](proof/ProgramProof/Coefficients.lean) and [Selectors](proof/ProgramProof/Selectors.lean) connect evaluation and the 729 equations | `evidence/quick.py`, then `evidence/verify.py upper` |
| Why does 55 suffice? | Appendix C and [Upper](proof/Mission53/Upper.lean) | The same two checks give direct evaluation and a separate kernel proof |
| Which results are cited, and how do they translate? | Appendix A and the [source notes](SOURCES.md) | `evidence/bounds/numerical.py` and `evidence/verify.py bounds` with the original ZIP |
| How do 167 statements suffice? | [QTransfer](proof/Mission53/QTransfer.lean) and [QResult](proof/Mission53/QResult.lean). Appendix B gives class 321 | `evidence/bounds/numerical.py` and `evidence/verify.py kernel` |
| Why these four cases? | §§4–5, [OldDomain](proof/Mission53/OldDomain.lean), [GridCases](proof/Mission53/GridCases.lean) and [GridResult](proof/Mission53/GridResult.lean) | `evidence/verify.py kernel` checks the reduction to the four inclusions |
| Is each listed obstruction valid? | §§3 and 8, [Strict](proof/Mission53/Strict.lean), [FourTests](proof/Mission53/FourTests.lean) and [ListResult](proof/Mission53/ListResult.lean) | `evidence/bounds/numerical.py` checks literal ranks and pairs, `evidence/verify.py kernel` checks the certificates |
| Does every necessary list reach a checked obstruction? | §§6–7 and [coverage](coverage/) | `evidence/coverage/cover.py` must regenerate all four domains |
| What follows from these inputs? | §9, [ReducedResult](proof/Mission53/ReducedResult.lean) and [Interval](proof/ProgramProof/Interval.lean) | `evidence/verify.py kernel` checks the implication for programs and the conclusions at 53 and 54 |

### Names in the obstruction tables

The case descriptions below give the length of the list. The names in the last column are the identifiers to look for in [the formal statement](proof/Mission53/GridResult.lean) and [the packet definitions](proof/Mission53/ListResult.lean).

| Case in Tables 2 and 7 | Coverage field | Obstruction lists |
|---|---|---|
| 23 slots, two to five doubles | `ordinary` | `Short` and `Extras` |
| 23 slots, one triple | `triple` | `Triples` |
| 23 slots, at least six doubles | `high` | `Direct` and the [exception](proof/Mission53/FourTests.lean) |
| 22 slots, at least one double | `short` | `Doubles` |

In particular, `Short` is a 23-slot family. Only `Doubles` has a padding label.

## Time and memory

These figures come from an earlier full run on an arm64 Mac running macOS 27.0.1. The commands below use the current directory layout. Only step 4 regenerates the four search domains.

| Step | Work performed | Elapsed time | Peak child RSS |
|---|---|---:|---:|
| 1. Signed circuit | Read the circuit, run fault checks and replay 11 Lean modules | 57 s | 1,652 MiB |
| 2. Numerical inputs | Check the cited data and supplied obstructions, then replay 92 Lean modules | 7 min 00 s | 2,782 MiB |
| 3. Lower bound | Build and replay the 448-module implication from source | 40 min 35 s | 6,220 MiB |
| 4. Coverage | Compile the C++ programs, regenerate all four domains and compare their outputs with the proof lists | 2 h 09 min 45 s | 2,579 MiB |

Steps 1–3 ran in sequence while step 4 ran alongside them. Their elapsed times add to about three hours for planning a serial run. The memory figures are operating-system high-water marks for child processes. They can miss descendants and do not measure total system memory. Allow additional space for the build and temporary files.

## Setup

Use the extracted companion or a checkout of the corresponding version. Start a POSIX shell in the top-level directory containing `reading/`, `evidence/` and `SHA256SUMS`. Run all the command blocks from there. Set these variables to **absolute paths** before running the commands.

| Variable | Required value |
|---|---|
| `PY` | Standard CPython 3.15.1 executable. Only the standard library is used. Keep assertions enabled |
| `L` | The `bin` directory of the [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), with `lean` and `leanchecker`. Commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| `CXX` | C++20 compiler, tested with Apple Clang 21.0.0 and libc++. The driver supplies the flags |
| `RR` | Original [lb22_zenodo.zip](https://zenodo.org/records/23047901/files/lb22_zenodo.zip?download=1), as detailed in [SOURCES.md](SOURCES.md) |

The reference platform is an arm64 Mac running macOS 27.0.1. Allow several hours for a serial run. Budget 4 GiB of free temporary space for coverage alone **in addition to** any other work. Starting with 8 GiB free on disk and 10 GiB of available memory for a serial replay gives room for the observed peaks. The estimates below are approximate and hardware dependent.

```sh
set -eu
export PYTHON_JIT=0 PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
"$PY" -B -IS -VV
"$PY" -B -IS -c 'import sys,sysconfig; assert __debug__ and sys.version_info[:3] == (3,15,1) and not sysconfig.get_config_var("Py_GIL_DISABLED")'
"$L/lean" --version
"$CXX" --version
shasum -a 256 -c SHA256SUMS
shasum -a 256 "$RR"
W=$(mktemp -d)
export TMPDIR="$W" CLANG_MODULE_CACHE_PATH="$W/clang-cache"
```

Run the remaining blocks in the same shell. `W` must be outside the entire companion directory and point to a fresh, writable location with sufficient space. The drivers refuse to reuse existing output directories. Each command must finish with status zero. A timeout, signal, missing footer, failed assertion or incomplete run leaves that part unverified. The values of `--seconds` are example wall-time budgets for child processes, not evidence of completion. Increase them if needed on a slower machine and use new directories. No command fetches packages.

## 1. Quick checks and the upper witness

```sh
"$PY" -B -IS evidence/quick.py
"$PY" -B -IS evidence/checks/faults.py
"$PY" -B -IS evidence/verify.py upper "$W/upper" --lean-bin "$L" --seconds 900
```

Expect 14, 13 and 28 gates, all 23 slots live modulo two, 729 coefficient equations, 729 evaluated output coordinates and rejection of all 110 changes to a single gate-input sign. The quick check also verifies the three helper pairs and a rank sum of 24. The reader controls deliberately corrupt records in memory, including an altered triple, a bad policy, a truncated footer and a list with the same repeated labels. They also check refusal of an extra axiom.

The separate 11-module build checks `Mission53.Run.upper`. Its statement has no numerical or coverage argument. Expect `PASS upper` in roughly a minute.

## 2. Cited results, their translation and the obstruction data

```sh
"$PY" -B -IS evidence/bounds/numerical.py "$RR" "$W/numerical"
"$PY" -B -IS evidence/verify.py bounds "$W/bounds" --archive "$RR" --lean-bin "$L" --seconds 3600
```

The first command compares all 496 bases and bounds with the original release, including 134 lower halves of exact results and 33 lower statements selected for citation. It checks the 2,003 changes of frame and 89 quotient inequalities. It reads the direct citations from Table 8 and the quotient data from Tables 10–13 of the LaTeX source. For Table 1 compare the basis masks, lower bounds and active capacities with the corresponding rows of [Original.lean](proof/Mission53/Original.lean). At 321 expect 346,104 selections, 296 passing selections, 99 distinct multisets and 83 strict exclusions. The remaining sixteen yield 5,376 image failures and 2,816 inconsistent systems. Direct pair tests also exclude them. Inspect `$W/numerical/checks/graph.tsv` for the local dependencies of every index.

The independent rank calculation checks 78,985 strict certificates and 5,093 operators. Rank sums 23, 24, 25 and 26 occur 1,912, 10,511, 28,148 and 38,414 times. For the four-test exception the numbers of pairs left are 130,816, 66,304, 448 and 0. The 17 surplus high records are identified separately.

The second command regenerates the Boolean emitter and conjunctions from the pinned ZIP and checks the 92-module correspondence, including rejection of `WrongAddress` and `WrongOutput`. The faults exchange two equal-valued point bounds' bases and reverse a nonsymmetric output convention. Expect `PASS numerical correspondence` and `PASS bounds`. Allow a minute for the arithmetic checks and about seven minutes for the correspondence build. Accepting the original authors' proof of the cited theorems remains a mathematical reliance.

## 3. The formal implication

```sh
"$PY" -B -IS evidence/verify.py kernel "$W/kernel" --lean-bin "$L" --seconds 10800
```

Expect `PASS kernel` for 448 modules, typically about 45 minutes and up to roughly 7 GiB of resident memory on the reference platform. The 444-module coefficient proof is followed logically by four operational modules. The driver builds each import closure from source in isolation and invokes `leanchecker --fresh` on its root. Logs are kept below each destination's `logs/`. [Inspect.lean](checks/Inspect.lean) reads the compiled environment with private bodies. The driver follows the actual declaration dependencies, compares the imported module set and checks an axiom allowlist of `propext`, `Classical.choice` and `Quot.sound`. The transitive declaration lists appear as TSV files beside the logs.

Read the printed type of `Mission53.Run.interval`. Its two explicit arguments are `Mission53.RR.Q321.Used167` and `Mission53.RR.Grid.Exhaustive`. An axiom list alone cannot establish either argument. The file `CoverTable.lean` contains an intermediate selection with 168 entries. `QTransfer.lean` removes 321 and invokes its local proof. The operative finite premise has four fields in `GridResult.lean`.

## 4. Complete generation

```sh
"$PY" -B -IS evidence/coverage/cover.py "$W/coverage" --cxx "$CXX" --seconds 21600
```

This single command compiles and runs the six C++ programs in order. Allow roughly 2½ to 3 hours on one core, 3 GiB of resident memory and about 2 GiB of generated files. The driver requires more than 4 GiB free when it starts. During a long silent interval one can inspect `$W/coverage/logs/` and the growing `low0.tsv`. These intermediate files do not indicate completion.

| Stage | Expected result |
|---|---|
| `mkspace` | 496 orbits covering 8,283,458 spaces, 213,188,689 proper one-dimensional extensions |
| `starts` | 400,035 ordinary, 309 tripled and 414 short signatures |
| `marks` | 736 doubled sets of sizes 6 through 9, none of size 10 |
| `high_gen` | One analytic removal, 735 generated starts including 670 empty, 7,497,752 raw lists |
| `filter` | 228,582 images matching 30,594 direct certificates and the four-test exception |
| `wires` mode 1 | 309 starts, 301 empty, 730 lists |
| `wires` mode 2 | 414 starts, 411 empty, 92 lists |
| `wires` mode 0 | 400,035 starts, 398,984 empty, 47,569 lists |

Require the final `PASS four finite inclusions by fresh generation`. The program starts from the literal Lean data. No cached geometry, key list, solution tape or prior output is needed. Digests of reference records are regression checks on the generated files. Agreement with the terminal lists is checked using actual labels.

### Reading the implementation

1. [space.hpp](coverage/space.hpp) and [mkspace.cpp](coverage/mkspace.cpp) index reduced bases at lowest pivots. Quotient residues are computed from two disjoint groups of bits. Because reduction is linear, XOR of the two reduced pieces gives the whole residue. C++ uses both `PXQ` and `PXᵀQ` with every invertible right matrix, the same set as the paper's convention with `Qᵀ`. This observation does not change any specific transport in the numerical tables.
2. [starts.cpp](coverage/starts.cpp) generates literal choices with every charged subset tested, choosing the triple first when present. Only complete signatures are reduced by the tap stabilizer. [wires.cpp](coverage/wires.cpp) implements §§6.3–6.4. Check the tied unions, the new tag at each start, and the separate masks for singleton and helper choices. Only exhaustion of the helper allowance permits the parent test. The last helper must make a target reachable. The next target may be a mandatory mark even if no singleton is needed.
3. [marks.cpp](coverage/marks.cpp) uses deletion and all one-point extensions. The analytic exclusion of §7.2 is recognized by its actual doubled set and has zero-based position 111 in this order. [high_gen.cpp](coverage/high_gen.cpp) branches on all four membership patterns of two labels and never uses an XOR budget. [filter.cpp](coverage/filter.cpp) recomputes residuals after charging doubles, tests singleton subsets and compares every retained image under all changes carrying the marks to their least representative. The checked set may be larger than the domain. Seventeen of its direct records violate the extra cross condition.
4. [cover.py](coverage/cover.py) reads the exact Lean packet labels. Its low comparisons bind each ordered input, including its triple and mandatory marks, to every sorted output and all empty cases. It also checks the exact range, priority, full counters and footer. For the example in §6.1, mode 0 key 397366 is `511, 0, (1,56,63,511)` in tap, triple, marks order. The certificate is `Short0177`, zero-based offset 58, tag 45370. These numbers refer to different objects.

### Following a recursive call

In [wires.cpp](coverage/wires.cpp), `Traversal::run` takes the circuit, three sets and two counters by value. Use §6.4 to follow one path.

At the root, the known set K consists of all nine units. The missing set U consists of the marks outside K. Both the chosen singleton set and the barred helper set are empty. The initial singleton count is s = s₀, and the helper allowance is h = g − |U| − s₀. In step 3, if fewer than s eligible values remain after a child returns, the current call returns immediately. This skips the rest of its singleton and helper trials while leaving its caller free to continue.

| Paper | Implementation |
|---|---|
| Known values and offers | `cs.have` and the still unknown values in `cs.offers` |
| Missing marks, eligible singletons, barred helpers | `missing`, `eligible`, `nohelper` |
| Chosen singletons and their subset tests | The first `depth` entries of `singles` and, while singletons remain, the table `tabs[depth]` |
| Remaining singleton count and helper allowance | `need0 - depth` and `h` |

A singleton trial removes its mask from the current call's `eligible` before the child receives `after`. Each helper trial puts its mask in `nohelper`. These edits persist in the parent. A child cannot change its parent's circuit, masks, counts or active singleton prefix. The child may reuse storage beyond that prefix. Only an added singleton needs the next subset table, and no further test table is needed after the last singleton. The output set is shared. Cached subspace data depend on the fixed start and span, with a new tag at every start.

The scratch binary arrays are internal to a single build on a little-endian machine. Explicit unsigned widths, record sizes and assertions are checked. Never define `NDEBUG`. No assertion about another platform follows from this test. For a different port, investigate any digest discrepancy against the actual keyed lists before drawing a conclusion. Saved records can localize a difference. Reading them cannot prove that an unvisited branch is empty.

## Rebuilding the paper

The TeX source includes the bibliography and tables. The build uses [Tectonic](https://tectonic-typesetting.github.io/) 0.17.0 with a populated copy of the default v33 bundle cache. Set `TECTONIC_CACHE_DIR` to the absolute path of that copy and put `tectonic` on `PATH`. The reference bundle identifier is `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`. For a new installation, first let Tectonic populate its ordinary cache from the TeX file on a connected machine. The script itself uses only cached files.

```sh
export TECTONIC_CACHE_DIR
sh reading/build.sh "$W/print"
cmp reading/manuscript.pdf "$W/print/manuscript.pdf"
shasum -a 256 -c SHA256SUMS
```

The comparison is silent on byte equality. Font, bundle and toolchain differences can change PDF bytes. They do not change the scientific checks above.
