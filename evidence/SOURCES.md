# Sources and conventions

Paths in these notes and the source comments are relative to `evidence/`. The [rights notice](../RIGHTS.md) is at the top level. The [paper](../reading/manuscript.pdf) and [LaTeX source](../reading/manuscript.tex) are in `reading/`.

## Published restricted-product inequalities

Use Isaac Rudich and Louis-Martin Rousseau's [Lean proof release](https://zenodo.org/records/23047901), the version identified in reference [3] of the paper. Obtain [lb22_zenodo.zip](https://zenodo.org/records/23047901/files/lb22_zenodo.zip?download=1), 82,480,696 bytes. Keep it zipped. Its SHA-256 is

```text
1ddce8accb9c6fe7d9d8246c48dcb9d955a2e22de4317c231352a42314e37fb0
```

The two numerical commands in [the verification guide](README.md) check this identity before reading source members. They do not run programs from the ZIP. No build of the original Lean 4.30 and Mathlib project is required for checking the correspondence. Its rank theorems are cited results.

The [167 citations](bounds/cited167.tsv) give the zero-based index, dimension of the condition space, lower bound, basis masks and one-based line numbers in `FullTable_02_Wang.lean` and `FullTable_03_Theorems.lean` inside `lb22_zenodo/`. The last two columns name the theorem and component. For an exact result use the lower conjunct. The class at index 3 is the opening row-reversal example.

Compare the following definitions to Appendix A.

* `FullTable_01_Defs.lean`, lines 98 and 123–195, specifies the triples and emitted program. The evaluation identity is `program_output_apply` in `aux/aux_FullTable_01.lean`, lines 1014–1025.
* `FullTable_02_Defs.lean`, lines 18–43 and 89–90, fixes the bit field, conditions, length and mask convention. `FullTable_02_Theorems.lean`, line 84, identifies the table with its literal order. `FullTable_03_Defs.lean`, lines 14–15, looks up the basis.
* [extract.py](bounds/extract.py) specializes the emitter. [index.py](bounds/index.py) extracts the theorem types. [Cells](bounds/lean/Cells.lean), [Equivalence](bounds/lean/Equivalence.lean) and [SourceBridge](bounds/lean/SourceBridge.lean) connect these types to the lower-bound premise. `Cited.Twelve` contains more information than is needed. The equivalence is for `Cited.Projected`, the 167 selected lower components.

The [2,003 ordinary transports](bounds/transports.tsv) move an earlier source space into a superspace of the target. The two frame indices count invertible nine-bit matrices from zero in increasing mask order. Transpose the word first if the flag is 1, then apply `X ↦ P X Qᵀ`. The quotient at 321 has [89 separate transports](proof/Mission53/QBind.lean). Tables 10–11 of the paper print the actual basis and matrix masks, not frame indices. The numerical script checks them directly.

Both classes 303 and 321 use 18 here. Neither is among the direct citations. The 17-space cover in Appendix A and the quotient in Appendix B derive these values using earlier entries. [Tomar, §9.2](https://arxiv.org/pdf/2610.11823v3#page=16) proves 19 at both indices. The earlier numerical inputs, the deductions and the enumeration here do not use those strengthenings.

## Restriction arguments

For the tight and one-excess cases, see Ian D’Ambrosio, [original record, v1](https://zenodo.org/records/21895176), [Lemmas 2–3 and §4, equation (8)](https://zenodo.org/records/21895176/files/exact-f2-rank-of-2x3-by-3x4-matrix-multiplication.pdf?download=1). The PDF is 115,837 bytes. Its SHA-256 is `3eb9879f8ce647407659e233f42c56c1238af03ba8a3e9bb0aa86596c8ed8a07`. An [author-posted copy on Hexagon](https://hexagonmath.org/2612.04535v1) links back to this Zenodo record. The checksum above refers to the Zenodo PDF.

## Additive model and Lean modules

See Tomar, Rousseau and Rudich, [§6](https://arxiv.org/pdf/2612.19539v1#page=15), and Tejasvi Singh Tomar, [Zenodo v1.0](https://zenodo.org/records/24858171). `Basic.lean`, `SLP.lean`, `Transpose.lean`, `Bilinear.lean`, `Main.lean` and `Zred.lean` in `proof/AddLB/` are the original files from `additions_lean/AddLB/`. Their hashes are the first six entries in the [proof manifest](proof/SOURCES.sha256). The original [additions_lean.tar.zst](https://zenodo.org/records/24858171/files/additions_lean.tar.zst?download=1), 891,328 bytes, has SHA-256

```text
e98b651ec7d392e5bd58a8eb28160b1afddb3e3835108e29161084b477688d47
```

That archive is optional. No precompiled objects, binary rank theorem, or census through eleven additions is used as input. The imported definitions admit integer weights. The additional signed-gate and signed-selection predicates specialize them to the article's ordinary model.

## Program and certificates

The [signed circuit in Appendix C](../reading/manuscript.pdf#page=26) is included as [circuit-55.json](circuit-55.json). This is the 6,512-byte canonical record identified in [Upper.lean](proof/Mission53/Upper.lean). Its SHA-256 is

```text
6e45c3f5a40f81451aab686e42e4385e7880df2ab24f428cbc43726628cb70e4
```

The search started from Andrew Perminov's [`cr58_cn122` formula](https://github.com/dronperminov/FastMatrixMultiplication/blob/099c137e7d7a8856c1bc6505c4f4437b27ccf6d1/schemes/results/addition_reduced_ZT/3x3x3_m23_cr58_cn122_ZT_reduced.json). The input was the [copy distributed by Karunaratne and Idamekorala](https://github.com/trylogical/cn122_add55/blob/34949f9ce50a89a5ad6b47a17f5834ad5a87a2fb/external/FastMatrixMultiplication/schemes/results/addition_reduced_ZT/3x3x3_m23_cr58_cn122_ZT_reduced.json) alongside reference [7]. The two files have the same bytes, with SHA-256 `80bb4187ddf0cfc04654ca3e524f4d311c5a62245ee231a1101280b43fd2ae3a`.

The search used [Perminov's ternary flip graph program](https://github.com/dronperminov/ternary_flip_graph/tree/9d8fcad14c2f2e17c4f19f90a05dc736807ec0e6) to generate formulas from different orientations of the input. A first pass with seed 4 yielded a formula realized with 56 additions. A second pass from that formula with seed 6 yielded the one used here. The counts for its two preparations and decoder are 14, 13 and 28. References [7] and [8] already establish the upper bound. We make no claim of priority or inequivalence.

The record gives the ordered factors and all signed gates. In `circuits`, the entries `u`, `v` and `w` describe the printed wires `a`, `b` and `z` respectively. The rows of `factors.w` correspond to the nine output entries in row-major order. The [quick check](quick.py) compares the printed program directly with the Lean witness and verifies it over the integers. It needs neither the search nor the JSON record.

For a matrix, bit `3i+j` is entry `(i,j)`, starting at zero. A direct output matrix `D` is stored as `w = Dᵀ` in trace coordinates. The decoder itself emits row-major entries. The [strict certificates](proof/Mission53/Compact/) contain the actual lists, substitution blocks and inverse rows. In each natural number the low 32 bits are the ordinal within its group. The next 41 nine-bit fields are the 23 masks, nine blocks and nine inverse rows in that order. Group `Doubles` uses 22 masks followed by the padding mask 1. The [four-test exception](proof/Mission53/FourTests.lean) is separate.

The programs regenerate the case sets using only the included source. Exact comparisons with reference digests detect changes in ordered outputs. They do not supply inputs to the recursive generation or replace the completeness argument.
