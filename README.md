# A lower bound of 53 additions

*Rank-23 multiplication of 3 × 3 integer matrices in the ordinary basis*

[Lane Clark](https://orcid.org/0009-0007-3752-2848) · [research@clustroid.ca](mailto:research@clustroid.ca)

Preprint · v1 · 27 December 2026 · [DOI 10.5281/zenodo.25701317](https://doi.org/10.5281/zenodo.25701317)

[Read the paper](reading/manuscript.pdf) · [LaTeX source](reading/manuscript.tex) · [Verification guide](evidence/README.md) · [Sources](evidence/SOURCES.md) · [BibTeX](reading/CITATION.bib)

How many additions are needed when the number of products is already optimal?

For arbitrary 3 × 3 integer matrices, the paper proves a lower bound of **53 additions or subtractions** with exactly **23 bilinear products**. Appendix C gives a signed program using **55**. The two inputs are prepared separately and the output is a linear combination of the products. Signs, copies and reuse are free. The count includes intermediate sums, doubling and any changes of basis needed to start and finish with the ordinary matrix entries.

The [reading](reading/) folder contains the paper and its source. The [evidence](evidence/) folder contains the proofs, certificates and verification programs.

## Check the 55-addition circuit

From this directory, set `PY` to the absolute path of a standard CPython 3.15.1 executable. No third-party Python packages are required.

```sh
"$PY" -B -IS evidence/quick.py
```

This reads the circuit printed in the LaTeX source, compares it with the Lean witness and checks all 729 integer coefficient identities. The stage costs are 14, 13 and 28. The [circuit record](evidence/circuit-55.json) and [source notes](evidence/SOURCES.md#program-and-certificates) give the gates and the starting formula. The same command checks several small examples from the paper.

## Check the lower bound

The proof is computer-assisted. The [Lean theorem](evidence/proof/ProgramProof/Interval.lean) deduces the lower bound from two explicit inputs.

1. The [167 cited inequalities](evidence/bounds/cited167.tsv) bound restricted binary matrix products. [SOURCES.md](evidence/SOURCES.md) identifies the exact source statements and explains how to obtain the external archive.
2. The [four coverage statements](evidence/proof/Mission53/GridResult.lean) say that the finite searches account for every required list. The [generation programs](evidence/coverage/) reconstruct the cases and compare their outputs with the lists checked in Lean.

The distinction matters. Checking every listed obstruction would still miss a list omitted during generation. [The verification guide](evidence/README.md) maps the argument to the code and gives the commands, recorded runtimes and memory requirements for each stage.

## Cite this version

Lane Clark. *A lower bound of 53 additions. Rank-23 multiplication of 3 × 3 integer matrices in the ordinary basis.* Preprint, v1, 2026. [10.5281/zenodo.25701317](https://doi.org/10.5281/zenodo.25701317).

[BibTeX](reading/CITATION.bib) · [Citation metadata](CITATION.cff) · [Rights and attribution](RIGHTS.md)

The [SHA-256 inventory](SHA256SUMS) covers every other file in the v1 companion. Run `shasum -a 256 -c SHA256SUMS` from this directory to check the files. The PDF in `reading/` is identical to the standalone preprint.
