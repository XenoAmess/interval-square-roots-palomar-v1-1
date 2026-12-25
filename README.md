# Square Root Multiplicities of Order-Preserving Transformations with Interval Image

Jin Xu · [Preprint v1.1 on Zenodo](https://doi.org/10.5281/zenodo.25620237) · [Concordance](RESULTS.md)

This independent Lean 4.37.1 project contains all 296 named theorem statements
and their proofs from the preprint's companion archive. The 23 groups in the
concordance include the examples and Table 1. Both modules import only Std.
Run `lake build` from this directory.

The modules share the definitions as text. Challenge.lean omits proof bodies,
using the statement placeholders expected by Comparator. Solution.lean contains
the proofs. Each module is self-contained. The released files were combined in
import order, with definitions collected first and made available to the module
system. All 94 local lemmas have been made public for individual comparison,
alongside the 202 declarations already public in the archive.
Theorem names, hypotheses and conclusions are retained. The revision
includes Roots.Path.comp, Roots.early_leading, Roots.early_secondary,
Roots.example_threshold and the example on eight points. The full map
to the files in roots-revision.zip is in [theorems.json](theorems.json).
The SHA-256 of roots-revision.zip is `f06e8d1029ad26a50a15686e1672535ae013f5896ae74def8eb45a7b07fe7a40`.

A map on the chain is extended constantly beyond its final point. Multiplicity
is the cardinality of an exhaustive duplicate-free list. The polynomial and limit
results use exact finite differences and strict rational comparisons.
The metadata records the role of AI in the research and formalization.
Mechanical preflight checks the Lean statements and their proofs. It leaves
the interpretation of the prose, novelty and peer review to readers.

The proof code is distributed under the [MIT license](LICENSE).
