# 1,580 black squares: 983,040 permanent double spirals

**Complete pure Lean kernel proof.** Every member of the explicitly specified family has an infinite non-eventually-periodic turn sequence, with a common permanent double-spiral growth law. The minimum among publicly known double-spiral examples is 1,580; this does not establish global minimality.

## Independent confirmation and provenance

[nasqret independently confirmed all 983,040 starts](https://github.com/nasqret/langton/issues/1#issuecomment-8239112071), using the coordinate data at commit 977d045 and their own programs. The public [Langton's ant records](https://nasqret.github.io/langton/) were updated to 1,580. The independent check is distinct from the Lean build.

The family develops the original double spiral of Benjamin Gundersen (404RubberDuck), cyj-hashtag's 2,560-cell reduction, and Aether-254's independently checked 1,592-cell result. See [Aether-254's source at b0e90c7](https://github.com/Aether-254/langtonsant/blob/b0e90c75a06b73d81c0baca3e1a4f925250e32f7/research/double-spiral-min/double_sa_v13_record.txt) and [its independent check](https://github.com/nasqret/langton/issues/1#issuecomment-8222285489).

## Explicit family and certificate

- The ant starts at the origin facing north. Each initial black-cell set consists of 1,565 fixed coordinates and one selected coordinate from each of 15 pairwise-disjoint choice groups. Group sizes are 2,2,4,5,2,2,2,2,2,3,2,2,8,2,2, with product 983,040.
- `seed1580.txt` gives a representative; `choice_groups.json` gives the family. Each start has exactly 1,580 distinct black cells.
- The finite approach to the double spiral comprises 31 intervals with 58 local options. All 129,141 option steps (126,214 for the reference choice) are checked in 296 chunks of at most 512 moves. The local changes can be composed because all necessary pairwise read-avoidance and state links are certified.
- The infinite double-spiral mechanism has a 21,224-step first growth group (44 blocks, 16 growing straight parts), successive group lengths 21,224+1,024n, and displacement (4,4). The first group is checked in 60 chunks, and the fold masks and induction establish its infinite continuation.
- The protected residual changes from arbitrary option choices never affect subsequent necessary reads.

The search around the known family found substantial neutral freedom. 82,677,139 bounded rejoining tests did not find a valid seed with fewer than 1,580 cells under those search restrictions. This is not a lower bound for all configurations or all double spirals.

## Final formal theorems

The final proof entrypoint is `lean/FullKernelFamily.lean`, namespace `LangtonAnt`.

`family_never_periodic` states, for every list of one selection from each choice group, that for every positive period Q there is no future time T after which every turn is repeated at offset Q, starting from the fixed coordinates and those selections. It has exactly the same mathematical statement as the preceding public version.

`family_exact_count` proves the number of distinct choices. `family_cardinality` and `family_distinct` establish the black-cell count and distinctness of the coordinate sets. Together the theorems certify all 983,040 permanent non-highway starts. This does not assert there are only 983,040 such starts.

The audit of the final theorem on Lean 4.35.0, stock kernel with `--trust=0`, reports only:

- `propext`
- `Classical.choice`
- `Quot.sound`

There are no additional mathematical axioms, no `sorryAx`, and **zero compiler-dependent `native_decide` axioms**. The exact count requires only `propext` and `Quot.sound`.

## Reproduction

Extract `proof-source.zip`, with Lean 4.35.0 on PATH. Run `bash build.sh` (or `python3 build_pure.py`). Set `LEAN_JOBS` to control parallel builds (default 8). The script builds the full dependency graph from source with `--trust=0`, excludes historical modules from the proof, checks for prohibited declarations in every built project source, and prints the final axiom audit. No Mathlib dependency or native external certificate-validation program is needed by the kernel. A fresh executor built all 134 project modules from source with eight jobs in 331.79 seconds; the complete log is included. All 134 transitive source files contain no native_decide, sorry, admit, or added axiom declarations. Historical native-computation modules are omitted from this clean archive.

The packed bitboard and visited-mask checks are justified by `BitReplay.lean`, `PackedRows.lean` and `BitVisited.lean`; every movement is compared with the ordinary grid & pose semantics. `GroupPure.lean` and `PureBlockProof.lean` establish the growth invariant. `KernelInitialPure.lean` checks the starting coordinates, `KernelPairs.lean` checks all catalog pair interactions and links, `CatReplay0`–`24` and `CatMasks0`–`7` validate the finite catalog, `CatalogSemantic.lean` and `CatalogReword.lean` lift the exact options to the common proof, and `CatAll.lean` assembles the catalog. `FullKernelFamily.lean` connects these to the exact coordinate family.

The original strings are re-expressed as packed chunks for fast kernel replay. `packed-word-identity.py` independently confirms that all 296 chunks reconstruct all 58 previous words exactly (129,141 letters); `coordinate-identity.py` independently confirms the unchanged fixed coordinate list. These scripts provide independent data checks, not trusted premises of the Lean theorem.
