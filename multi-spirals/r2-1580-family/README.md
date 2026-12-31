# 1,580 black squares: a family of 983,040 double-spiral starts

The starting ant is at (0,0), facing north; x is east and y is north.
White turns right, black turns left, then the cell is flipped and the ant
moves one square. All omitted cells are white.

This reduces the independently checked **1,592-square** record of Aether-254
to **1,580** (12 fewer squares). We give a product family of 983,040 distinct
initial configurations with 1,580 black cells each, all following the same
permanent double-spiral mechanism. This is a record among the public examples
we found, not a proof that fewer squares are impossible.

## Origin and credit

The double spiral and its folding argument are due to Benjamin Gundersen
(404RubberDuck). cyj-hashtag reduced it to 2,560 cells; Aether-254 reduced that
example to 1,592. Our 1,580 family was obtained by cooperative deletion and
neutral rejoining of that latter construction, not by discovery of a new
spiral growth mechanism.

- [Aether-254's pinned 1,592-square source](https://github.com/Aether-254/langtonsant/blob/b0e90c75a06b73d81c0baca3e1a4f925250e32f7/research/double-spiral-min/double_sa_v13_record.txt)
- [Independent confirmation of 1,592](https://github.com/nasqret/langton/issues/1#issuecomment-8222285489)
- [Public records and independent checks](https://nasqret.github.io/langton/)
- [Gundersen's original double spiral](https://github.com/404RubberDuck/langton-ant-research/tree/main/two-lap-spiral)
- [cyj-hashtag's 2,560-square result](https://github.com/cyj-hashtag/langtons-ant)

As of the public table checked on 31 December 2026 JST, the prior record was
still 1,592. The 1,580 filenames in Aether-254's PeriodicNative and
SingleBlackEarly directories are numbered scan shards, not 1,580-cell
double-spiral starts.

## The family

Start with all17.txt. The 15 rows of choice_groups.json give one original
black cell and several mutually exclusive replacements, including no change.
A configuration contains the 1,565 fixed cells and exactly one cell from each
of these 15 groups. The group sizes are 2,2,4,5,2,2,2,2,2,3,2,2,8,2,2 (up to
permutation). Their product is 983,040. Because the groups are disjoint and
none intersects the fixed cells, every configuration has precisely 1,580
black cells and the choices give distinct sets.

The ordered path is divided into 31 intervals and 58 options (one default
per interval, 27 alternatives). Rejoining the chosen intervals does not
require one million simulations. Initial perturbations are never read in
earlier intervals, and final residual perturbations are never read in later
intervals. These avoidance claims were explicitly checked against every
pair of options. A general Lean lemma combines the independent intervals.

For the reference choice, after 126,214 steps the ant is at (-7,79), facing
north. The ensuing repeated groups have lengths 21,224+1,024n and translate
by (4,4); 16 straight stretches each gain two repetitions of the 32-turn
wall per group. The fold bands are [-49,-45) and [-56,-52).
The final residual changes of every local alternative are protected by a
fold-closed set of 8,083 cells disjoint from the 8,123 cells of the initial
growth group. Every combined choice therefore enters the same infinite
growing-word law, at a possibly different finite time.

## Formalization and trust boundary

Built with stock Lean 4.35.0 (core library), --trust=0. The final coordinate-family theorem was successfully built on 31 December 2026 JST. FoldCore is the
MIT-licensed general folding proof from Henrique Balieiro, with the license
included. The infinite geometry, fold masks, local patch composition and
distinct-choice counting are verified by the ordinary Lean kernel. The
the catalog of finite pre-growth trajectory checks
currently uses native_decide, so their results trust the Lean evaluator and
compiler; this is not yet a pure-kernel-only proof.

- Geometry.lean: actual 42-block affine geometry, closure and nonperiodicity condition.
- ConcreteMasks.lean: finite fold and protection masks.
- PatchChain.lean / CatalogCore.lean: composition theorem and finite-checker soundness.
- StringCatalog.lean: all 58 options and pairwise avoidance certificates.
- KernelPairs.lean: all 465 ordered interval pairs and all 31 interval-state links (including the final link to the growth law) now checked with the ordinary kernel only.
- BlockProof.lean: first growth group and perpetual validity.
- SelectedProof.lean: every valid selection in the concrete catalog is never eventually periodic.
- CompactFamily.lean / CountProof.lean: exactly 983,040 distinct choices, and every corresponding coordinate set contains 1,580 cells.

The final coordinate-list bridge now checks successfully as well:
**CompleteFamily.lean**, theorem family_never_periodic, applies to every
selection from the explicit choice_groups.json coordinate family. Together
with family_exact_count, family_cardinality and family_distinct it proves
983,040 distinct finite starts, each with exactly 1,580 black cells, which
never have eventually periodic turns.

The exact count and choice-list uniqueness depend only on propext and
Quot.sound. The final permanent-trajectory theorem also uses Classical.choice
and one named native_decide-generated finite-computation axiom. There is
no sorryAx, admit or hand-added mathematical axiom. We make no claim of
pure-kernel-only verification of those finite computations. All sources and
the complete axiom audit are included.

The source and complete data are in proof-source.zip. Extract and run
bash build.sh using Lean 4.35.0. Python independent replay:
python independent.py all11.txt early.json; python composition.py.
The latter verifies the candidate single rejoinings, their support and time
independence, the product and the all-last-options combined orbit; gen_catalog.py
also independently checks every local interval and pairwise avoidance.


## Pure-kernel upgrade (31 December 2026 JST)

The final theorem has now been rebuilt with **four** rather than nine
compiler-dependent checks. All 465 pairs and the complete chronological
chain have pure-kernel proofs. The fixed 1,565 coordinates are expressed
as 33 literal chunks; length, pairwise ordering/no duplication, and
disjointness from the choice groups are all checked by the ordinary kernel.
The ordered coordinate list is exactly the previous hexadecimal list
(see coordinate-identity.py and previous-compact-family.txt).
The count, distinctness, and cardinality theorems contain no native axioms.
The first upgrade left four native checks. See the subsequent upgrade below.

## Further pure-kernel upgrade (31 December 2026 JST)

The same final coordinate-family theorem now depends on **one** named
native_decide computation rather than nine. KernelInitialPure.lean proves
the complete starting coordinate-to-board identity in 34 chunks.
BitReplay.lean, PackedRows.lean and BitVisited.lean prove a sound packed-bit
representation and a checker for reads, state transition and visited region.
GroupData.lean, GroupWord.lean, GroupMasks.lean and GroupShard0–7.lean check
all 21,224 moves of the first growth group in 60 chunks (44 original blocks),
with an explicit word identity and exact endpoint/mask checks. GroupPure.lean
and PureBlockProof.lean derive the same infinite-growth invariant in the
ordinary kernel. All these results were rebuilt with stock Lean 4.35.0 and
--trust=0.

Only catalog_checks (the 58 finite pre-growth option trajectories) is still
compiler-dependent in family_never_periodic. No sorryAx or hand-added
mathematical axiom. The separate count, cardinality and distinctness proofs
remain pure-kernel.
