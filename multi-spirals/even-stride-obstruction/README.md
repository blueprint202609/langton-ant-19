# Even-stride conservation and chronological read coupling

Extension of [the odd-layer obstruction](../odd-layer-obstruction).

## Verified results

The model is a collection of ordinary Langton-ant turn words, each restoring the heading and translating horizontally by an even longitudinal stride. The complete chronological reads on each residue ray must start white and alternate. The physical phase is `(y mod 2, (x-y) mod s, heading)`, with `x-y+heading` even. These are bulk necessary conditions; closure of the corners, an orbit from a finite initial board, and the classification of arbitrary spirals remain separate obligations.

* **Stride 4:** four modular conservation laws leave exactly 10 of the 256 possible binary charge profiles (0, 4 or 8 residual black cells). This does not depend on the parity of the layer count. A legal, clean, *decomposable* three-wall straight-strip control is verified. Therefore a blanket odd-layer exclusion at stride 4 is false for this bulk model.
* **Arbitrary even strides:** for class 2 modulo 4, an odd collection must leave at least 4 residual black phases; in particular, no clean odd bulk exists. The finite-certificate checker proves conservation for arbitrary word lengths and layer counts. Certificates for s=2,4,6,8,10,12,14,16 were checked, and the laws lift to arbitrary integer multiples of their quotient strides.
* **Universal chronological decomposition:** pair consecutive white/black reads in each legal ray history. Join their layer labels by an edge. A split into two nonempty legal subcollections exists iff the graph has a nontrivial cut with no edge crossing it. Thus primitiveness is exactly connectivity, for every stride, layer count and word length. `lean/ReadCoupling.lean` proves this equivalence, not merely one direction.
* **Combining the two:** at stride 4, the eight charge vectors are nonzero, distinct and no two are negatives. `lean/CouplingCharge.lean` verifies that one signed phase cannot cancel and two cancel only with identical phases and opposite signs. In a clean primitive bulk this implies degree at least two at every layer; with exactly r cross-layer pairs, the coupling graph must be a directed r-cycle using a single coarse phase. This last graph-theoretic corollary is a mathematical derivation, not a separate Lean theorem.

`PeriodEight.ja.md` records a stronger algebraic reduction: four exact integer combinations of ordinary same-endpoint six-turn path differences prove 8-periodicity of the additive phase coefficients. The independent replay `verify_period8.py` checks these identities without a solver. Consequently, the additive modular obstruction on even stride s reduces to a quotient of size gcd(s,8), as proved mathematically in that note. The non-additive restrictions, including actual chronology and corner closure, do not disappear. The HNF completeness calculation and universal quotient descent are not claimed to be Lean-verified.

## Reproduction

Lean 4.9.0, standard kernel, `--trust=0`:

    LEAN=/path/to/lean ./build.sh

All verified theorems use only standard Lean axioms; see `lean/*.log`. No `sorry`, `admit`, added axioms or `native_decide` in the verified Lean sources.

    python verify_period8.py
    python certificates.py 16
    python coarse_census.py

The second and third scripts use SymPy for the exact lattice calculation. The finite search in `expanded24/` is limited to its 707-word catalogue, inclusive of the V32 reference; it is not a general impossibility proof. Of 7,876,244,924 candidate triples involving at least one 24-turn word, 5,628 legal triples were found, none primitive. The 3,846 legal seeds checked with independent graph and partition tests gave the same classifications. Mutation and splice experiments are exploratory only.

No general r>=3 spiral has been established or ruled out by these results. The new target is to synthesize a connected coupling graph whose chronological histories and corners close.

Japanese derivations and scope: [README.ja.md](README.ja.md), [PeriodEight.ja.md](PeriodEight.ja.md), [ReadCoupling.ja.md](ReadCoupling.ja.md).

To regenerate the exact 3,846 seeds (SHA-1 recorded):

    cd synthesis && python generate_seeds.py && sha1sum -c seeds.sha1 && python coupling_check.py
