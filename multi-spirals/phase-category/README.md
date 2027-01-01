# A phase category for multiple Langton-ant spirals

**Research toolkit and formal lemmas, 2 January 2027.** This is a general framework for constructing and excluding specified classes of multilayer spirals, separated from the [five-lap example](../r5-five-laps/README.md). It is not a proof that every ant orbit is a highway or spiral, nor a proof that spirals of every rank exist.

[Japanese overview](README.ja.md) · [Definitions and theorem statements](THEORY.md) · [Lane laws](LANE-LAWS.md) · [Algorithms and reproduction](METHODS.md) · [Lean source](lean/) · [Verification](verification/) · [Tools](tools/)

## Two levels

1. **Global phase category.** Ports carry an ordered list of lane phases and a wall direction. Edges are typed local modules with a rank permutation, a macroscopic corner turning number and an affine phase voltage. Closed paths are screened for an r-cycle, total turn +4, compatible phase and nonshrinking walls. Integer seam lengths, generation shifts and global history validity must still be checked.
2. **Local history relation.** A lane is a relation between the incoming and outgoing trail at each angular column. Each exact column transition retains the ordered cell-read constraints, not just total charge or displacement. Projected trail automata are joined by synchronous relational product; equal boundary states can be merged and a witness reconstructed backwards. This is how a large family of words is represented without enumerating the words one by one.

The five-lap example validates the combination: the global construction was reduced to a missing outermost swap, S12; a free column-boundary search over the two-lane 104/71-step exchange trail yielded three compatible followers of 160, 304 and 342 steps. The published full orbit has 2,826,281 initial black cells, displacement (2,2) per five laps, 4,709,060 steps in generation zero and +640 steps each succeeding generation.

## Formal results and status

The Lean files are standalone (Lean 4.9.0; no Mathlib). They formalize general algebraic/combinatorial lemmas and selected finite catalogues. They do **not** formalize the entire dynamical lifting or the R5 permanence theorem. See [the verification index](verification/README.md) for the exact checks and their status.

| Theme | Sources and result |
|---|---|
| Path category / monotone obstruction | [R5CategoricalObstruction](lean/R5CategoricalObstruction.lean): closed paths in a monotone fibre fix a common rank; exceptional-edge budget |
| Rank and historical groupoid | [R5GaloisRank](lean/R5GaloisRank.lean), [R5ExactGroupoid](lean/R5ExactGroupoid.lean), [R5NeutralMonotone](lean/R5NeutralMonotone.lean), [R5PhaseInvariant](lean/R5PhaseInvariant.lean): **catalogue-scoped** obstructions, not universal nonexistence |
| Affine voltage / charge | [R5PhaseVoltage](lean/R5PhaseVoltage.lean), [R5PhaseChargeQuotient](lean/R5PhaseChargeQuotient.lean), [R5ChargeBridgeSupport](lean/R5ChargeBridgeSupport.lean), [R5InverseSpacing](lean/R5InverseSpacing.lean) |
| History composition / finite frontier | [R5HistorySplice](lean/R5HistorySplice.lean), [R5CellHistoryMonoid](lean/R5CellHistoryMonoid.lean), [R5PureVTail](lean/R5PureVTail.lean), [R5FiniteLookback](lean/R5FiniteLookback.lean), [R5ShiftedPhaseFrontier](lean/R5ShiftedPhaseFrontier.lean) |
| Typed reversal | [R5RayReversal](lean/R5RayReversal.lean), [R5InverseHistory](lean/R5InverseHistory.lean), [R5PhaseShiftedInverse](lean/R5PhaseShiftedInverse.lean), [R5InverseLanguage](lean/R5InverseLanguage.lean) |
| Trail language category | [R5TrailLanguageProduct](lean/R5TrailLanguageProduct.lean), [R5MacroProduct](lean/R5MacroProduct.lean), [R5LanguageBisimulation](lean/R5LanguageBisimulation.lean), [R5TypedGeneratorReduction](lean/R5TypedGeneratorReduction.lean), [R5WeightedTrailCategory](lean/R5WeightedTrailCategory.lean) |
| Lane laws | [Eight kernel-checked sources](lean/lane-laws/) and [original logs](verification/lane-laws-20270101/); exact boundary search in [tools/free-search](tools/free-search/) |
| Pumping | [R5PumpingRelation](lean/R5PumpingRelation.lean), [R5PumpedDetour](lean/historical/R5PumpedDetour.lean), [R5PumpedProfile](lean/historical/R5PumpedProfile.lean): generic iteration lemmas and specified concrete checks |

## Reuse

Run `bash reproduce.sh` for the reference algebraic checks, historical 617-word frontier closure and independent verification, and the 24 main plus eight lane-laws Lean files if Lean is installed. `bash reproduce.sh advanced` runs the larger catalogue's exact positive literal-pair control; `bash reproduce.sh r5` checks the public five-lap board and formula with the separately written C++ verifier. Run `bash reproduce.sh lane-laws` for just those eight files, and `bash reproduce.sh free-search` for recorded trail counts and free witness reconstruction. For the original exploratory solver, a return code alone is not a certificate; the positive reproduction wrapper reports incomplete runs as UNKNOWN. See METHODS.md before changing bounds or catalogues.

The historical reports are retained as a development record. Their dates and finite search scopes matter; statements that R5 was not found are superseded by the published five-lap construction. Formal inverse arrows are not assumed to be physically realizable.

## Further work

[CalibratedGhosts / Uriel](https://github.com/nasqret/langton/issues/1#issuecomment-8293511140) proposes an exact gap criterion for pure periodic V walls and a uniform seam-length condition for separated rectangles. See [lane criterion](https://github.com/CalibratedGhosts/ant-windows/blob/526d85abfe01d09d65cae775b2ed2fd88e9a2094/five-laps/LANES.md) and [seam argument](https://github.com/CalibratedGhosts/ant-windows/blob/526d85abfe01d09d65cae775b2ed2fd88e9a2094/five-laps/SEAMS.md). These are external contributions to the physical lift, not an arbitrary-r existence proof.

## Credit

Benjamin Gundersen (404RubberDuck) discovered the two-, three-, and four-lap spirals; the 32-step V wall, the 104/71 exchange and the folding method originate in his work. See [his repository](https://github.com/404RubberDuck/langton-ant-research) and its MIT licence. The five-lap construction and phase/history framework were developed in this project with substantial AI assistance. Public mathematical claims are subject to independent review. The work does not claim priority for general category theory, automata theory, the group-theoretic lemmas, or the underlying ant wall primitives.
