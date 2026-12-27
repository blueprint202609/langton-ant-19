# Smaller double spirals and nonidentity corner cycles
27 December 2026. Exact integer proofs; no claim of minimum or general r>=3 exclusion.

The earlier 6,654-cell seed and the original 8,318-cell Gundersen construction use the same two-width spiral. This investigation adds six structures beyond that baseline, including four wider choices and two cycles with nonconstant interfaces.

| Directory | Original constructed seed | Reduced seed |
|---|---:|---:|
| original-width | 6654 | 6229 |
| new-width | 6826 | 6253 |
| width-family-m2 | 6998 | – |
| width-family-m3 | 7170 | – |
| width-family-m4 | 7342 | – |
| nonidentity-cycle | 6617 | 6297 |
| shorter-graph-cycle | 6213 | **5929** |

reduced-board.txt is normalized to (0,0), north; coordinates east/north. The minimum found is 725 cells (10.90%) below 6654, 2389 cells (28.72%) below 8318. It is not merely an earlier state of the original two-width spiral: the new affine corner cycle has interfaces (-7,1) -> (17,1) -> (11,3) -> (9,1) -> (9,1), and initial wall counts (0,0,2,0,16,58,49,42). The first two laps have 16,728 turns; each pair increases by 256 and translates (-2,+2). The limiting radius coefficient remains 1/sqrt(32). All six new affine grammars, as well as the four reduced starts listed above, pass two independent exact implementations.

## Verification
Run bash replay.sh (Python 3, C++17); no solver or network. Config gives K, four fold band endpoints, original seed size, ordered corner and wall blocks. Each verifier checks the original finite prefix, base four-lap word, affine geometry for all future groups, and the closure of the post-fold discrepancy under the fold. This is the mathematical infinite folding certificate used in the published 6654 proof. The two-lap groups have net translation (-2,+2), unchanged heading and linear length growth. The base four-lap group's ordered visits are preserved by folding, and the discrepancy never reaches a read cell; induction forces all later words. See the [prior proof](https://github.com/blueprint202609/langton-ant-19/tree/main/multi-spirals/double-6654).

For a reduced seed, the reverse witness contains the old phase, prefix length, unnormalized starting pose, black count, reversed turn word and absolute black coordinates. Each checker independently verifies the forward connection from its normalized seed to the old fold anchor. At that anchor, the two grids agree on every cell that will ever be read: for each cell of the finite symmetric difference, successive folds miss the certified base read set until the fold stabilizes. Hence the entire future trajectory is identical. In the 5929 case the bridge is 588,255 moves and all 786 remaining discrepancies are permanently unread. The geometric certificate uses 591,163 old prefix steps plus 48,560 base steps and 23,280 letter families.

The generic future-read equivalence and bridge lemmas in lean/OrbitEquivalence.lean passed Lean 4.35.0 --trust=0, only propext. The full certificates for these concrete starts are independently checked in Python/C++, not fully kernel-closed Lean proofs.

## Structural search
The search folder preserves the local corner/interface graph search source and historical logs. All six new examples are provided separately with directly replayable configuration data. For the prescribed catalogue, 1,334 directed local edges yield 4,360 four-corner cycles. 1,875 cycles with three sign reversals fail global wall-length compatibility: residual (2,2) mod 4, whereas each primitive wall V contributes an integral multiple of 4 along its axis. This is a scoped result, not a general theorem excluding three reversals. The nonidentity interface graph enables smaller paths rather than merely shortening the original dimensions.

## Toward r>=3
Use the new four width-family pairs, both switch and ordinary corner (eight bases). For a third catalogue corner, first test the charge condition, then exact longitudinal ordering using threshold intervals. Within the 1,993 canonical unit-charge profiles and specified diagonal shift domain (all shifts derived from a negative coordinate, otherwise -160..160), 4,681,664 placement tests yield 286,612 passes. Of these, all length <=150 placements plus 300 reproducibly sampled longer ones (572 placements total, 1,716 chronological insertion orders) were checked by the exact threshold method; zero time-order intervals survived. Separately inserting the valid single-layer corner O at all tested diagonal shifts -80..80 and every tenth shift -500..500, both parities and all orders, gives 7,272 exact order tests after 1,496 charge exclusions; zero feasible intervals. These exclude only the tested fixed pair insertion models. The charge test alone is clearly too weak, and changing existing corners jointly remains necessary. No r>=3 global orbit is claimed.

These are historical bounded experiments. The next investigation is documented in the sibling r3-joint folder. Reverse-search and graph-search code are retained as historical source; the exact reduced witnesses, not probabilistic optimization, are the evidence for the result. The public proof entrypoint is bash replay.sh.

Credit: original double spiral, word ingredients and folding principle Benjamin Gundersen (404RubberDuck), MIT; extracted generic Lean fold lemmas Henrique Balieiro, MIT. Licenses included. New structures are distinct relative to the previously examined baseline; no global priority or minimality claim.
