# Joint search toward three-layer spirals
27 December 2026, JST. This note gives new necessary conditions, exhaustive finite checks in explicitly scoped models, and constructive candidate generation. No global r≥3 spiral has been certified.

## 1. Group shift and the charge convolution

Consider r isolated straight-wall layers built from V = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR, each translated by (s,s) per group, with positive integral s. Assume sufficiently distant cells in every residue class realize the full layer event list and no other parts of the orbit read them. As in the earlier isolated strip model, the lift of a read has coordinates
(X,Y) = (x_i + s g - 4j + p_x, y_i + s g + p_y).
For fixed layer and wall phase there is a unique unrestricted integer lift when Y ≡ y_i+p_y (mod s) and X-Y ≡ x_i-y_i+p_x-p_y (mod 4). At sufficiently distant interior cells, the actual copy bounds must include these lifts. This last isolation and clipping condition is a hypothesis, not a conclusion about arbitrary trajectories.

An alternating white-start list has signed charge (#R minus #L) in {0,1}. The complete charge over all s×4 residue classes is zero, since every layer contributes the balanced V word exactly once in total. Each residue charge is therefore zero. Summing over the four longitudinal residue classes for a transverse residue y and writing q(y) for the number of layers of height y mod s gives
q(y) + 2q(y+1) - 2q(y+3) - q(y+4) = 0.
The five row charges of V are (2,4,0,-4,-2); divide by 2.

Set d(y)=q(y)-q(y+2), e(y)=d(y)+d(y+1). The recurrence gives e(y+1)=-e(y) and d(y+2)=d(y)-2e(y). Iterating the latter by s pairs and using periodicity gives e(y)=0; then d is 2-periodic. Iterating q(y+2)=q(y)-d(y) by s pairs gives d(y)=0. Thus q has period two. For even s, r is a multiple of s/2; for odd s, q is constant and r is a multiple of s. In particular **s divides 2r**. The usual square affine growth grammar with equal side growth requires an even s (wall count increases by s/2). For three layers only s=2 or s=6 are possible within that even-shift grammar. This does not apply to unrelated wall words or nonisolated trajectories.

Lean 4.35.0 --trust=0: CyclicCharge.lean checks the explicit V row charges, periodic-sequence theorem, both divisibility theorems, and the s=4, r=3 contradiction. The full passage from a global orbit to isolation is not formalized or assumed automatically.

## 2. Unique s=6 straight strip for three layers

The preceding theorem forces one layer in each of the three residues of one parity. Translate the lowest height to zero; all layer heights are then even. For gaps >4, preserve the residue modulo 6 and compress to the smallest representative greater than four. Comparisons of visit times, residue membership, and same-height order are unchanged because the geometric wall has transverse width four. The possible adjacent gap representatives are 2,4,8,10, with their sum not divisible by 6. Permute the three heights to choose the chronological layer order and take the first longitudinal phase to be zero by translation; the remaining two phases have four choices each. This gives 768 representatives.

Exactly one survives: chronological (phase,height) = ((0,0),(0,2),(0,4)). In particular the genuine gaps must both be 2, not compressed large gaps. The s=6 strip is therefore the ordinary width-2 straight wall repeated in three consecutive groups; a novel s=6 spiral would require nontrivial corner changes, not a new straight strip. StripSix.lean verifies all 768 representatives and the unique result using kernel decide; the reduction to these representatives is the mathematical argument above. The independent general_strip.py tests the broader set of gap representatives for s=2,4,6,8: 982/4048, 0/6928, 1/10576, 0/14992 respectively.

## 3. Joint charge and exact relative-time search (s=2)

Build a diverse set of 731 unit-charge profiles, including 474 catalogue samples and 257 parameterized switch-corner words inspired by the newly found double spirals. Search relative diagonal translations and parity shifts, not just the canonical identity positions. For a defective pair, charge -1 forces a +1 at that ray in the third profile; charge 2 forces -1. Intersect bitsets indexed by ray and charge, then check every coordinate in the three supports exactly.

250,000 sampled pair attempts yield 187,465 distinct accepted pair placements for processing; 160,933 are defective but not already impossible for a unit third profile. 2,674 triple placements pass the full integer charge test, of which 848 fail the charge test for each of their three pairs separately. This is genuine joint charge compatibility, not proof of a valid ant path.

After common diagonal and parity translation deduplication, 2,667 triples remain. For each there are two chronological cyclic order classes; a cyclic permutation is absorbed by shifting the moved layer by one group, which does not change the ray translation or parity. The exact relative-time threshold-interval algorithm (general_order.py) tests all longitudinal group shifts in each class: 5,334 orders, including 18 detected constant contradictions and 5,316 infeasible interval systems; no local three-layer corner survives. This is the sampled profile family only.

## 4. Four-corner joint geometry and visit-bounded SAT

Generate four coupled input/output interface keys and enforce the cyclic layer shift at the last corner, rather than choosing independent corner endpoints. Absolute first-lap displacement is enforced modulo 4, and relative interface compatibility makes the remaining wall-length differences integral. Start with nonnegative wall lengths satisfying all difference bounds and increase opposite wall lengths if necessary; assemble_geometry.py independently reconstructs all 12 wall/corner junctions and verifies group translation (-2,+2).

Of 4,952 sampled cycles with qualifying endpoint geometry and box bound, 4,884 failed at least one local suffix-XOR linear system; 68 passed at all four corners. All 68 have explicit nonnegative integer wall counts and exact overall group displacement. This is a geometry and parity feasibility result, not a trajectory proof.

The new route-rank encoding uses K visits per cell rather than a fixed number of turns. Each active visit has one successor and predecessor except the start and terminal. A strictly increasing bounded bit-vector rank excludes disconnected cycles. The j-th visit to a cell reads its initial color XOR (j mod 2); total visits have parity initial XOR final. Heading sign, cell parity, exact nearest-neighbor moves, and boundary/terminal conditions are encoded. A satisfying model yields an actual path by replay; every path inside the box with ≤K visits per cell is representable. One pinned 303-turn known single-layer corner is a positive control (K=5, SAT, exact word reproduced). The three-layer searches use K=3 and per-instance timeout 5 seconds. For results and limitations see the final log summary below. No claim is made for paths leaving the boxes or with more visits; unknown is not unsat.

## Reproducibility

- python general_strip.py; bash lean/build.sh /path/to/lean
- python assemble_geometry.py regenerates the exact wall-count certificates from geometries.json.
- python joint_charge.py 250000 3000 regenerates the joint candidate archive from pool.json.gz; python order_scan.py SHARD 5 for SHARD=0..4.
- python gen_cycles.py rebuilds the sampled geometries; python route_rank.py SHARD 5 272 5000 3 runs the visit-bounded checks. python route_rank_control.py reproduces the pinned positive control.
- generate_pool.py is the original pool generator; first regenerate charge-profiles.json from the sibling multilayer/inputs catalogue and place it here. The exact pool is also included, compressed.
- Python modules in model/ include the exact ray/profile and linear-system routines; libz3.so.4 is required for the SAT route model. The threshold-interval and integer enumerations are not solver-dependent.

The earlier double-spiral construction, wall V and folding method are credited to [Benjamin Gundersen](https://github.com/404RubberDuck/langton-ant-research/tree/619c3193a6d0965a8d3f2414e0a1348cce75ced7/two-lap-spiral); see the sibling folders for license and provenance.

## Final SAT batch result
All 272 corner instances completed: 60 UNSAT, 6 rejected by the extra exact parity constraints, 206 UNKNOWN, 0 SAT. In 41 of 68 coupled geometry cycles at least one corner is excluded within the specified boxes and K=3; 27 cycles remain unresolved in that scope. No solver proof logs are kernel certified. The positive control is an independently replayed word.
