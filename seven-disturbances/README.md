# Seven disturbances of Langton's ant — kernel-checked

## Main result

Start on an entirely white infinite grid, from (0,0), facing north.
A read is indexed by the number of ordinary steps already taken (the
first read is numbered 0). Just before the ordinary reads at precisely
123, 441, 444, 450, 746, 1576, 1601, flip the current square without
turning or moving the ant. After the last external flip, use only the
ordinary Langton rule.

Theorems in SevenFlips.lean prove the resulting ant has no eventual
positive turn period, and describe the exact infinite expanding spiral:

* `exact_intervention_times`, `exactly_seven`: the literal schedule.
* `seven_disturbances_nonperiodic`: every positive period is excluded.
* `seven_disturbances_no_highway`: in particular period 104.
* `seven_disturbances_lap_word`: all turns of every double lap.
* `seven_disturbances_lap_pose`: at the start of double lap m,
  position (-26-4m,17+4m), heading west.
* `double_lap_length`: length 3760 + 512m.

The ordinary update at time 11623 is the first read of the formula.
The corresponding origin of suffix time is 10022 steps after the final
external flip at time 1601 (before that step's ordinary read).

The direct proof replays the seven disturbances using a verified
bitboard simulator, proves the exact lap-zero data and verifies the
folding induction. This is not a finite-time simulation used as a
heuristic inference.

## Optional comparison with an ordinary eleven-cell start

`Bridge11.lean` proves `same_state_at_1602`: the state after the
ordinary update numbered 1601, including all the external flips, is
identical (all cells, position, direction) to the ordinary ant after
1602 updates starting from the 11 cells below, at origin facing north:

-2 1; 3 4; 4 4; 5 5; 4 7; 3 8; 4 8; 5 8; 5 9; 6 9; 5 10.

The theorem `eleven_nonperiodic` follows. The direct seven-intervention
proof is independent of the eleven-cell construction. This result is
not a claim that seven initially black squares suffice or that the
eleven-cell example is globally minimal.

## Build and audit

Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
No Mathlib. Run:

    LEAN=/path/to/lean bash build.sh

All modules were compiled with `--trust=0 -j1 -s262144`.
`Certificate.lean` evaluates the finite checker with `decide +kernel`,
not `native_decide`. The final log audits ten endpoints: only standard
axioms propext, Classical.choice, and Quot.sound appear; no sorryAx.
The optional comparison also uses `decide +kernel`.

## Attribution

The generic folding checker (FoldCore.lean) is adapted from Henrique
Balieiro's MIT-licensed Naskrecki9.lean:
https://github.com/henriquebalieiro/langton-ant-10-squares/blob/main/lean/Naskrecki9.lean
(blob d46534c336e88d26b14ca6b950cd1f2ad1fa33fa).
One proof term in reads_iff was adjusted to Lean 4.35.0 without changing
its statement. The original concrete nine-cell certificate is omitted.
See LICENSE. The folding induction is due to Benjamin Gundersen; the
double-lap form to offroad-ant, as described by Peiyuan Cai. The
disturbance schedule was supplied by blueprint202609.

## Ten-cell reduction and relation to the known nine-cell start

The following ten-cell configuration was found by removing (3,8) and
(4,8) from the eleven-cell configuration and adding (2,7):

-2 1; 3 4; 4 4; 5 5; 2 7; 4 7; 5 8; 5 9; 6 9; 5 10.

`TenCells.lean` proves its nonperiodicity, as well as the exact same
double-lap grammar and lap-start positions as the seven-disturbance
trajectory. The ten-cell ant starts the exhibited regular double laps
at step 11611, twelve ordinary updates earlier than the seven-disturbance
and eleven-cell trajectories (step 11623). The turn strings include
connecting words of lengths 263 and 271. In the author's comparison of
collected examples, these corners were not present; this is a report
about that collection, not a proof of global novelty of the spiral type.

Replacing (5,9) and (6,9) with (5,14) in the ten-cell start gives the
already-published second nine-cell start of [Henrique Balieiro](https://github.com/henriquebalieiro/langton-ant-10-squares#nine-black-squares).
This is an exact coordinate relation, not a new nine-cell discovery or
a proof of minimality. The known minimum record is nine cells; eight
or fewer remain open.

## Single-cell deletion checks

`verify_deletions.py` independently checks all 11 single deletions from
the eleven-cell start and all 10 single deletions from the ten-cell start.
Every resulting board has a certified permanent standard highway by
step 20000. The finite check compares the pre- and post-period boards in
the moving frame; any discrepancy is tested against every forward
read-ray. It also verifies the 104-turn word is a cyclic shift of the
blank-board highway. See deletion-results.json. These deletion checks
are exact integer computations with a mathematical induction argument,
not Lean theorems. They prove deletion-criticality of these two boards,
not minimality among all finite starts.

`TenCore.lean` and `TenCells.lean` use the same independently verified
checker and the exact same wall-and-joint certificate as the seven
disturbances. Their final axioms audit is in logs/TenCells.log.

## Stronger restricted exclusion and earlier alignment

Let U be the union of the 11-cell and 10-cell starts (12 cells).
`node verify_union.mjs` checks all 2^12 subsets of U, excluding the two
spiral seeds whose proofs are above. All 4094 remaining subsets have
exact permanent standard-highway certificates; the latest certified
onset is step 73400. There are no unresolved cases in this finite
family. This includes every subset with nine or fewer black cells
and every proper subset of either spiral seed. It does not rule out
any placement outside U, any different initial pose, or arbitrary
8-cell starts. These are exact integer certificates, not Lean proofs.
See union-results.json for the complete results, including masks,
onsets and shifts.

At step 1671 of the 11-cell start and step 1659 of the 10-cell start,
both ants stand at (2,7), east. The only black cell exclusive to the
11-cell board is (1,7); exclusive to the 10-cell board are (1,5),
(2,5),(3,7),(4,7). The five differing cells are absent from the
remaining prefix reads and from every fold-preimage of the base
double lap's read set. Thus the complete position and turn tails
agree with a 12-update offset, although the boards are not identical.
The finite prefix and fold-iterate check is in
`verify_alignment.py` and alignment-results.json. This earlier
alignment conclusion uses the certified folding grammar and a
mathematical agreement-on-future-reads argument; it has not separately
been formalized in Lean.

## Extension to 13 cells (26 December 2026)

Add (5,14) to U. With the same fixed initial pose, all 8,192 subsets of this 13-cell set have been classified. Exactly four are nonperiodic:

| Initial black cells | Start | Basis |
|---|---|---|
| 11 | Original eleven | Direct Lean proof above |
| 10 | Original ten | Lean proof above |
| 10 | Eleven minus (5,9),(6,9), plus (5,14) | Exact folding certificate and infinite tail comparison below |
| 9 | Published second Balieiro nine | Published Lean proof, independently replayed folding certificate |

The new ten-cell coordinates are:

```text
-2 1; 3 4; 4 4; 5 5; 4 7; 5 8; 5 10; 3 8; 4 8; 5 14
```

All remaining 8,188 subsets have exact permanent standard-highway certificates, with zero unclassified cases; the latest certified onset is 76,158. Thus the minimum is exactly nine **within this 13-cell set, with the ant at (0,0) facing north**. No claim is made about eight cells elsewhere. In particular, the 12-cell conclusion applies only to subsets of U with this pose. It changes when (5,14) is added, because the previously published Balieiro nine then lies in the family.

The second ten-cell start at step 10,035 and the published nine-cell start at step 10,023 have the same pose (-24,15), west, and differ on the five cells (1,7),(1,5),(4,7),(2,5),(3,7). The exact folding certificate shows that the nine-cell ant never reads any of them afterward. Hence the entire future turn and position sequences coincide with a twelve-step offset, and the second ten-cell seed is nonperiodic. This is a different double-lap grammar (3504+512m) from the first two new starts. The nine-cell grammar is reproduced from Balieiro's MIT-licensed [Nine2.lean](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/main/lean/Nine2.lean); the finite check also verifies its label preimages and discrepancies. The second ten-cell conclusion and the 13-cell exclusion have not been separately Lean-checked.

```sh
node verify_union13.mjs
node verify_nine_alignment.mjs
```

Complete finite results are in union13-results.json and nine-alignment-results.json. The author reported the same four exceptions using a separate program.
