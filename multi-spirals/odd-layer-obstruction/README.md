# Odd-layer obstruction for stride-two spiral walls, and a progress report

**30 December 2026 · blueprint202609 · AI-assisted research, not yet externally refereed.**

## Main result (Lean verified; arbitrary word lengths)

A *stride-two wall word* means an arbitrary finite ordinary left/right turn word whose geometric walk starts at `(0,0,N)` and ends at `(-2,0,N)`. We use the usual ant convention (white/right, black/left); the geometric walk itself does not assume the word is a legal ant trajectory.

Consider a collection of r such wall words, each with an arbitrary integer translation. In the straight-wall bulk model, their longitudinal copies have translation `(-2,0)`, and their repeat groups have translation `(-2,2)`. The four lattice cosets can be labelled by (y mod 2, (x-y) mod 2). For each coset the complete read history consists of the reads of the translated words in that coset, once each, in some chronological order. Assume each such history starts on white and alternates in colour. **Then r is even.**

This excludes r = 1, 3, 5, 7, … in this model, with no restriction on word length, the choice of words, or relative phase or position. Even r ≥ 4 remains open. The theorem does not exclude every possible odd-fold spiral: one must first prove that a proposed actual spiral admits these complete, initially-white, four-coset bulk histories. A different repeat-group lattice, additional reads by corners, a different longitudinal stride, or a non-affine wall need not satisfy the hypothesis.

More generally, when the same complete four-coset accounting applies to words with restored heading and even endpoint coordinates (A,B), the number of layers with A+B ≡ 2 (mod 4) must be even. This includes mixed displacement classes, but does not assert that different physical strides automatically fit one four-coset lattice.

### Exact proof idea

For a word whose heading is north at the beginning and end, number its horizontal/vertical pairs. Let u be the vertical heading at entry (north +1), v the horizontal move (east +1), w the following vertical move (north +1). Its two signed read charges are uv and -vw. At the beginning of the pair the y coordinate has parity j mod 2, and both reads have the same y. Their x-y phases are opposite.

Write q[a,h] for the signed sum of the read colours (right +1, left -1) with row parity a and diagonal parity h. The two weighted sums satisfy
```
q[0,0] – q[1,0] ≡ A+B (mod 4)
q[0,1] – q[1,1] ≡ A+B (mod 4).
```

Here is a direct local potential proof. Set F(y)=0 for even y, -1 for odd y. As each pair is executed, the following expressions remain zero modulo four (initially x=y=0, u=1 and all charges zero):
```
q[0,0] – q[1,0] – x – y – (1-u) – F(y)
q[0,1] – q[1,1] – x – y + F(y).
```
The update is an identity for the eight combinations of vertical heading and two turns, with either parity of y. At a restored north heading and even y, the extra terms vanish. A restoring north heading requires an even number of turns, so pairing the word places no restriction on its length beyond its given endpoint.

Translating a layer permutes the two parity bits, possibly reversing the difference's sign. A residue of 2 modulo four is unchanged by a sign reversal. Each stride-two layer therefore contributes 2 modulo four to both differences. In a legal aggregate read history, each signed read sum is either 0 or 1: the history starts white and reads alternate. Hence each aggregate difference is in {-1,0,1}, but it is congruent to 2r. Odd r is impossible.

For the mixed-displacement version A+B is even, so either 0 or 2 modulo four, also unchanged by negation. Summing implies that the number of class-2 layers is even.

The two lattice generators span the even-coordinate sublattice. The Lean proof checks that equal parity labels are equivalent to existence of a pair of integer copy indices, and that these indices are unique. This is why the four ray labels count all template reads once each, when complete bulk histories really are present. The order of reads in a legal history is allowed to be *any permutation* of them in the proof; the true geometric chronological order is a special case.

### Formalization

[OddLayer.lean](OddLayer.lean) uses only Lean's core libraries and the standard kernel. It defines unpaired compass turn words and an actual geometric read-event trace, proves that the paired model preserves the trace and endpoints, and accounts for geometric translations and permutations of read events explicitly.

- `no_odd_strideTwo_raw_strip`: final result on arbitrary ordinary turn words.
- `bulk_coset_iff` and `bulk_copy_unique`: exact lattice-coset and copy-index statements.
- `even_classTwo_layers`: the mixed-displacement refinement at the charge level.
- `Controls.lean`: a positive two-layer straight-wall control, not a finite-start spiral.

Reproduction:
```sh
lean --version
lean --trust=0 -o OddLayer.olean OddLayer.lean
LEAN_PATH=. lean --trust=0 Controls.lean
```
Tested with Lean 4.9.0, commit 8f9843a4a5fe, no Mathlib, no native_decide. [Kernel log](lean-final.log): exit 0, 61.610 seconds, peak RSS 698,964 KiB (one environment). The printed dependencies of all final theorems are subsets of the standard three (propext, Classical.choice, Quot.sound). No sorryAx or additional axioms. The short finite path check scripts are independent controls, not the proof.

## Relationship to public results

The closest public work we found:

- [cyj-hashtag, Mathematics notes](https://github.com/cyj-hashtag/langtons-ant/blob/main/math/NOTES.md), §§5.3, 7, 9–12: separate row/column and incoming-heading accounting, an obstruction on wall shifts, exclusion of highways with axis displacement two, and obstructions for repeating convex corners and equal clean walls. See [Naskręcki's review](https://github.com/nasqret/langton/issues/1#issuecomment-8142579802). Our combined row/diagonal parity law is proved directly for any word; the odd-layer conclusion is about the superposition of arbitrary words in a four-coset bulk, not a new proof of those highway or corner theorems. We do not assert complete literature priority.
- [Aether-254, WallMemory.lean](https://github.com/Aether-254/langtonsant/blob/16fa61424ab47da054113529a3523a26758ece2d/WallMemory.lean): the V32 and J0/J1 walls have longitudinal widths 4 and 6, respectively. Their formal memory result is not ruled out by the stride-two obstruction. Multiple lap phases in a wall word do not by themselves establish a finite-seed triple spiral.
- [LiftoffLumberjack, VisitSchedules.lean](https://github.com/LiftoffLumberjack/langton/blob/032927f6cd33513cea0264b0a7ca0520c7c262d7/lean/LangtonAnt/VisitSchedules.lean): formal visit schedules connect a predicted read history to the actual ant's motion. That is relevant for the remaining global realization step; our proof does not claim such a connection for every unknown spiral.
- [hggy6frdch-hue, langton-wall-memory](https://github.com/hggy6frdch-hue/langton-wall-memory): actual and conditional memory results with explicitly scoped slots, not a claimed general triple-spiral construction. [Discussion](https://github.com/nasqret/langton/issues/1#issuecomment-8146981239).
- [cyj-hashtag's triple search](https://github.com/nasqret/langton/issues/1#issuecomment-8140531170): 428 local nested-corner arrangements, without a complete exchanged three-layer corner. That is not a universal exclusion. Our obstruction does not use their finite search as a premise.

## Current reduced double spiral: 1,855 black cells

The [public 1,870-cell example of Aether-254](https://github.com/nasqret/langton/issues/1#issuecomment-8209129108), reduced from cyj-hashtag's 2,560-cell example, was independently checked [by the project maintainer](https://github.com/nasqret/langton/issues/1#issuecomment-8209611574). We used that board as the starting reference, allowing reverse-time synthesis with future-dead cell edits, then combining compatible deletions. The resulting [1,855-cell board](r2-1855/seed1855.txt) is a reduction of that geometry, not a new spiral type or a proven minimum.

Reproduce the exact fold certificate in `r2-1855/`:
```sh
cd r2-1855
python3 verify.py
```
The two-lap group starts at step 3,861,753, base length 90,648, growth 1,024 turns per successive group, with 34,177 squares read in its first group. Folding by four in both coordinates and checking the folded exceptional read set gives the induction certificate. The finite certificate is independently regenerated from the coordinates; [verification log](r2-1855/verification.log). **This is not yet a Lean proof of the 1,855-cell seed.** The Lean proof above is for the odd-layer obstruction, not this example.

## Finite geometry search, independent of the theorem

These are bounded word catalogues of local straight walls and do **not** prove that no triple or higher spiral exists. A legal partition of local straight-wall reads need not decompose the whole ant trajectory; corner exchange remains a separate obligation.

- For 11 specific stride-four wall words (four of length 16, six of length 24, and V32), finite reduction of arbitrary relative shifts to mod-four representatives gives 43,124,400 three-layer conditions. 43,670 legal, none primitive, and none with a connected canonical adjacent-white/black pairing graph. Explicit sorting and a separate row-frame transducer agree.
- Expanded stride-four catalogue: all 229 locally and row-wise alternating words of length ≤20 with displacement (-4,0) and restoring north heading, plus V32 (230 words). Charge-profile and first-pair row constraints, and canonical relative-shift bounds, lead to 1,288,228,600 further three-layer candidate tests. There are 14,086 legal representative conditions, zero primitive. These counts are representatives, not isomorphism-class counts. All five shards completed.
- Necessary travel budget and directed read-waypoint tests reduce the tested 16-step wall corner model at corner lengths ≤17 from 83,826 candidate geometries to 13,932. All remaining conditions were tested, no valid corner pair. At 24-step walls, 44,330 remaining geometries tested, 48 charge-compatible pairs but none with correct full read order. The same 48 geometries are still excluded with both corner lengths ≤23. These are fixed bounded geometry tables (16-step endpoints of L1 norm ≤9, relative x in [-20,20]; 24-step endpoints of L1 norm ≤7, relative x in [-12,12]), not universal lower bounds. The generators and exact enumerators are included.
- The 707-word expansion including 24-step words and even-layer searches are ongoing. No general r≥3 existence or nonexistence result is claimed.

Reproducible stride-four wall code and logs are in [catalogue/](catalogue/). The general **stride-two odd-layer theorem is mathematical and Lean-verified, not extrapolated from this finite search**.
