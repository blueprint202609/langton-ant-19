# A 6,654-black-square double spiral of Langton's ant

**Private release candidate, 27 December 2026.** From the 8,318-square double spiral discovered by **Benjamin Gundersen (404RubberDuck)**, we kept the eight corner words and reduced straight-wall repetition counts to (1,17,24,1,33,59,66,43). This reduces the initial support by 1,664 squares (~20%). It is not a claim of global minimality or a new kind of spiral.

Ant starts at (0,0), north; x east, y north. Initially black squares in board.txt, all others white; right at white and left at black, then flip and move.

## Statement
The prescribed successive two-lap blocks, numbered n≥0, have 19,192+256n turns, net translation (−2,2) and unchanged north heading. The two visits to each corresponding side move 9 outward and then 7 inward. The northwest join connects sides with opposite expansion signs, so crossings continue. In particular T(n)=128n²+19,064n, R(T(n))=2n+O(1), and R(t)/sqrt(t)→1/sqrt(32). The turns cannot become periodic: after taking at most four copies of any eventual turn period to restore heading, the path would be bounded (zero translation) or linear (nonzero translation), neither compatible with positive square-root growth.

## Finite certificate for all time

The eight corner words are O+V^33+J+F+T^9, F+T^13 (three times), F+T^10+K+V^2+O, O,O,O; the primitive wall is V in words.txt. A two-lap block is these corners, each followed by V^(a_i+n), with the eight counts above.

We independently checked the first 25 two-lap blocks (556,600 steps) and the next first corner (2,899 steps), reaching (-154,-195) west after 559,499 steps. Four-lap groups then repeat with each wall count increasing by two and displacement (-4,4). Base four-lap group length 51,440, end (-158,-191) west. The finite replay ends at step 610,939. This is dramatically shorter than our earlier 74,683,224-step affine-bound certificate (and a separate version starting before the first corner needs 608,040 steps).

The separable fold f(x,y) has bands [-5,-1) and [-200,-196), with
    f1(lo,hi,z)=z+4 if z<lo, z-4 if z≥hi, otherwise z.
Use the two shifted consecutive pairs starting immediately after corner zero as group zero. For each letter j in a fixed corner or one primitive wall word, the family of positions in group m is
    l_j + m g + c u, 0≤c<a+k m
where u is axial stride ±4 for a wall, zero for a singleton corner, k is 2 or 0. Finite endpoint checks verify that on each coordinate the two ends of each row are respectively below, in, or above the fold band according to their slopes (-4,0,+4). More precisely, lower and upper endpoints satisfy LowOK and HighOK in FoldCore.lean (the very same arithmetic conditions explicitly checked in verify.cpp and verify.py). For a row with stride 4, these inequalities and the residue class imply row_m(f(z)) iff row_(m+1)(z); the fixed coordinate obeys the same endpoint identity. Each row contributes at most one hit to a particular square. For two letters of the same block that hit the same square, their copy indices have fixed difference determined by the two letter locations and the stride, so the relative chronological order is preserved by folding. The order between blocks and within a copy is unchanged. Thus each square's ordered visit word is the same as the visit word of its fold in the preceding group.

Let B0 and B1 be the grids before/after the checked group, R the read set of that group, D={z:B1(z) differs from B0(f(z))}. D is finite: preimages of B0 can be enumerated by the nine shifts in {-4,0,4}² followed by checking f. Both Python and C++ compute exactly |B0|=27,501, |B1|=29,157, |R|=20,210, |D|=3,906. The set E obtained by repeatedly applying f to D starting at f(D) has 23,504 squares, is closed under f, and is disjoint from R. Therefore no member of D is read in any group after group zero.

For the prescribed word of each group, consider the hypothetical board obtained by applying its toggles. The parity relation from the affine rows says parity of visits in group m+1 at z equals parity in group m at f(z). Consequently B_(m+1)(z) XOR B_m(f(z)) is independent of m, equal to the initial discrepancy bit supported on D. At every read in group m, its fold^m image is in R; the discrepancy cannot affect it because E is closed and disjoint from R. Inducting in m, the colour at that read's initial group state equals the colour at its fold^m image in B0, and the prior visits in the group have the same ordered letters. The checked group-zero reads therefore force every later prescribed turn. This establishes the actual infinite trajectory, not merely a long observed prefix.

The independent finite verifiers check this proof's full data, with no solver or approximation. Run `./replay.sh` (Python 3, C++17). Original read logs are included. Source: [Gundersen's original MIT-licensed double-spiral repository](https://github.com/404RubberDuck/langton-ant-research/tree/619c3193a6d0965a8d3f2414e0a1348cce75ced7/two-lap-spiral). The folding method is credited to Gundersen; generic Lean folding lemmas extracted from Henrique Balieiro's MIT-licensed FoldCore in the blueprint202609 project; both licenses included.

## Lean audit and remaining boundary

The following files were actually compiled on Lean 4.35.0, trust=0 (no sorryAx or added axioms):
- FoldCore: existing general formal folding induction and nonperiodicity theorem, with generic checker extracted.
- Words / SplitGeometry: concrete 32-block four-lap geometry, closure, drift and break condition, all infinite row invariants as consequences of the generic theorem.
- RowReplay: new sound row-tree finite replay algorithm; TestSmall certifies the first 512 turns with four 128-turn checkpoints using kernel decide.
- FoldMasks / ConcreteMasks: concrete 512 row bitmask check, margin, global difference safety and all-folds nonintersection of the actual encoded B0, B1, R and protected set E; kernel decide. These encode the actual finite data computed by verify.py; regenerate_masks.py reconstructs them byte-for-byte.
- CompactConditional: **conditional** actual-trajectory/nonperiodicity theorem, with the unformalized finite premises kept explicit. No placeholder axiom.

What is NOT yet a full Lean proof: the 559,499-step prefix from board.txt, the base 51,440-turn Reads, identification of exact base update and read set with the encoded B1 and R, and the external coordinate-list-to-tree equivalence. All of those are checked exactly by the two independent finite programs and are justified by the mathematical proof above. The complete mathematical computer-assisted proof is available, but we do not label the full 6,654-square statement as a kernel-closed proof. This is a suitable compact verification target for subsequent full Lean work.

