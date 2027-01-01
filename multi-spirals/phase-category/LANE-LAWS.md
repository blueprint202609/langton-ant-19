# Lane laws and the free boundary search: additions to the phase-category notes

Conventions are those of [THEORY.md](THEORY.md): ant headings N, E, S, W = 0, 1, 2, 3; C = x+y+h mod 2; u = x−y; a ray is (u, y mod 2), read in order of decreasing y; V is the 32-step wall word. In the northeast frame a W wall has ant heading N and an N wall has ant heading E, and the whole figure moves by (2,2) each generation.

"Checked" below means computed again on 2 January 2027 by `tools/lane_laws.py`, unless a line says otherwise. The Japanese version is [LANE-LAWS.ja.md](LANE-LAWS.ja.md).

## 1. Lane-order parity rule

**Statement.** Let X and Y be two lanes of the same parity C whose walls are disjoint at both ends. Let R_X(c), L_X(c) be the numbers of right and left turns of X at the cell c, and similarly for Y. Then

    Σ_c R_X(c) L_Y(c) ≡ Σ_c L_X(c) R_Y(c) ≡ 1 (mod 2)

if the two lanes leave in the opposite order to that in which they entered, and both sums are 0 if they keep their order.

**Proof.** Every move changes h by one modulo 2, so with C fixed the parity of x+y decides whether a cell is entered vertically and left horizontally, or the reverse. Each edge of the square grid is therefore used in one direction only, by every lane of that parity. Draw X slightly to the left of every edge it uses, and Y on the edges themselves. On a shared edge both run the same way, so this is consistent and the two curves can cross only inside cells. Take one visit of X and one visit of Y to the same cell. They enter by the same side or by opposite sides, and each turns right or left. In all eight cases the two strokes cross exactly when X turns right and Y turns left. The number of crossings is thus Σ_c R_X(c) L_Y(c), and it is odd exactly when the ends are exchanged. Interchanging X and Y gives the other sum. ∎

**With translations.** The same holds for X and any translate Y+(2s,2s). Exchange of order then means exchange relative to that translate, which includes a lane compared with its own later copies. So the cross-correlation of right turns with left turns is odd at every diagonal shift where the order is inverted and even at every other shift.

**Checked.** In the ten parts of the published five-lap spiral, at shifts s = 0, 1, −1, 7, −40: 548 comparisons, 17 exchanges, no exception. For 300 random pairs of turn words at 17 shifts: 8,151 comparisons, 788 exchanges, no exception. An earlier run on the published spirals with two, three and four laps gave 950 of 950, with 319 exchanges.

**Limits.** In a finite computation the walls must be at least 4 cells apart; closer than that, the cut ends of the walls meet and the count is meaningless. The rule is an identity satisfied by every pair of words, legal or not. It tells where an exchange must leave its trace; it does not make a word legal. The one-way property of edges is elementary and very probably known, and no novelty is claimed for it.

## 2. Cyclic-run evenness theorem

**Statement.** Let at least one fixed lane be a complete wall V^∞ in one direction, and suppose the fixed walls alone are read alternately on every ray. Let m further lanes cross them from V wall to V wall in the perpendicular direction, with arbitrary finite words in between. If all reads are legal, then m is even. Moreover, in the cyclic chronological order of the lanes, the number of crossing lanes between two neighbouring fixed walls is even.

**Proof.** Use the folded coordinates v = −x and k = −x−y, in which the fixed walls are vertical. Normalize the common parity so that k+h is even, and put sign R = +1, sign L = −1.

1. *Column charge.* For a path P let Q_c(P) = Σ (−1)^k sign(turn) over its reads in the column v = c, modulo 4. The function equal to 0 for v < c, to 2 for v > c and to 3−h for v = c changes by exactly the contribution of each step. So Q_c is 2 when P crosses the column completely, in either direction, and 0 when both ends lie on the same side.
2. *Gap charge.* Between two consecutive frozen reads of a ray, legal insertions have sign sum zero, because the frozen reads already alternate.
3. *Full columns.* In three consecutive columns of V, at offsets −3, −2, −1 from its origin, every residue of k modulo 4 is read at least once per period: 3,1,1,3, then 3,3,3,3, then 3,1,1,3. A frozen lane there cuts every ray of the right column parity.
4. *Counting.* Choose two such cuts in columns of equal parity. The set S of pairs (crossing lane, column) between them is a union of complete gaps, so its weighted sum is 0. Each element contributes 2, hence 2|S| ≡ 0 mod 4 and |S| is even.
5. Two cuts in the same frozen lane, two columns apart, give |S| = m. So m is even.
6. Cuts in two frozen lanes, 2s columns apart, give |S| ≡ s·m + n, where n is the number of crossing lanes between them in time. So n is even. ∎

**Example.** With three fixed walls and two crossing lanes among five, the two must be neighbours in the cyclic order: of the ten pairs only (0,1), (1,2), (2,3), (3,4) and (4,0) remain.

**Checked.** All eight one-step cases of part 1 at three positions; 18,240 random paths, 2,888 of them crossing; the table of part 3; and the count in part 6 for all 12,854 rank patterns with at most seven lanes of each kind (`tools/cyclic_run_check.py`).

**Lean.** The step charge, the gap charge, the full columns and the counting are formalized in [lean/lane-laws/](lean/lane-laws/), compiled by the author with Lean 4.9.0 at `--trust=0`; the [original logs and exact source hashes](verification/lane-laws-20270101/) are now included; all eight published lane-laws sources match the checked archives and passed the [fresh rebuild](verification/lane-laws-fresh-20270102.log) on 2 January. The passage from a real infinite trajectory to the abstract strip is proved on paper only.

**Limits.** The theorem excludes one way of building a crossing. It does not exclude spirals: in the actual five-lap example the crossing lanes meet the trails of turned lanes, not complete walls. Residual black cells are allowed.

## 3. Corner sequences and wall growth

Write s = +1 for a left corner and s = −1 for a right corner, seen along the direction of travel of a spiral that grows outward with total turn +4.

**Statement.** In its own frame each corner moves outward by (2,2) per generation. A wall between corners with signs s and s′ changes its length by 2(s+s′) cells per generation: +4 between two left corners, 0 between a left and a right, −4 between two rights. Consequently

- a lap that repeats for ever never has two right corners in a row, cyclically;
- a lap with k right corners has k+4 left corners;
- the total growth of the walls is 16 cells per generation, whatever the sequence.

**Proof.** A left corner is convex and its outward motion lengthens both adjoining walls by 2. A right corner is concave and the same motion shortens both by 2. A wall that loses 4 cells per generation has length zero after finitely many generations. The remaining two claims follow from Σs = 4. ∎

**Consequence for the step count.** A wall takes 32 steps for 4 cells, so r lanes need 16·8·r = 128r more steps in each generation. For r = 5 this is 640, the measured increment of the published spiral.

**The five-lap example.** Its lap is S12, L, S34, L, L, D, L, S23, S45, L: one right corner and five left corners, with wall growths 0, 4, 4, 4, 4, 0. Between the two outermost lanes the gap changes as follows (cells, from `all-parts.json`):

| part | S12 | L | S34 | L | L | D | L | S23 | S45 | L |
|---|---|---|---|---|---|---|---|---|---|---|
| gap 1 in | 11 | 1709 | 1553 | 1551 | 1395 | 1239 | 697 | 541 | 167 | 167 |
| gap 1 out | 1709 | 1553 | 1553 | 1395 | 1239 | 697 | 541 | 167 | 167 | 11 |

Every left corner narrows that gap by 156 and only S12 widens it. This is why S12 had to carry the right turn as well as the outermost exchange. It is a fact about the parts used here, not a theorem about all possible parts. The step from 1553 to 1551 is the slip by one generation after S34.

## 4. Mixed port parity law

**Statement.** Take any finite set of lanes with C = 0 whose entries and exits are W or N walls. Let D be the set of rays read an odd number of times in total, which is also the set of rays whose colour changes when all reads are legal. Put

    a = #{(u,ρ) in D : ρ = 0} mod 2,      b = #{(u,ρ) in D : u even} mod 2,

and let n_N be the number of ends, entries and exits together, that lie on N walls. Then

    Σ y over the W ends ≡ a (mod 2),
    Σ x over the N ends ≡ a + b + n_N (mod 2).

Here every end is the position of the ant where its word starts or stops. The set D is finite because each period of V reads every ray an even number of times.

**Four sides.** Once the corners are joined into a lap, each end is used twice and the values of b add up to 0. For an odd number of lanes this is also sufficient at the level of these sums.

**Relation to the charges.** This is the reduction modulo 2 of the (Z/4) charges of THEORY.md, section 4. It is a cheap first filter and contains nothing beyond them.

**Checked.** The ten five-lap parts satisfy both equations. Their values of b are 1, 0, 0, 0, 0, 1, 0, 0, 0, 0 (S12 and D are the two odd ones), with sum 0. The 300 random pairs of section 1 satisfy them too. Earlier runs covered 11,500 random bundles and the twelve corners of the spirals with two, three and four laps.

## 5. The search that found S12

METHODS.md, section B, describes the method; the program is now in [tools/free-search/](tools/free-search/), with its parameters, the recorded trail sets and the eight word sets it produced.

The state is the ordered list of heights at which one lane crosses a column boundary. A layered automaton holds the whole set of trails left by the earlier lanes, and one pass produces the whole set left after the next lane. No list of words enters. On the 13-ray trail of Gundersen's 104/71-step exchange the recorded numbers of distinct trails are:

| followers, all leaving W | trails |
|---|---|
| 1 | 1,180 |
| 2 | 1,288 |
| 3 | 74 |

The bounds were: at most 23 crossings of a boundary, height spread at most 13, and up-and-down variation at most 17. With variation at most 15 there was no third follower. The three counts are taken from the recorded trail sets, which were read and counted again; the full search that produced them was not repeated. All eight recorded word sets were checked again: 898 rays each, no conflict. With the trails prescribed, the program found the follower words of three of these sets again.

## 6. Smaller observations

**Erasers.** Let w be a word that is legal on white. Reverse its path in time and turn it by 180 degrees. The result is a legal word on the turned trail of w, and it leaves white. Indeed the last read of a cell becomes the first and each read is undone, so the alternation survives, and the half turn restores the common direction of the generations. The reversed complement of V is a cyclic shift of V, so the walls remain walls. Checked for white detours of 98, 120 and 208 steps (8, 8 and 16 black rays before, none after, no conflict).

**Rerunning a white word.** A word legal on white can run again on its own trail M exactly when M lies in the rays that it never reads. A ray of M that is read starts with R, which needs white.

**Suffix exchange.** If two words are cut at reads that agree in k, in u mod 2 and in heading, exchanging the suffixes, with the corresponding diagonal shift, preserves every signed ray sum. It does not preserve the order of the reads. An earlier search over 651,264 single exchanges gave no legal word; that count was not repeated.

**Bounded negative results.** These come from the search log and were not repeated. Each holds only within its bounds. TV is the up-and-down variation.

| question | bound | result |
|---|---|---|
| white left turns other than 303, 481, 511, 657 and 899 steps | TV ≤ 19 | none |
| fourth W follower on the trail of the 303-step turn | TV ≤ 15 | none, after 930, 795 and 716 trails |
| third W follower on the trail of the 481-step turn | TV ≤ 15 | none, after 930 and 1,206 trails |
| two N lanes on white leaving in any new relation | total variation ≤ 16, gap ≤ 12 | none |

## 7. Credits

The wall word, the 104/71-step exchange and the folding are by Benjamin Gundersen ([langton-ant-research](https://github.com/404RubberDuck/langton-ant-research)). The cyclic-run theorem, the mixed port law, the suffix exchange and the translated form of section 1 come from the author of this repository. Claude contributed the basic form of section 1, the free boundary search and the checks reported here.
