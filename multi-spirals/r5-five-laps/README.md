# A five-lap spiral

2 January 2027 (JST). Standard Langton's ant (right on white, left on black, flip, step) started on **2,826,281 black cells** grows for ever in groups of five laps.

![Initial black cells](initial-board.png)

The ant starts at (0,0) facing **east** (x east, y north). The black cells are in [R5-initial-black-cells.txt.xz](R5-initial-black-cells.txt.xz): the count on the first line, then one "x y" per line. The picture is scaled down.

| | |
|---|---|
| One generation | five laps; the ant ends displaced by (2,2), same heading |
| Steps in generation n (n = 1, 2, …) | 4,709,060 + 640(n−1) |
| Steps in the first n generations | 320n² + 4,708,740n |
| Black cells gained | 3,532 per generation |
| Laps of generation 1, in steps | 995,252, 954,864, 880,816, 878,816, 999,312 (each 128 longer every generation) |
| Maximum coordinate distance reached by step t, R(t) / √t | tends to 1/√80 |

Here R(t) = max_{0 ≤ s ≤ t} max(|x(s)|, |y(s)|), i.e. the maximum-coordinate (L∞) distance reached so far, as in [the two-, three- and four-lap examples](https://github.com/404RubberDuck/langton-ant-research) and [Conjecture B*](../../classification/README.md). After n generations R(t) = 2n + O(1), while t = 320n² + O(n). Thus the coefficient is 2/√320 = 1/√80, in agreement with the equal-band prediction 1/(4√r) for r = 5. If the maximum **Euclidean** distance reached so far is used instead, its coefficient is 1/√40; this is a different distance convention.

The maximum-coordinate distance is unbounded and grows like √t/√80. An eventually periodic turn sequence, after multiplying its period by at most four to restore the heading, has either zero displacement (bounded distance) or nonzero displacement (linear maximum-coordinate growth). Neither is compatible with this limit. Thus the turns are never eventually periodic, and in particular there is no highway.

## Status

- **This is a computer-checked proof, not a Lean proof.** [CalibratedGhosts independently checked all generations](https://github.com/nasqret/langton/issues/1#issuecomment-8292362329) using a different implementation and quadrant cuts, reconstructing all 37,280,528 uncompressed bytes of the initial board. This is an independent AI-assisted computer check, not human or Lean sign-off.
- [nasqret's independent all-generation checker](https://github.com/nasqret/langton/issues/1#issuecomment-8292889440) confirmed the original board and [Uriel's reduced 2,500,761-cell board](https://github.com/CalibratedGhosts/ant-windows/blob/97d00ac56921879d057c16c54af3e2fad5449de5/five-laps/SHORT.md), obtained by shortening the 20 growing walls while keeping the fixed words. Both are in the [spiral gallery](https://nasqret.github.io/langton/spirals/#five). This saves 325,520 cells; neither size is a minimality claim.
- Spirals with one to four laps were known. The first with two, three and four laps are all by [Benjamin Gundersen](https://github.com/404RubberDuck/langton-ant-research). The gallery now lists the five-lap examples. A [six-lap spiral](../r6-six-laps/) has since been found; seven laps or a construction for every rank is the next problem. No earlier five-lap example was known to us when the original board was announced.

## Checks

```sh
bash multi-spirals/r5-five-laps/run.sh        # step-by-step comparison for 200 generations, then the check for all generations
bash multi-spirals/r5-five-laps/run.sh 5000   # extend the comparison to 5,000 generations (about 31.5 billion steps)
```

Needs g++, Python 3, NumPy and xz. With 200 generations it took about 15 seconds on our machine. The only input is the list of black cells; nothing relies on the parts or the method used to build the board.

1. **Walk.** [ant.cpp](check/ant.cpp) sees only the board and records the turns. [formula.py](check/formula.py) reads the general formula off the record: a generation alternates 390 words with straight walls V^(a_i + c_i n), 20 of which grow ([formula.txt](check/formula.txt)).
2. **Comparison.** The formula agrees with the walk at every step for 5,000 generations, 31,543,700,000 steps ([log](check/formula-run.log)).
3. **All generations.** [prove.py](check/prove.py) checks the argument below ([log](check/prove.log)).

The proof rests on item 3, not on the length of the walk:

1. Each of the 20 growing walls crosses one of the lines x = −14,798 and y = −14,853 exactly once, between two neighbouring corners. The velocities of the two corners differ by one wall period (4 cells), so the wall has the same phase in both frames in every generation.
2. Everything else starts inside its own zone and moves outwards. So the cells of a zone are visited only by the pieces of its corner and the walls that extend from them.
3. In a corner's frame, the order of the generations visiting a cell is the order of height along its ray (x − y and the parity of y). If the reads along every ray, negative generations included, go right, left, right, left, …, no conflict occurs. Rays that meet only walls repeat with period 4, so finitely many suffice. All 258,468 rays of the four corners have 0 conflicts.
4. A cell is initially black when the negative generations would have visited it an odd number of times. Among the cells made black by this rule, those that are actually visited are exactly the 2,826,281 given ones.
5. Hence the ant follows the formula in every generation.

[laps.py](check/laps.py) confirms that a generation has five laps and that the list of 390 words has no shorter period. Two boards with one black cell removed and one with a black cell moved fail the check, as they should.

## Construction

One lap of the five-lane bundle is S12, L, S34, L, L, D, L, S23, S45, L. L is a left corner, Sij exchanges lanes i and j, and D repairs a residue in the lengths; right after S34 the lane of rank 1 slips by one generation. All words are in [parts/all-parts.json](parts/all-parts.json).

The last missing part was S12, an exchange of the two outermost lanes with three more lanes following ([parts/outermost-swap.json](parts/outermost-swap.json)). A computer search found words of 160, 304 and 342 steps that carry the three followers across the trail of the exchange used in Gundersen's four-lap spiral (104 and 71 steps).

The [phase category and free-search tools](../phase-category/) describe the general framework and the decisive search. The [form check](../../classification/programs/revision/five_form.py) establishes the six hypotheses of (S*) conditional on the proved infinite turn formula.

AI played a central role in the search, the checking programs and this text.

## Credit

The 32-step wall word, the exchange in the four-lap spiral with the approach before it, and the folding idea are by [Benjamin Gundersen](https://github.com/404RubberDuck/langton-ant-research) (404RubberDuck, MIT, [LICENSE-gundersen.txt](LICENSE-gundersen.txt)).

[日本語版](README.ja.md)
