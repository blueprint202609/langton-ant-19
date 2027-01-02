# A six-lap spiral

2 January 2027 (JST). Standard Langton's ant (right on white, left on black, flip, step) started on **1,514,468 black cells** grows for ever in groups of six laps.

![Initial black cells](initial-board.png)

The ant starts at (0,0) facing **north** (x east, y north). The black cells are in [R6-initial-black-cells.txt.xz](R6-initial-black-cells.txt.xz): the count on the first line, then one "x y" per line. The picture is scaled down.

| | |
|---|---|
| One generation | six laps; the ant ends displaced by (2,2), same heading |
| Steps in generation n (n = 1, 2, …) | 2,045,052 + 768(n−1) |
| Steps in the first n generations | 384n² + 2,044,668n |
| Black cells gained | 2,916 per generation |
| Length of each lap | grows by 128 steps per generation |
| Maximum coordinate distance reached by step t, R(t) / √t | tends to 1/√96 |

Here R(t) = max_{0 ≤ s ≤ t} max(|x(s)|, |y(s)|), as for [the five-lap spiral](../r5-five-laps/). After n generations R(t) = 2n + O(1), while t = 384n² + O(n). Thus the coefficient is 2/√384 = 1/√96, in agreement with the conditional equal-band prediction 1/(4√r) for r = 6.

R(t) is unbounded and does not grow linearly. Hence the turns are never eventually periodic and there is no highway, for the same reason as with five laps.

## Status

- **This is a computer-checked proof, not a Lean proof.** It has not yet been checked by a third party.
- No minimality is claimed.
- The [spiral gallery](https://nasqret.github.io/langton/spirals/), read on 2 January 2027 (repository version acc848d), says that nobody has shown a six-lap spiral yet. Please tell us of any earlier example.

## Checks

```sh
bash multi-spirals/r6-six-laps/run.sh        # step-by-step comparison for 50 generations, then the check for all later ones
bash multi-spirals/r6-six-laps/run.sh 4700   # extend the comparison to 4,700 generations (about 18.1 billion steps)
```

Needs g++, Python 3, NumPy and xz. With 50 generations it took a few seconds on our machine, with 4,700 about one minute. The only input is the list of black cells; nothing relies on the parts or the method used to build the board.

1. **Walk.** [ant.cpp](check/ant.cpp) sees only the board and records the turns. [formula.py](check/formula.py) reads the general formula off the record: a generation alternates 349 words with straight walls V^(a_i + c_i n), 24 of which grow ([formula.txt](check/formula.txt)).
2. **Comparison.** The formula is compared with the walk **at every step**, and the board at the end is saved as it is. The proof needs 50 generations, 103,193,400 steps. The two also agree when this is extended to 4,700 generations, 18,092,499,600 steps ([log](check/formula-run.log)).
3. **All later generations.** [prove.py](check/prove.py) checks every generation from the saved board onwards ([log](check/prove.log)).

Unlike the five-lap board, the zones of the four corners overlap a little at first. After 50 generations they are apart. So generations up to there are covered by the direct comparison in item 2, and later ones by the argument below. The first version of this page said that they separate at about generation 4,604; that estimate took the zones larger than necessary and was wrong.

1. After 50 generations each of the 24 growing walls crosses one of the lines x = −2,413 and y = −3,839 exactly once, between two neighbouring corners. The velocities of the two corners differ by one wall period (4 cells), so the wall has the same phase in both frames in every generation.
2. Everything else lies inside its own zone and moves outwards. So from then on the cells of a zone are visited only by the pieces of its corner and the walls that extend from them.
3. In a corner's frame, the order of the generations visiting a cell is the order of height along its ray (x − y and the parity of y). If the reads along every ray go right, left, right, left, …, no conflict occurs. Rays that meet only walls repeat with period 4, so finitely many suffice. All 116,040 rays of the four corners have 0 conflicts.
4. The colours predicted by this rule were compared with the **actual board** after 50 generations (1,660,268 black cells). There is no difference on any cell that is visited later. Cells that are never visited again do differ in places, which has no effect on the walk.
5. Hence the ant follows the formula in every generation.

[laps.py](check/laps.py) confirms that a generation has six laps and that the list of 349 words has no shorter period ([log](check/laps.log)).

As controls, two boards with one black cell removed left the formula in generations 4 and 84, and a board with one black cell moved left it in generation 60.

## Construction

The corners of one lap of the bundle are A, L, B, L, L, L, L, L. L is a left corner. A is a right corner that performs the exchanges (12)(34)(56), and B is a right corner that performs (23)(45). Lanes are numbered by rank from the outside. Using each of the five adjacent exchanges once joins the six lanes into one cycle, whatever the order.

- **Exchange:** an approach that brings two lanes together (gap 11 to 3), a wall V^k, and an exchange of 104 and 71 steps. This is the same type of exchange as in the five-lap spiral.
- **Turns:** 303 steps for a left turn and 27 steps for a right turn.
- **Followers:** the remaining lanes cross these trails without turning. Their words were found by a computer search over whole sets of trails.

The parts are in [parts/all-parts.json](parts/all-parts.json), the follower words in [parts/follower-words.tar.gz](parts/follower-words.tar.gz), and the order and gaps of the zones in [parts/layout.json](parts/layout.json). They record the construction and are not used by the checks above.

Using the same method for seven laps needs another exchange, one that five followers can cross. Seven or more laps remain open.

AI played a central role in the search, the checking programs and this text.

## Credit

The 32-step wall word, the exchange in the four-lap spiral with the approach before it, and the folding idea are by [Benjamin Gundersen](https://github.com/404RubberDuck/langton-ant-research) (404RubberDuck, MIT, [LICENSE-gundersen.txt](LICENSE-gundersen.txt)).

[日本語版](README.ja.md)
