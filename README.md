# Langton's ant: a 19-cell counterexample to the highway conjecture

A finite initial configuration of **19 black cells** for which Langton's ant never settles into any periodic sequence of turns, not just the usual 104-step highway.

![Initial configuration of 19 black cells](initial.svg)

**19 is not the smallest known number.** [Peiyuan Cai](https://github.com/Peiyuan-Cai/langton-ant-spiral-12) published a counterexample with 12 black cells on 24 December 2026, before this repository appeared. [offroad-ant](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) published two with 10 black cells on 25 December 2026. On 26 December 2026, Naskręcki and Henrique Balieiro published nine-cell examples; [Lean proofs](https://github.com/henriquebalieiro/langton-ant-10-squares#nine-black-squares) are available. Nine is the smallest known record, not a proven lower bound. [The page kept by Bartosz Naskręcki](https://nasqret.github.io/langton/) lists all published starts and results.

## Contents

| Path | What it is | Status |
|---|---|---|
| [Langton19.lean](Langton19.lean) | the 19-cell counterexample below | proven in Lean |
| [six-boards/](six-boards/) | six 19-cell counterexamples, in one theorem | proven in Lean |
| [reverse-orbit/](reverse-orbit/) | boards found by running the ant backwards from two of them | proven in Lean |
| [highway-switch/](highway-switch/) | one finite board with two outcomes, highway or never periodic | proven in Lean |
| [p-hardness/](p-hardness/) | **deciding "does it become the highway?" is P-hard** | proven in Lean, with logarithmic space defined there; independently reviewed in [issue #2](https://github.com/blueprint202609/langton-ant-19/issues/2) |
| [highway-switch/PROOF.md](highway-switch/PROOF.md) | an earlier proof of the same by another construction | hand proof, not reviewed; only parts are in Lean |
| [seven-disturbances/](seven-disturbances/) | seven timed flips on a blank board; ordinary 11- and 10-cell starts with the same spiral; restricted-union exclusion | infinite spirals and exact 11-cell connection proved in Lean; deletion and union checks by exact integer certificates |
| [multi-spirals/](multi-spirals/) | **spirals that take several laps to grow**, including a [six-lap spiral](multi-spirals/r6-six-laps/) from 1,514,468 black cells, a [five-lap spiral](multi-spirals/r5-five-laps/) from 2,826,281 and [double spirals from 1,580](multi-spirals/r2-1580-family/) | five-lap and six-lap: computer-checked proofs, not in Lean; the others as stated in each folder |
| [Phase-category framework](multi-spirals/phase-category/) | **general multilayer construction theory**, lane laws, free boundary search and reusable verification | Lean lemmas and exact computational checks; arbitrary-r existence remains open |
| [classification/](classification/) | **what may remain of the highway conjecture:** revised classification A* and B*, following the double-spiral counterexample to old A/B/W′; questions for readers | conjectures not proven; parts proven in Lean, parts by hand |

## Initial configuration

The ant starts at (0,0), facing north. The positive x-axis points east and the positive y-axis points north. At a white cell turn right; at a black cell turn left. Flip the cell and move forward one square.

The following coordinates are initially black; all other cells are white:

```text
0 6; 1 -2; 1 1; 1 2; 1 5; 1 7; 2 -5; 5 6; 5 13; 6 -2; 6 10; 6 13; 7 0; 7 12; 8 0; 8 11; 9 1; 10 2; 10 3
```

The Lean certificate uses the equivalent translated coordinates with initial position (-4,-5), facing north. Adding (4,5) to every position gives the coordinates above.

## Animation

![Evolution of the 19-cell configuration](evolution.gif)

The animation illustrates a finite evolution, not the proof of infinite nonperiodicity.

## Formal proof

[Langton19.lean](Langton19.lean) (1,409 lines) is a standalone Lean 4 certificate using only the core library. It was independently checked without modification on Lean 4.33.0.

```sh
# With Lean 4.33.0 available:
ulimit -s unlimited
lean --trust=0 -j1 -s262144 Langton19.lean
```

The main theorem, `Langton.never_periodic`, rules out an eventually periodic turn sequence for every positive period. `Langton.no_highway` is its period-104 specialization; `Langton.cells_count` proves that the initial list has exactly 19 distinct cells.

The two main theorems depend only on Lean's standard axioms (propext, Classical.choice, Quot.sound); cells_count has no axiom dependencies. No sorryAx, extra axioms, native_decide or Mathlib.

The independent verification completed in 56.22 seconds, peak RSS 1,742.7 MiB. These are measured results from one environment, not performance guarantees.

The original certificate SHA-256 is:
`7dd75e1d8f744b92aeea8d4e9b5bdb20575aa481fbe9872bfa000d6cbe304967`.

A separate exact simulation agreed with the certified turn grammar for 64 double laps (1,335,808 turns after the initial 18,745 steps). Finite simulation alone does not establish the infinite result.

This is a concrete counterexample. 19 is not minimal: nine cells are enough (see above).

## Six 19-cell boards

The board above is one of six that we know with 19 black cells. They share 17 cells:

```text
0 6; 1 -2; 1 1; 1 5; 1 7; 2 -5; 5 6; 5 13; 6 -2; 6 13; 7 0; 7 12; 8 0; 8 11; 9 1; 10 2; 10 3
```

The other two are (1, 2) or (-1, 2), together with (6, 10), (4, 10) or (5, 8). `Langton.all_never_periodic` in [six-boards/Langton19All.lean](six-boards/Langton19All.lean) shows for each of the six, in the coordinates above, that the turns are never eventually periodic. It is not proven that these are all the 19-cell counterexamples.

## Running the ant backwards

The rule can be undone, so one board gives infinitely many earlier boards that enter the same spiral. Call a board *critical* if erasing any single black cell leads to the standard highway. Board a is the one above. Board e has (-1, 2) and (4, 10) in place of (1, 2) and (6, 10). [reverse-orbit/](reverse-orbit/) proves in Lean:

1. The boards before a (a included) include a critical one with exactly k black cells if and only if 19 ≤ k ≤ 87.
2. For every t ≥ 1978, the ant turns the same way at step t from e as at step t + 32 from a. The boards before e (e included) include a critical one with exactly k black cells for every k from 19 to 1614. The computation stops there; larger k are open.

Naskręcki [published this method first](https://nasqret.github.io/langton/#every). He started from Cai's 12 cells and reports a Lean proof that every number from 12 up occurs, and [critical boards for every number from 12 to 741](https://nasqret.github.io/langton/sizes/).

## A switch between the highway and the spiral

Take a square Q with sides from -r to r, where r = 43 + 4n and n ≥ 0. [highway-switch/](highway-switch/) proves in Lean that finitely many black cells can be placed outside Q so that, **however the inside of Q is coloured**:

- an ant starting at (r, r+1) facing north makes turns of period 104 from the first step, moving by (2, 2) every 104 steps;
- on the same board, an ant starting at (r-2, -r-1) facing south never makes eventually periodic turns, and never reads a cell of Q.

The spiral of `Langton19.lean`, stopped at a suitable step, supplies the outside. A second theorem is conditional: if a finite computation leaves the outside as it is and brings the ant to the first entrance when a bit is true and to the second when it is false, then the start leads to the highway exactly when the bit is true. In this folder, "highway" means in Lean that the turns eventually have period 104.

[PROOF.md](highway-switch/PROOF.md) uses this for a hand proof that deciding whether a finite board leads to the highway is P-hard, by placing the circuits of [Gajardo, Moreira and Goles](https://arxiv.org/abs/nlin/0306022) inside Q. That construction is not proven in Lean as a whole, and nobody else has reviewed it; see [FORMALIZATION.md](highway-switch/FORMALIZATION.md). The next section has a Lean proof of the same statement by another construction.

## Whether the ant ends on the highway is P-hard

[p-hardness/](p-hardness/) proves in Lean, from the definition of a Turing machine up:

- for every Boolean circuit C and input x there is a finite board on which the ant ends on the highway if C has the value true on x, and never makes eventually periodic turns if it has the value false;
- a word for this board is computed from a word for C and x in logarithmic space;
- so deciding whether a finite board leads to the highway is **P-hard**, and so is deciding whether the turns ever become periodic. On the way, the circuit value problem is shown to be P-complete, which is a well-known theorem.

It uses Cai's 12-cell spiral and a circuit layout of its own. **What is not proven:** the highway problem is not shown to be in P, so this is not P-completeness, and nothing is claimed about undecidability. Logarithmic space is defined with a small register language; that ordinary logarithmic-space machines can compute the same functions is a routine fact, but it is not in Lean. Osaki reviewed the definitions and contributed a Lean proof for the precise standard-highway predicate in [Issue #2](https://github.com/blueprint202609/langton-ant-19/issues/2). [The README there](p-hardness/README.md) lists them.

## Seven disturbances and the resulting 11- and 10-cell starts

On 26 December 2026, starting from a completely white board, seven external flips just before reads 123, 441, 444, 450, 746, 1576 and 1601 (zero-based) produced a permanent expanding spiral. [seven-disturbances/](seven-disturbances/) proves this directly in Lean, with no dependence on the separate eleven-cell start.

The state at step 1602 agrees exactly with an ordinary 11-cell start; replacing two of its black squares with one yields an ordinary 10-cell start. Both are proved nonperiodic in Lean, and have the same explicit double-lap grammar. The 10-cell start is close to the known second 9-cell example of Balieiro, not a new 9-cell record.

An exact integer checker verifies that all 4,094 other subsets of the 12-cell union of the two new starts reach permanent standard highways. Adding the single square (5,14) extends the union to 13 cells; exactly four of the 8,192 subsets avoid the highway (at 11, 10, 10 and 9 cells), and the remaining 8,188 have permanent-highway certificates. Thus nine is minimal within this 13-cell set, with the ant fixed at the origin facing north. This is a restricted exclusion, not an impossibility proof for all eight-cell starts. See the [detailed proof and results](seven-disturbances/README.md) and [Japanese summary](seven-disturbances/README.ja.md). This folder uses Lean 4.35.0, with standard axioms only and no `native_decide`.

## Checking the new parts

With `lean` and `leanchecker` of Lean 4.33.0 on the PATH (Linux; no Mathlib):

```sh
# six boards: about 10 minutes, 3 GB
cd six-boards
ulimit -s unlimited
lean --trust=0 -j1 -s262144 -o Langton19All.olean Langton19All.lean
LEAN_PATH=. leanchecker Langton19All
```

```sh
# backwards: about 75 minutes, 12.5 GB, 3 processes (Python 3.8 or later)
cd reverse-orbit
python3 build.py 12.5 3
```

```sh
# switch: about 4 minutes, 2 GB
cd highway-switch
./build.sh
```

```sh
# P-hardness: about 2 minutes, 4 jobs of 2 GB each (needs make)
cd p-hardness
JOBS=4 ./build.sh
```

The four earlier additions above were rebuilt from a clean copy with `--trust=0` and replayed with `leanchecker`. The theorems use only the standard axioms (propext, Classical.choice, Quot.sound): no sorryAx, extra axioms or native_decide.

## Attribution

The certificate is adapted from [Langton97.lean](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/tree/f02fb32c62cf7a0e931552ffb3171c3bc4741d56) (MIT License, copyright 2026 offroad-ant). The original copyright notice and MIT license are retained in the source and LICENSE.

The same proof template, with other data, is used in `six-boards/` and in `reverse-orbit/LangtonAnt/Marks/`; each file carries the notice. `classification/` and `p-hardness/` list their own sources and licences in their READMEs ([classification](classification/README.md#credits-and-licences), [p-hardness](p-hardness/README.md#credits-and-licences)); `p-hardness/` contains Peiyuan Cai's 12-cell certificate (MIT) unchanged. Other published boards and theorems are only cited, with links.
