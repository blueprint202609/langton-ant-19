# Langton's ant: a 19-cell counterexample to the highway conjecture

A finite initial configuration of **19 black cells** for which Langton's ant never settles into any periodic sequence of turns, not just the usual 104-step highway.

![Initial configuration of 19 black cells](initial.svg)

**19 is not the smallest known number.** [Peiyuan Cai](https://github.com/Peiyuan-Cai/langton-ant-spiral-12) published a counterexample with 12 black cells on 24 December 2026, before this repository appeared. [The page kept by Bartosz Naskręcki](https://nasqret.github.io/langton/) lists all published starts and results.

## Contents

| Path | What it is | Status |
|---|---|---|
| [Langton19.lean](Langton19.lean) | the 19-cell counterexample below | proven in Lean |
| [six-boards/](six-boards/) | six 19-cell counterexamples, in one theorem | proven in Lean |
| [reverse-orbit/](reverse-orbit/) | boards found by running the ant backwards from two of them | proven in Lean |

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

This is a concrete counterexample. 19 is not minimal: 12 cells are enough (see above).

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

All of it was rebuilt from a clean copy with `--trust=0` and replayed with `leanchecker`. The theorems use only the standard axioms (propext, Classical.choice, Quot.sound): no sorryAx, extra axioms or native_decide.

## Attribution

The certificate is adapted from [Langton97.lean](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/tree/f02fb32c62cf7a0e931552ffb3171c3bc4741d56) (MIT License, copyright 2026 offroad-ant). The original copyright notice and MIT license are retained in the source and LICENSE.

The same proof template, with other data, is used in `six-boards/` and in `reverse-orbit/LangtonAnt/Marks/`; each file carries the notice. Other published boards and theorems are only cited, with links.
