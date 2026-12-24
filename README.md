# Langton's ant: a 19-cell counterexample to the highway conjecture

A finite initial configuration of **19 black cells** for which Langton's ant never settles into any periodic sequence of turns, not just the usual 104-step highway.

![Initial configuration of 19 black cells](initial.svg)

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

This is a concrete counterexample, not a proof that 19 is minimal.

## Attribution

The certificate is adapted from [Langton97.lean](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/tree/f02fb32c62cf7a0e931552ffb3171c3bc4741d56) (MIT License, copyright 2026 offroad-ant). The original copyright notice and MIT license are retained in the source and LICENSE.
