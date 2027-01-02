# Multiple spirals of Langton's ant

## Current examples and framework

| Equal number of bands r | Maximum-coordinate coefficient | Evidence |
|---|---|---|
| 1 | 1/4 | [19-cell example](../README.md), Lean |
| 2 | 1/√32 | [1,580-cell family, 983,040 starts](r2-1580-family/), Lean; [independent check](https://github.com/nasqret/langton/issues/1#issuecomment-8239112071) |
| 3 | 1/√48 | [Gundersen](https://github.com/404RubberDuck/langton-ant-research/tree/main/three-lap-spiral), published Lean and folding |
| 4 | 1/8 | [Gundersen](https://github.com/404RubberDuck/langton-ant-research/tree/main/four-lap-spiral), published construction and all-generation check |
| 5 | 1/√80 | [Original construction](r5-five-laps/), 2,826,281 black cells; [Uriel's reduced board](https://github.com/CalibratedGhosts/ant-windows/blob/97d00ac56921879d057c16c54af3e2fad5449de5/five-laps/SHORT.md), 2,500,761; both [independently checked by nasqret](https://github.com/nasqret/langton/issues/1#issuecomment-8292889440), not Lean |
| 6 | 1/√96 | [Six-lap spiral](r6-six-laps/), 1,514,468 black cells; computer check of all generations, no third-party check yet, not Lean |
| ≥7 | conditional 1/(4√r) for equal-band rectangular growth | open |

The distance is the maximum coordinate distance reached so far. See the [phase category](phase-category/) for the reusable algebraic and exact history framework, and the [lane laws](phase-category/LANE-LAWS.md) for the local constraints and winning boundary search. The finite catalogues do not settle existence for arbitrary r.

## Update, 2 January 2027: a six-lap spiral

- [Six-lap spiral](r6-six-laps/): 1,514,468 initial black cells, growing for ever in groups of six laps. Every step is compared for 4,700 generations, and a ray check proves all later ones. There is no Lean proof yet.

## Update, 2 January 2027: a five-lap spiral

- [Five-lap spiral](r5-five-laps/): 2,826,281 initial black cells, growing for ever in groups of five laps. Permanence is proved by a computer check that uses only the list of black cells; there is no Lean proof yet. The first spirals with three and four laps are by [Benjamin Gundersen](https://github.com/404RubberDuck/langton-ant-research) (31 December 2026).

The notes below are older. Where they call three or more layers open, that has since been settled for three, four, five and six laps.

Research results, 27 December 2026 (JST). The ant uses the standard rule on the infinite square lattice, starting at the origin facing north unless specified otherwise.

## Update: six additional double-spiral grammars, smallest seed 5,929

- [Double-spiral variants](r2-variants/): seven verified affine grammars including the baseline; six alternatives, four reduced configurations, and exact independent Python/C++ folding/connection certificates. The 5,929-cell example uses a nonidentity four-corner interface cycle, not merely a phase shift of the original construction.
- [Joint search towards three layers](r3-joint/): general charge constraint on group shift and layer count, unique straight-strip representative for shift 6 with three layers, joint corner charge and exact time-order screening, and coupled four-corner geometry plus bounded-visit SAT. No global r≥3 orbit has been certified.

The original compact 6,654 construction and multilayer note remain below as historical results.

| Result | Status |
|---|---|
| [6,654-cell double spiral](double-6654/) | Reduced from Gundersen's 8,318-cell construction by 1,664 cells (20%). Infinite trajectory proven by an affine folding certificate, checked independently in exact Python and C++; substantial Lean formalization, with finite replay obligations still explicit. |
| [Necessary conditions for multilayer spirals](multilayer/) | In an isolated affine straight-wall model, every pair of layers is separated transversely by at least two lattice units. A 121-state certificate and 248 transitions exclude dense termination. An integer dual gives r ≤ 9 for a specified canonical corner catalogue only. Five Lean modules verify the indicated structural lemmas and finite graph. |

The double spiral has asymptotic radius coefficient 1/√32. The finite witness is 610,939 moves; the induction proves all future prescribed turns, rather than just that observed prefix. The construction is not claimed to minimize the number of cells.

Spirals with three, four, [five](r5-five-laps/) and [six](r6-six-laps/) laps are now known; seven or more are **open**. The model and catalogue restrictions are essential; bounded solver exclusions do not resolve the global problem. A fully kernel-closed proof of the concrete double spiral also remains work in progress.

Original double spiral and folding principle: [Benjamin Gundersen (404RubberDuck)](https://github.com/404RubberDuck/langton-ant-research/tree/619c3193a6d0965a8d3f2414e0a1348cce75ced7/two-lap-spiral). Generic Lean folding lemmas: Henrique Balieiro. Licenses and detailed provenance are included in the subfolders. See the [ongoing discussion](https://github.com/nasqret/langton/issues/1) and [revised classification](../classification/REVISION.ja.md).

[日本語版](README.ja.md)
