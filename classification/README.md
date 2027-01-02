# What remains of the highway conjecture? (revised 27 December 2026)

**Current text: [REVISION.ja.md](REVISION.ja.md).** The original draft, including its conditional results and proofs, is preserved in [CLASSIFICATION.ja.md](CLASSIFICATION.ja.md) and at [commit 672bd0f](https://github.com/blueprint202609/langton-ant-19/tree/672bd0f72cbb617dd7e74e202886397d6bf7c8c0/classification).

The original highway conjecture was refuted by expanding spirals. On 27 December, [404RubberDuck's double spiral](https://github.com/404RubberDuck/langton-ant-research/tree/main/two-lap-spiral) refuted our previous Conjectures A, B and W′: 8,318 black cells give a spiral with recurring crossings between consecutive laps, taking two laps to expand by two cells. Its growth constant is 1/√32, as predicted for a two-band spiral in the previous draft. [Independent confirmation by Naskręcki](https://github.com/nasqret/langton/issues/1#issuecomment-8115835822).

We thank 404RubberDuck for the counterexample and Kenichi Osaki for the reviews in [Issue #1](https://github.com/blueprint202609/langton-ant-19/issues/1) and [Issue #2](https://github.com/blueprint202609/langton-ant-19/issues/2). The latter includes a strengthened Lean statement of Claim 18. None of the new conjectures is claimed as proven.

## Revised classification

> **Conjecture A*.** Every finite start eventually reaches exactly one of:
>
> - **(H)** the standard 104-step highway (the blank-board turn word up to phase, with displacement of absolute value two in each coordinate).
> - **(S*)** a growing spiral admitting the six hypotheses of Theorem 12, with at least one growing wall, all primitive growing wall words being cyclic rotations of the known 32-step V = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR.

Theorem 12's form consists of a fixed number and order of parts in each lap: bounded words u and growing repetitions of fixed heading-preserving words W. It requires bounded corner displacement, bounded recent same-or-adjacent-part visit history, no opposite successive wall directions, and genuine boundaries. Bounded walls are absorbed into parts. We do **not** require outward movement by two cells every lap or eventual noncrossing. The lap-to-lap state may have any finite period p, not necessarily two.

The original double spiral satisfies these form hypotheses: [finite geometry check](programs/revision/double_form.py) and [proof](REVISION.ja.md) given the published infinite turn grammar. The corner displacement bound is 11; the locality bound is q = 894 laps. The upstream [Form.lean](https://github.com/404RubberDuck/langton-ant-research/blob/619c3193a6d0965a8d3f2414e0a1348cce75ced7/two-lap-spiral/lean/Form.lean) proves `Twin.form` for the four-wall, alternating two-lap subclass. On 30 December we independently rebuilt `lake build +Form` at the pinned upstream commit using Lean 4.19.0, Mathlib c44e0c8 and the upstream `--trust=0` settings. All 17 source modules in the dependency closure succeeded without modifications (5m22.8s; [rebuild log](programs/revision/form_rebuild_20261230.log)); `Twin.form` uses only the standard three axioms. This verifies the upstream subclass, not the general revised equivalence. Its finite checker was also replayed for 32 pairs.

| Remaining open claim | Meaning | What follows |
|---|---|---|
| F (form) | every finite start reaches Theorem 12's form, including the wall-free case | periodic travel or a positive square-root growth limit (conditional Lean theorem) |
| W (wall) | every growing wall of an admissible form has primitive word V up to cyclic rotation | conditional band structure, average outward speed 2/r_i (Propositions 9, 19; hand proof, finite parts in Lean) |
| Hw (highway) | every eventually periodic finite start reaches (H) | standard linear growth rate 1/52 |

The revised equivalence A* ⇔ F ∧ W ∧ Hw follows by the hand proof in [the revision](REVISION.ja.md), using Theorem 12 and Fine–Wilf. It retains the precise local-history hypothesis rather than trying to derive it from a weaker geometric description. In the standard highway case, the nonzero period displacement ensures eventual avoidance of both the finite initial black set and all cells visited before the highway, as required by the bounded history condition. W′ is no longer a universal conjecture; Proposition 20 remains a conditional characterization of the single-band class (all r_i=1).

## Revised growth conjecture

> **Conjecture B*.** For every finite start, either R(t)/t → 1/52 or R(t)/√t → c for some 0<c<∞, where R(t) is the maximum coordinate distance so far.

F implies the linear-versus-square-root dichotomy; Hw identifies the linear branch. For four asymptotically rectangular sides with equal band number r, the conditional coefficient is 1/(4√r). If the four sides have possibly unequal positive integers r_i, the corresponding rectangular calculation gives max_i(1/r_i)/(2√(Σ_i 1/r_i)). No unequal-band example is established here. The equal-band values for r=1,2,3,4,5,6 are now realized; r≥7 and the full set of realizable coefficients remain open.

## Existence and decision complexity

- The visit-alternation/first-visit criterion of Theorem 7 gives an exact route to certify infinite candidate paths. For a fixed translating word, visits grouped by translation classes must alternate, and the leading visit on each ray must be right. For equal-band constructions with one traversal per band in an r-lap period, the corner order permutations compose to an r-cycle (at least r−1 adjacent exchanges in total).
- Claim 18 is strengthened by Osaki's [TextHighway.lean](../p-hardness/TextHighway.lean): **any property P with TextHighway ⇒ P ⇒ EventuallyPeriodic is P-hard** under the specified log-space reductions. It does not depend on the classification conjecture. The new [RegisterMachine.lean](../p-hardness/RegisterMachine.lean) verifies sequential register-language semantics and bounds; the connection to standard log-space machines still uses a hand argument.
- New conditional Proposition 21 (hand proof, not Lean): **F implies decidability of standard-highway and eventual-periodicity recognition.** Enumerate eventual periodic/affine growing turn grammars. For each fixed grammar, discard it before the Presburger test unless the linear growth increments and wall displacement vectors satisfy Σᵢ eᵢDᵢ=0. This makes each group displacement constant and the group start affine; the shift conclusion of Theorem 12 ensures that a genuine F trajectory is not discarded. The exact Presburger test then decides whether the visit sequence is realizable on the given finite board after a finite prefix. Theorem 12's finite-state recurrence ensures a candidate exists under F. This is not an unconditional decidability result or an efficient upper bound; P-hardness alone does not imply undecidability.

See the [full revision](REVISION.ja.md) for details and qualifications.

## Earlier results retained

The original Theorems 1–7, 10–12, 16–17 and Propositions 8, 9, 19, 20 keep their original hypotheses. In particular the coefficient 1/4 is a theorem for the restricted old single-band form, not all finite starts. Existing Lean certificates are not changed. The older finite searches that found no crossing reflect their bounded search range, not evidence against the now-certified double spiral. The [historical draft](CLASSIFICATION.ja.md) records the prior statements and computations; the revised claims above supersede them.

## Five-lap form check (2 January 2027)

Conditional on the independently checked [R5 infinite formula](../multi-spirals/r5-five-laps/), [five_form.py](programs/revision/five_form.py) verifies the six hypotheses of Theorem 12 by finite affine geometry; [log](programs/revision/five_form.log). Starting after 273,295 steps, merge bounded walls into corners, leaving four growing V walls per lap and five laps per group. Their affine velocities have coordinates ±2, the same-part start displacement between laps is bounded by 2,635, and opposite parts stay in disjoint fixed half-planes. A radius bound with C=33,682 gives a lookback of at most 168,415 laps; sufficiently late reads avoid the finite initial black set and the cut prefix. Adjacent wall directions are perpendicular, making every corner a genuine boundary. Thus R5 is an actual example of (S*), not a counterexample to A* or B*. This is a hand/finite-geometry check, not a new Lean proof. See [the Japanese derivation](REVISION.ja.md#13-公開五重渦が-s-に属すること) and the [phase-category framework](../multi-spirals/phase-category/).

## Open questions

1. Does F hold? Can a finite start avoid both periodic travel and the form of Theorem 12?
2. Can growing walls other than V occur (W)?
3. Equal-band spirals with r = 3, 4 ([Gundersen](https://github.com/404RubberDuck/langton-ant-research)), [r = 5](../multi-spirals/r5-five-laps/) and [r = 6](../multi-spirals/r6-six-laps/) are now known. Can r≥7 or unequal r_i occur? Can local corner exchange and color supply constraints construct or exclude them?
4. Is there a second highway (Hw)?
5. Can the new equivalence, form check, and conditional decidability argument be independently reviewed and formalized?
6. Please point out errors, further counterexamples, and relevant earlier work.

## Contents and how to check

| Path | Contents |
|---|---|
| [REVISION.ja.md](REVISION.ja.md) | **current revised classification, proofs and open questions (Japanese)** |
| [CLASSIFICATION.ja.md](CLASSIFICATION.ja.md) | historical full draft and unchanged conditional proofs (Japanese) |
| [notes/](notes/) | longer proofs (Japanese): [ASSUMPTIONS](notes/ASSUMPTIONS.ja.md) for the historical four claims and Propositions 9, 19 and 20; [NO_MIDDLE](notes/NO_MIDDLE.ja.md) for Theorems 6, 7, 10, 11, Proposition 13, Lemmas 14 and 15 |
| [lean/](lean/) | all Lean files that are not already in `reverse-orbit/`, `highway-switch/` and `p-hardness/`; [lean/README.md](lean/README.md) maps each theorem to its Lean name |
| [programs/](programs/) | simulations and finite checks; see [programs/README.md](programs/README.md) |
| [results/](results/) | their output |
| [examples/](examples/) | starts for each way a ring can fail, with highway certificates |

```sh
# Lean: about 5 minutes on 4 cores, 8 GB; lean and leanchecker 4.33.0 on the PATH, Python 3.8 or later
cd lean
python3 build.py 12.5 4
```

```sh
# the three conditions on the collected starts: a few seconds; gcc, Python 3 with numpy
cd programs
gcc -O3 -march=native -shared -fPIC -o libsim.so sim.c
python3 t2.py
```

`programs/boards.json` holds 834 of the 842 starts. The other 8 are by Aether-254, whose repository showed no licence when we looked, so they are not copied; `programs/add_aether.py` adds them from a clone. They include the only two of the 842 that end on the highway, so a recount here gives 834 spirals.

## Use of AI

The author posed the questions, chose the approach and directed the work. Most of the proofs, Lean code, computations and text were produced by Claude, an AI assistant, under the author's direction. Kenichi Osaki reviewed the earlier definitions, hand arguments and Lean files with AI assistance in issues #1 and #2. The new hand proofs still need independent review.

## Credits and licences

- `lean/LangtonAnt/Defs.lean`, `lean/NoMiddle.lean` and the four files in `lean/LangtonAnt/Marks/` use definitions and a proof template from [langton-ant-97](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) (MIT, copyright 2026 offroad-ant; see [../LICENSE](../LICENSE)).
- Starts in `programs/boards.json` belong to the people named in `who`. Those marked `nasqret/langton` come from the data files of that repository (0BSD). The 24 marked `SyntaxDavi/langtons-ant-spirals` are by D. A. Muller, from [that repository](https://github.com/SyntaxDavi/langtons-ant-spirals) (boards under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)); only the file format was changed.
- `results/recheck/ten/boards.txt` lists offroad-ant's 10- and 11-cell starts (MIT).
- The 12 cells of Peiyuan Cai are the basis of `examples/far-13.json`, `examples/swap-12.json` and `lean/LangtonAnt/Marks/S12.lean`.
- `fold.py` and `highway.py`, the certificate checkers named in the text, are Naskręcki's and are not copied: see [nasqret/langton](https://github.com/nasqret/langton).
