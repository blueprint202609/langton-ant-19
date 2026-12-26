# What remains of the highway conjecture?

For Langton's ant started from finitely many black cells, the highway conjecture said: the ant always ends on the 104-step highway. In December 2026 [Gundersen](https://hexagonmath.org/abs/2612.04270v1) found a start that spirals outward for ever, and many more followed. This folder proposes what may still be true, proves part of it, and asks for comments.

> **Conjecture A.** From every finite start, exactly one of two things happens.
>
> - **(H)** the ant ends on the 104-step highway, or
> - **(S)** from some step on, every lap consists of a fixed number of growing sides joined by parts (corners and joints), and goes round once. The sides repeat the known 32-step wall `V = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR` and move out exactly 2 cells per lap. The parts are taken from finitely many words, each moves a bounded distance per lap, and none of them merely continues the two walls beside it as one run of V. (A wall that stays bounded counts as inside a part.)

In terms of distance alone, with R(t) the largest horizontal or vertical distance from the start up to step t:

> **Conjecture B.** Either R(t)/t → 1/52 or R(t)/√t → 1/4. There is nothing in between.

A implies B (hand proof). **Neither is proven. No counterexample is known to us:** of 842 collected starts, 840 are spirals of type (S) and 2 end on the highway.

![Two spirals and two starts that end on the highway](rings.png)

Blue: the last lap. Red: the highway. Grey: black cells.

**Nothing here has been peer reviewed.** Kenichi Osaki read Propositions 9, 19 and 20 and the sketch of the equivalence with A in an earlier version, with an AI, and [published his remarks](https://github.com/blueprint202609/langton-ant-19/issues/1); this version takes them into account, and nobody else has checked the result. The full text, with definitions and proofs, is in Japanese: [CLASSIFICATION.ja.md](CLASSIFICATION.ja.md). Section numbers below refer to it.

## The four unproven claims

"The form" means: from some step on, the turns of lap k are u₁(k) W₁^a₁(k) u₂(k) W₂^a₂(k) … u_m(k) W_m^a_m(k), with the six hypotheses of Theorem 12 (section 5.2). In short: finitely many corner words u, repeated wall words W that keep the heading, corners that move a bounded distance per lap, and the ant reads only fresh trail nearby.

| Claim | Statement | What follows |
|---|---|---|
| **F** (form) | every finite start ends in the form; having no growing wall at all is allowed | with F alone: the turns become periodic and the ant travels, or R(t)/√t tends to a positive number (**Lean**) |
| **W** (wall) | every growing wall in the form repeats a rotation of V | with F and W: the ring goes round once and does not cross itself; side i moves out 2/rᵢ cells per lap for a whole number rᵢ ≥ 1 (hand proof, finite parts in Lean) |
| **W′** (no crossing) | if walls keep growing, consecutive laps eventually stop crossing: far out, no corner crosses the path of the previous lap | with F, W and W′: every part moves out 2 cells per lap, and R(t)/√t → 1/4 (hand proof) |
| **Hw** (highway) | a finite start whose turns become periodic ends on the 104-step highway | with F and Hw, if no wall grows: R(t)/t → 1/52 |

All four together give Conjecture B (hand proof) and are equivalent to Conjecture A (hand proof, using Propositions 9 and 20; section 4.3 of [ASSUMPTIONS](notes/ASSUMPTIONS.ja.md)). So splitting A does not make it weaker; it shows which part is used where. W and Hw are questions that [Naskręcki's page](https://nasqret.github.io/langton/) already lists as open, and whether there is a third kind of ending was asked by Aether-254. F answers that question with a definite "no".

"Crossing" has a precise meaning. From one lap to the next, each wall moves outwards or inwards. A corner *crosses* the previous lap if one of its two walls moves outwards and the other inwards. (Consecutive laps always share cells; that alone is not a crossing.) Given F and W, W′ is equivalent to each of these (Proposition 20, hand proof):

- far out, a wall never lies further in than an earlier wall of the same side;
- rᵢ = 1 on every side: only one band of black cells keeps moving there (Proposition 19).

**If exactly one claim fails and the other three hold**, this is what survives:

| Fails | What would break it | What is left |
|---|---|---|
| F | a motion that is neither periodic nor a regular spiral, or a spiral with ever more parts per lap | Conjecture A for those starts that do reach the form |
| W | a growing spiral with a wall other than V | nothing in between; the constant 1/4 and going round once may fail |
| W′ | a corner that crosses the previous lap again and again | nothing in between, going round once; the limit of R(t)/√t may differ from 1/4 |
| Hw | a second highway | highway-type or R(t)/√t → 1/4; the speed 1/52 may fail |

## What is proven, and how

| Result | Status |
|---|---|
| Theorems 1, 2: critical boards on the backward orbits of two 19-cell starts | Lean, in [../reverse-orbit](../reverse-orbit/) |
| Theorem 3: for spirals built from 9 known parts, the number of black cells divided by √t tends to g/16, where g adds up over the parts | Lean |
| Theorem 4: a ring of these parts with 4 left corners occurs as an eternal spiral from a finite start if and only if it satisfies two finite conditions (offset and order) | Lean |
| Theorem 5: if such a ring runs for 27 laps, with all earlier black cells inside lap 17, it runs for ever | Lean |
| Theorem 6: bounded average visits per cell, and a cost proportional to r for each step outwards, give R(t) of order √t | Lean (conditional) |
| Theorem 7: a walk is an ant orbit from a finite start if and only if it turns at every step, turns alternate at each cell, and only finitely many first visits turn left | Lean |
| Proposition 8: a spiral of type (S) is never periodic and has R(t)/√t → 1/4 | hand proof |
| Proposition 9: F and W give a ring that goes round once; W′ gives the offset and order conditions | hand proof; the finite facts about V are in Lean |
| Proposition 19: walking one wall V moves one band of black cells 2 cells outwards; a side on which rᵢ bands keep moving advances 2/rᵢ cells per lap | hand proof; the finite facts are in Lean |
| Proposition 20: given F and W, the three forms of W′ above are equivalent | hand proof |
| Conjecture A is equivalent to F, W, W′ and Hw together | hand proof, using Propositions 9 and 20 and Theorem 12 |
| Theorem 10: with infinitely many black cells, R(t) of order t^θ occurs for every 1/3 ≤ θ < 1. So a proof of B must use that the start is finite | hand proof |
| Theorem 11: arithmetic growth of the laps gives travel or a positive limit of R(t)/√t | hand proof (conditional) |
| Theorem 12: the same from the six hypotheses of the form; one of them ("cells read are initially white") is automatic for finite starts | Lean (conditional); hand proof in appendix D |
| Proposition 13: the published counting method cannot give more than r·log log r steps to reach distance r | hand proof; the arithmetic core is in Lean |
| Lemmas 14, 15: what shallow excursions behind the front would give | hand proof; the counting parts are in Lean |
| Theorems 16, 17: one finite board with two outcomes, highway or never periodic | Lean (17 is conditional), in [../highway-switch](../highway-switch/) |
| Claim 18: deciding whether a finite start ends on the highway is P-hard | Lean, in [../p-hardness](../p-hardness/), with logarithmic space as defined there; an earlier hand proof by another construction is in [../highway-switch](../highway-switch/PROOF.md) |
| Conjectures A, B, F, W, W′, Hw | **not proven** |

"Lean" means that the whole statement is checked by the kernel of Lean 4.33.0 with `--trust=0` and replayed with `leanchecker`: no `sorry`, no extra axioms, no `native_decide`, no Mathlib.

Computations, which prove nothing beyond their range: 75,143 perturbed runs and thousands of rings built from parts agree with Conjecture A (section 2.3). The conditions of (S), tested directly on 988 known spirals over 3 million steps, hold in every one (section 2.2). About 170,000 changes near 60 corners of real spirals gave no corner that keeps crossing the previous lap (section 3.6).

## Comments we would like

1. **F:** Is there a finite start that neither travels nor settles into laps of this form? For example, a corner that sheds joints for ever would break F.
2. **W:** Is there a left corner for any wall other than V?
3. **W′:** Can a corner cross the path of the previous lap again and again? Walls alone allow it: two bands per side, so 1 cell per lap on average, are consistent as long as no corner is involved. A spiral with r bands on every side would have R(t)/√t → 1/(4√r).
4. **Hw:** Can a second highway be excluded?
5. **Is F the right statement?** Can a hypothesis of Theorem 12 be dropped or replaced by a weaker one?
6. **Errors and earlier work.** Please tell us about gaps in the hand proofs, above all Propositions 9, 19 and 20, about definitions in the Lean proof of Claim 18 that do not say what the text says, and about results we have missed.

An issue in this repository is welcome, in English or Japanese.

## Earlier work and overlaps

We compared with [Naskręcki's page](https://nasqret.github.io/langton/) and [its discussion thread](https://github.com/nasqret/langton/issues/1) up to 26 December 2026, 02:47 (UTC+9). We did not find Conjectures A and B, the constant 1/4 for all V spirals, the results of Propositions 9, 19 and 20, Conjecture W′, or Claim 18 there. **This judgement covers only what we could read.** Section 8 compares item by item. In particular:

- **Spirals and their proof by folding:** Gundersen. **Corners Cⱼ, L shapes, a sufficient closing condition, growth formula for his family:** [Muller](https://hexagonmath.org/abs/2612.05796v1).
- **Limit of black cells over √t to tell spirals apart, the checking programs, every size from 12 up:** [Naskręcki](https://hexagonmath.org/abs/2612.06705v1).
- **Splitting spirals into parts, the smallest known starts (10 and 11 cells):** [offroad-ant](https://github.com/gtjmpaamgdgtpdj/langton-ant-97). **First 12-cell start:** [Peiyuan Cai](https://github.com/Peiyuan-Cai/langton-ant-spiral-12).
- **Conservation law mod 4, moving joints, inward corners, many more walls, no other highway of period below 140 (Lean) or 162 (computation):** [Aether-254](https://github.com/Aether-254/langtonsant), partly overlapping with ours and independent of it.
- **Bounds on R(t), velocity theorem, two black cells:** [imfinn](https://github.com/imfinn/langton-two-black). We cite these theorems and did not rerun their Lean files.
- **Circuits inside the ant's board, and P-hardness of whether a given cell is visited:** [Gajardo, Moreira and Goles](https://arxiv.org/abs/nlin/0306022).

## Contents and how to check

| Path | Contents |
|---|---|
| [CLASSIFICATION.ja.md](CLASSIFICATION.ja.md) | full text (Japanese) |
| [notes/](notes/) | longer proofs (Japanese): [ASSUMPTIONS](notes/ASSUMPTIONS.ja.md) for F, W, W′, Hw and Propositions 9, 19 and 20; [NO_MIDDLE](notes/NO_MIDDLE.ja.md) for Theorems 6, 7, 10, 11, Proposition 13, Lemmas 14 and 15 |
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

The author posed the questions, chose the approach and directed the work. Most of the proofs, Lean code, computations and text were produced by Claude, an AI assistant, under the author's direction. The Lean proofs pass the kernel, but no third party has yet checked that the Lean statements say the same as the text. The hand proofs need human readers.

## Credits and licences

- `lean/LangtonAnt/Defs.lean`, `lean/NoMiddle.lean` and the four files in `lean/LangtonAnt/Marks/` use definitions and a proof template from [langton-ant-97](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) (MIT, copyright 2026 offroad-ant; see [../LICENSE](../LICENSE)).
- Starts in `programs/boards.json` belong to the people named in `who`. Those marked `nasqret/langton` come from the data files of that repository (0BSD). The 24 marked `SyntaxDavi/langtons-ant-spirals` are by D. A. Muller, from [that repository](https://github.com/SyntaxDavi/langtons-ant-spirals) (boards under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)); only the file format was changed.
- `results/recheck/ten/boards.txt` lists offroad-ant's 10- and 11-cell starts (MIT).
- The 12 cells of Peiyuan Cai are the basis of `examples/far-13.json`, `examples/swap-12.json` and `lean/LangtonAnt/Marks/S12.lean`.
- `fold.py` and `highway.py`, the certificate checkers named in the text, are Naskręcki's and are not copied: see [nasqret/langton](https://github.com/nasqret/langton).
