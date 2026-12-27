# Deciding whether Langton's ant ends on the highway is P-hard (Lean 4.33.0)

日本語の説明は [README.ja.md](README.ja.md) にあります。

> **Theorem** (`Check18.text_highway_hard`; original `highway_hard` also retained). Given a finite board, deciding whether the ant ends on the highway is **P-hard**: every problem that can be solved in polynomial time reduces to it by a function computed in logarithmic space.

The same holds for "do the turns ever become periodic, with any period?" (`periodic_hard`). The proof draws circuits on the board. For every Boolean circuit C and input x there is a finite board on which

- the ant ends on the highway if C has the value true on x, and
- the ant's turns never become periodic if C has the value false on x.

On the way it is also proven that **the circuit value problem is P-complete** (`cvp_pcomplete`), a well-known theorem ([Ladner 1975](https://doi.org/10.1145/990518.990519)), here from Turing machines up.

This is the standard ant: right on white, left on black. Lean core library only, no Mathlib. No `sorry`, no `native_decide`, no extra axioms: the theorems use only `propext`, `Classical.choice` and `Quot.sound` ([records/Audit.log](records/Audit.log)).

**Independent review (27 December 2026).** Kenichi Osaki checked the definitions and rebuilt 32 files in [Issue #2](https://github.com/blueprint202609/langton-ant-19/issues/2), with Claude Code assistance (not peer review). His two contributed files have also been checked here with Lean 4.33.0 and leanchecker.

**Strengthened Claim 18:** every board property P satisfying TextHighway ⇒ P ⇒ EventuallyPeriodic is P-hard (`Check18.hard_between`). This does not depend on the [revised classification conjecture](../classification/REVISION.ja.md).

## What is not proven

1. **The highway problem is not shown to be in P**, nor to be decidable. So this is P-hardness, not P-completeness. Nothing is claimed about undecidability.
2. **`LogSpace` is defined with a small register language, not with a Turing machine**, and Lean does not prove that the two compute the same functions. For P-hardness in the usual sense only one direction matters: every `LogSpace` function can be computed by an ordinary logarithmic-space machine. That is a routine fact (keep a fixed number of registers in binary, each at most (length+2)^c), but the final translation to standard Turing machines is not in Lean. [RegisterMachine.lean](RegisterMachine.lean) formalizes the small-step semantics, finite control and register bounds.
3. That reductions can be composed (`Reduces` is transitive). It is not needed: the board is built directly from the table of the Turing machine.
4. In Lean, `Highway` means that from some step on the turns repeat every 104 steps. For the south-east exit, the one that leads to the highway, the turns from one step after the exit on are also proven to be those of the ant on the empty board from its step 10,079 on (`se_is_blank_highway`), but the original main theorems do not repeat this. [TextHighway.lean](TextHighway.lean) adds the blank-board word and displacement of absolute value two in both coordinates, and proves the same hardness for this stronger definition.

## The definitions to read

| Definition | Meaning | File |
|---|---|---|
| `State`, `step`, `run` | the board, the ant, and its rule; `true` is black | [base/Langton12.lean](base/Langton12.lean) |
| `Highway`, `EventuallyPeriodic` | from some step on, the turns repeat every 104 steps / with some positive period | [base/Core.lean](base/Core.lean) |
| `TM`, `TM.init` | a deterministic Turing machine with one tape, infinite both ways, finitely many states and letters; the input stands on cells 0, 1, … and the head starts on cell 0 | [Machine.lean](Machine.lean) |
| `PolyTime A` | some machine and some c: on every word w it halts within (length+2)^c steps, and accepts exactly when A w | [Machine.lean](Machine.lean) |
| `Prog`, `Run`, `LogSpace f` | one program with a fixed number of registers computes f, and no register ever exceeds (length+2)^c | [Logspace.lean](Logspace.lean) |
| `Reduces A B` | some f with `LogSpace f` satisfies A w ⇔ B (f w) for every word w | [Words.lean](Words.lean) |
| `PHard B`, `PComplete B` | every A with `PolyTime A` reduces to B / and also `PolyTime B` | [Hard.lean](Hard.lean) |
| `CVP` | does the circuit described by the word have the value true? | [Reduction.lean](Reduction.lean) |
| `HighwayProblem`, `PeriodicProblem` | does the ant on the board described by the word end on the highway / become periodic? | [Reduction.lean](Reduction.lean) |

**The register language.** A program can add 1, subtract 1, test for zero, loop, read the input bit whose number is in a register, ask whether that number lies beyond the end of the input (`ifend`), and append a bit to the output. It cannot change the input or read the output. The instruction `ifend` matters: without it a program cannot tell w from w followed by 0, and then no problem at all would be P-hard (`blind_not_hard`).

**Circuits.** A gate is a list of the wires it reads, and its value is the NAND of their values: `[i,j]` is the usual NAND, `[i]` is NOT, `[]` is the constant false. Gate i writes wire `inputs + i` and may read only earlier wires. The value of the circuit is the value of its last gate. Circuits with AND, OR, NOT and constants (`BoolCircuit`) are translated into this form.

**Words.** A number n is written as n ones and a zero. Missing bits count as 0, so every word describes a circuit and every word describes a board.

| | Parts, in this order | Reading |
|---|---|---|
| circuit | number of inputs m; number of gates g, minus 1; the m input bits; a table of g rows and m+g columns | gate q reads wire i if row q has a 1 in column i; only earlier wires (i < m+q) count |
| board | radius r; two numbers p, q; two bits for the direction (first bit 1 means east/west, 0 north/south; second bit 1 means east/north, 0 west/south); (2r+1)² colours | cell (a, c) is black if colour number (a+r)(2r+1)+(c+r) is 1; outside the square all is white; the ant stands at (p−r, q−r) |

Every circuit with its input has such a word (`cvp_circuitWord`), and so has every board with finitely many black cells, with the ant anywhere, facing any of the four directions (`every_board`).

## Additions from issue #2

- Definitions to inspect: `boardOf` ([Reduction.lean](Reduction.lean)), `readTurn` ([base/Core.lean](base/Core.lean)), `circuitOf`, `inputOf`, `Circuit.value`.
- `Check18.TextHighway`, `Check18.text_highway_hard`, `Check18.hard_between`, `Check18.text_iff_value`: [TextHighway.lean](TextHighway.lean).
- `Check18.run_iff`, `Check18.finite_control`, `Check18.logSpace_iff`: [RegisterMachine.lean](RegisterMachine.lean).
- Both files were contributed by Kenichi Osaki in issue #2; they are included with attribution. [Verification log](records/review-20261227.log).

## Main theorems

| Theorem | Statement | File |
|---|---|---|
| `highway_hard`, `periodic_hard` | **the two problems about the ant are P-hard** | [Hard.lean](Hard.lean) |
| `cvp_pcomplete` | the circuit value problem is P-complete | [Member.lean](Member.lean) |
| `highway_iff_value` | for every valid NAND circuit C and input x: `Highway (compile C x)` ⇔ C has the value true on x; the same for `EventuallyPeriodic` | [Compile.lean](Compile.lean) |
| `highway_iff_bool` | the same for circuits with AND, OR, NOT and constants | [Boolean.lean](Boolean.lean) |
| `cvp_reduces_to_highway` | the circuit value problem reduces to the highway problem | [Reduction.lean](Reduction.lean) |
| `compile_finite`, `compile_small` | the board has finitely many black cells: with j = 5·wires + 9·gates + 3 and T = 256j² + 4696j + 20933, at most T + 12 + (8j+57)², all with coordinates of absolute value at most T + 11 | [Compile.lean](Compile.lean), [Size.lean](Size.lean) |
| `same_finite_board_two_outcomes` | for every radius r = 28 + 4m, m ≥ 0, and every colouring of the square: one finite board on which the ant never becomes periodic from the south-west exit, and is on the highway from one step after the south-east exit | [base/Switch.lean](base/Switch.lean) |
| `every_position` | the wiring from a two-cell register to the two exits, for every size and position satisfying Room, including the odd parity of the entrance coordinates P+Q | [base/Circuit.lean](base/Circuit.lean) |
| `cut_cell` | the colour of each cell outside the square, without counting steps | [Exterior.lean](Exterior.lean) |
| `tableau_value` | the circuit of the table has the value true ⇔ the machine is in an accepting state after T steps | [Tableau.lean](Tableau.lean) |
| `cvp_polytime` | one Turing machine evaluates every circuit within (length+2)^8 steps | [Member.lean](Member.lean) |

## How it works

**1. A switch.** Peiyuan Cai's 12-cell spiral is stopped just after it leaves a square for the last time. The black cells outside the square are kept, and the inside is free. An ant that leaves at the south-west corner continues the spiral. An ant that leaves at the south-east corner finds a clean strip and runs off on the highway. It never comes back to the square in either case.

**2. A circuit inside the square.** Each gate is one row walked east and one row walked west.

```text
inputs      [x0][x1][x2] ...            a register: 2 cells side by side, one per wire
  ┌→ ───── east, reading ──────────→ ┐  copies every value down; ANDs the wires the gate reads
  │                                  │  ("all true so far?" is which of two rails the ant is on)
  └← ───── west, writing ←────────── ┘  copies every value down; writes the NAND in the gate's column
  (the next gate is the same: one gate = two rows)
row 0       [v0][v1][v2] ... [vN-1]     the last column is the value of the circuit; white = true
  → the wiring reads the last register: white to the south-east exit, black to the south-west exit
```

A row consists of boxes, 18 cells wide and 17 high. There are four kinds: copy and AND for the rows walked east, copy and write for the rows walked west. The kernel runs the ant through each box, from both rails and with both register colours (16 cases), and `sweep` puts any number of boxes in a row. N wires and G gates need 18N + 6 columns and 34G + 6 rows.

In the pictures, `#` is black, `.` is white and `?` is never read. On the right, digits mark the parts and letters the paths between them. `rr` is the register. 1, 2 and 6 read a register and branch, 0 joins the two rails, 4, 5 and 8 are crossings, 3 and 7 join at the exits.

<details><summary>Copy, walked east (<code>copyE</code>)</summary>

```text
16 ????????rr.???????   ........111.......
15 ???####?.##.??????   ...aaaa.1111......
14 ?.#.....#.#.?..???   .555aaa11111.mm...
13 ?##.#?.#...#.##.??   .5555.i11111mmmm..
12 ?.###.#?#.?.#??#.#   .5555ii.kk.mm..333
11 .###.#?#.?.#????#.   g555ii.kk.mm....33
10 ##.#.#?#..#?##??..   gbb000.kkmm.88..33
 9 ?#...#?#.....##..#   .bb000.222228888qq
 8 ?#.?.#?#...######?   .bb.00.222228888q.
 7 ??#.?.#?#..##.##??   ..bb.ff.22228888..
 6 ???#.?.####.?.##.?   ...bb.ff2222.ppoo.
 5 ..??#.?...##..#?#.   dd..bb.ffjj6666.oo
 4 ##.??#...#.####?##   ddd..b4444j6666.77
 3 ??#.??###..###.?.#   ..dd..4444e6666.77
 2 ???#.?#.#.##.#?.#.   ...dd.4444e666.777
 1 ????#..###...#.#??   ....dd4444ll66rr..
 0 ?????###..#####???   .....ddccllllrr...
```

</details>

<details><summary>AND, walked east (<code>andE</code>)</summary>

```text
16 ???????.rr.???????   .......1111.......
15 ???????...#???????   .......1111.......
14 ??????#.?.#???????   ......11.11.......
13 ?????#.?.##.??????   .....a1.111j......
12 ???.#.??.#?#.?????   ...555..ii.jj.....
11 ???##.##..#?#.????   ...5555000f.22....
10 ....###.#..##.???.   ggg5555000f222...k
 9 ######.#??.#.....#   ggg555h0..e2222kkk
 8 ??#.?##??.##...##?   ..bb.hh..ee2222kk.
 7 ??#...#?.#?.##.???   ..b4444.ee.2222...
 6 ???###..#????#.???   ...4444ee....ll...
 5 ???#.#.#?????##.??   ...4444e.....33n..
 4 .??.###??????.##..   d..4444......33nnn
 3 #..##.??????.#.?##   ddddcc......333.nn
 2 ?##??#.????.#?????   .dd..cc....mm.....
 1 ??????#.??.#??????   ......cc..mm......
 0 ???????#..#???????   .......ccmm.......
```

</details>

<details><summary>Write, walked west (<code>writeW</code>), shown mirrored and with the colours exchanged; here digits and letters are only names</summary>

```text
16 ??????????????????   ..................
15 ??????????????????   ..................
14 ??????????????????   ..................
13 ??????????????????   ..................
12 ??????????????????   ..................
11 ..????????????????   cc................
10 ##.???????????????   ccc...............
 9 ??#.??????????????   ..cc..............
 8 ???#.?????????????   ...cc.............
 7 ????#.????????????   ....cc............
 6 ?????#.???????????   .....cc...........
 5 ??????#.????????..   ......cc........dd
 4 .??????#.??.....##   a......cc..ddddddd
 3 #.??????#..#####??   aa......000ddddd..
 2 ?#...???###???????   .aaaa...000.......
 1 ??###...#.#???????   ..aaaaaa000.......
 0 ?????###..#???????   .....aaaabb.......
```

</details>

**3. Writing the board in logarithmic space.** The colour of a cell is one expression in the number of inputs and gates, the input bits, and "does gate q read wire p?" (`cond_compile`). No walk of the ant and no recursion over the gates is needed. Words made of such expressions are computed in logarithmic space (`logspace_pieces`).

**4. From a Turing machine to a circuit.** The run of a machine for T steps is a table: row t is the tape after t steps, 4T+5 cells wide. A cell depends only on three cells of the row above (`cellAt_step`), so two layers of NAND gates per step are enough. Which wire a gate reads is again an expression, so step 3 applies to the board of this circuit directly.

**5. Evaluating circuits.** For `CVP` in P, one Turing machine writes the values of the wires on the first cells of the word and uses up the remaining bits one by one ([Eval.lean](Eval.lean)).

## Relation to `highway-switch/`

[highway-switch/PROOF.md](../highway-switch/PROOF.md) gives an earlier hand proof of the same statement. This folder does not finish that proof. It is a second construction: the 12-cell spiral instead of the 19-cell one, a circuit layout of its own instead of the published one, and wiring for every size. No file of `highway-switch/` is needed here.

## Checking it

`lean` and `leanchecker` of Lean 4.33.0 and `make` (Linux):

```sh
LEAN_BIN=/path/to/lean-4.33.0/bin JOBS=4 ./build.sh     # about 2 minutes with 4 jobs, 2 GB each
```

It compiles all 34 modules with `--trust=0`, prints the axioms and the definitions ([Audit.lean](Audit.lean)), and replays everything with `leanchecker`. The original 32-module log and the updated 34-module review check are in [records/](records/) (see [review log](records/review-20261227.log)).

Three Python programs repeat parts of this without Lean. They are computations, not proofs.

```sh
python3 checks/check_words.py                              # circuit word → board word → board → ant
LEAN_PATH=build lean --run checks/DumpBoard.lean > board.txt
python3 checks/check_board.py board.txt                    # runs the ant on boards printed by Lean
python3 checks/check_machine.py records/rules.txt          # runs the Turing machine of Eval.lean
```

- `check_words.py`: NAND, XOR and majority with all 16 inputs, the empty word and 12 random words. The board outside the square is that of the spiral, and the ant takes the exit that the value of the circuit says and then follows the highway or the spiral for 20,000 steps.
- `check_board.py`: the same 16 circuits and inputs, with the inside of the square printed by Lean.
- `check_machine.py`: 3,547 words, among them all words of length at most 10. `records/rules.txt` is printed by `LEAN_PATH=build lean checks/DumpMachine.lean`.

`checks/genblank.py` writes `base/BlankHighway.lean`.

## Files

`base/` (spiral, switch, wiring) → `Walk` → `Box` → `Sweep` → `Gates` → `Compile` → `Boolean` → `Size`. Next to it `Logspace` → `Closure` → `Words`. `Exterior`, `Compile` and `Words` → `Cells` → `Reduction` → `Tableau` → `Hard`. `Machine` holds the Turing machines. `Eval` → `Member` proves that the circuit value problem is in P, and `Blind` shows why `ifend` is needed.

## Use of AI

The author posed the questions, chose the approach and directed the work. Most of the proofs, Lean code, computations and text were produced by Claude, an AI assistant, under the author's direction. The Lean proofs pass the kernel, Osaki reviewed the alignment of Claim 18 with the text in Issue #2.

## Credits and licences

- **The 12-cell spiral:** [base/Langton12.lean](base/Langton12.lean) is `lean/Counterexample.lean` of [Peiyuan Cai](https://github.com/Peiyuan-Cai/langton-ant-spiral-12), unchanged (MIT, [LICENSES/Cai-MIT.txt](LICENSES/Cai-MIT.txt)). It is built on [langton-ant-97](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) by offroad-ant (MIT, [LICENSES/offroad-ant-MIT.txt](LICENSES/offroad-ant-MIT.txt)).
- **Computing with the ant:** registers read by the ant, gates in rows walked back and forth, junctions and crossings are ideas of A. Gajardo, A. Moreira and E. Goles, [Complexity of Langton's ant](https://arxiv.org/abs/nlin/0306022). They proved that it is P-hard to decide whether the ant ever visits a given cell. The boxes here were found by a computer search, without using the figures of the paper.
- **The table of a machine as a circuit, and the P-completeness of the circuit value problem:** R. E. Ladner, [The circuit value problem is log space complete for P](https://doi.org/10.1145/990518.990519), SIGACT News 7(1), 1975.
- **In this repository:** the switch with 12 cells was found by blueprint202609, who also contributed `Words.lean`, `Cells.lean` and `Reduction.lean`. The design of the circuit and of the machine in `Eval.lean`, and the other Lean files, are by Claude under the author's direction.
