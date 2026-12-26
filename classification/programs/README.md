# Programs

Research programs, kept as they were used, apart from file paths. Most comments are in Japanese. They need Python 3 with numpy, and gcc or g++. Build the simulator first, and run the main programs in this folder and the others in their own folders:

```sh
gcc -O3 -march=native -shared -fPIC -o libsim.so sim.c
python3 t2.py                 # read the final regime of every start, test the conditions, write res.pkl
python3 gen.py                # offsets and speeds of 17 parts, write table.pkl
python3 tab.py                # table of rings (section 2.2)
python3 good.py 1000 100000   # 4,000 correct rings
python3 badrun.py 400 1000    # 1,200 rings that break one condition, and 800 with a wrong offset
python3 pert.py 1 60          # flip cells near the ant while a spiral runs
```

`gen.py` needs `res.pkl`, and the programs after it need `table.pkl`.

| Program | Used for | Output |
|---|---|---|
| `ant.py`, `sim.c` | simulator and table-free reading of a spiral | |
| `classify.py`, `rings.py`, `big.py` | recognise and assemble the 9 basic parts | |
| `t2.py`, `gen.py`, `known.py`, `tab.py` | sections 1.2 and 2.2 | `results/rings_table.json`, `results/recheck/t2_842.txt` |
| `build.py`, `good.py`, `bad.py`, `badrun.py`, `offrun.py`, `pert.py` | section 2.3 | `results/good.txt`, `offset.txt`, `pert2.txt`, `recheck/badrun_400_1000.txt`, `recheck/pert_901_70s.txt` |
| `examples.py`, `ex2.py`, `junk*.py`, `hidden*.py`, `far.py` | the starts in `examples/` (sections 2.4, 4.3, 4.4) | `examples/` |
| `grow.c`, `ana.py` | growth of distance (section 4.2) | `results/simple_law/` |
| `fold_all.py` | proves spirals with `fold.py` of [nasqret/langton](https://github.com/nasqret/langton); set `LANGTON_TOOLS` to its `tools` folder | `results/fold_*.jsonl`, `recheck/foldall.txt` |
| `checks/hwproof.py` | finite highway proof for the examples | `recheck/hwproof.txt` |
| `checks/distance.c` | R(t)/√t up to 10⁸ steps for the 10- and 11-cell starts: `./distance < ../../results/recheck/ten/boards.txt` | `recheck/ten/distance.txt` |
| `checks/hyp.cpp`, `checks/det.py` | hypotheses of Theorem 12 on real spirals (appendix D.8) | `recheck/theorem12/` |
| `checks/route.py` | routing step of the hand proof of Claim 18 | `recheck/route.txt` |
| `no_middle/` | section 5 and [NO_MIDDLE](../notes/NO_MIDDLE.ja.md) | `results/no_middle/` |
| `assumptions/ring1/`, `assumptions/vcheck.py` | how copies of V can be stacked (Proposition 9) | `results/assumptions/ring1/` |
| `assumptions/wprime/` | attempts at W′; `corner/` and `real/` look for corners that cross the previous lap (60 corners; `r1.jsonl` has two lines for each, without and with an extra band on the near side) | `results/assumptions/wprime/`, `recheck/assumptions/` |
| `assumptions/second_check/` | stacking and bands, written a second time from scratch | |
| `assumptions/s_condition/scheck.py` | the conditions of (S), tested directly on the known spirals (section 2.2): `python3 scheck.py out.jsonl` reads `boards.json` | `results/assumptions/s_condition/scheck.jsonl` (988 spirals; 148 of them were published after `boards.json` was made and are not copied here) |
| `fig.py` | the figure (needs Pillow) | `rings.png` |
| `add_aether.py` | adds the 8 starts of Aether-254 to `boards.json` | |

The recorded outputs are for all 842 starts. With the 834 starts in `boards.json` the counts that involve L-shaped rings and the two highway starts are smaller. `n` in `boards.json` is the number of the start in the full list; 796 to 803 are the missing ones.

`no_middle/digits.py` needs more than 13 GB at its largest size; `digits.c` does the same with little memory.

A spiral is recognised here by three equal periods of its recipe. That is not a proof that it lasts for ever; for that, use `fold.py`.
