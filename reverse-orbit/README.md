# Running the ant backwards / 蟻を逆向きに動かす

Read [LangtonAnt/Overview.lean](LangtonAnt/Overview.lean) for the three theorems and [LangtonAnt/Defs.lean](LangtonAnt/Defs.lean) for the definitions. How to build is in the [main README](../README.md).

| Path | Contents |
|---|---|
| `LangtonAnt/Thm1/` | theorem 1: critical boards of exactly the sizes 19 to 87 |
| `LangtonAnt/Thm2/` | theorem 2: the common spiral, and critical boards of every size from 19 to 1614 |
| `LangtonAnt/Marks/` | infinite spirals: boards a and e (`S19a`, `S19b`), and two boards on the reverse orbit of a from which one black cell has been erased (`M461`, `M649`) |
| `build.py` | compiles every module and replays it with `leanchecker` |
| `results.csv` | SHA-256, time and peak memory of each module in our run |

The 147 files `Thm2/Walk*.lean` make the kernel run the ant through all the finite checks; they were written by a program. The comments name some of these generating programs (`gen/…`, `src/family`). They are not included, and the proof does not depend on them.

3つの定理は [LangtonAnt/Overview.lean](LangtonAnt/Overview.lean)、定義は [LangtonAnt/Defs.lean](LangtonAnt/Defs.lean) にあります。`Thm2/Walk*.lean` の147ファイルは、有限の確認をすべてカーネルに計算させる部分で、プログラムで書き出しました。コメントに名前が出る生成プログラム（`gen/…`、`src/family`）は含めていませんが、証明の正しさはそれらに依存しません。
