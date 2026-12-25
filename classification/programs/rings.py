#!/usr/bin/env python3
"""rings.py - 部品から環を組み立て、分類予想の規則が言う結末を付けて書き出す（標準ライブラリのみ）

  python3 rings.py pieces                      # 部品の表と、部品ごとの有限検査
  python3 rings.py all 2 all2.txt              # 角 α と継ぎ目 J, N だけの環: 各辺の J, N を2つまでとした 6,561 型すべて
  python3 rings.py good 300 1 good.txt         # 9種類の部品から、正しい環を乱数で
  python3 rings.py offset 7000 2 offset.txt    # 9種類の部品の環を、わざとずらして閉じる
  python3 rings.py order 650 3 order.txt       # 閉じてはいるが、速い継ぎ目の先に遅い継ぎ目がある環
  python3 rings.py long 200 60 4               # 正しい環 200 個を素の実行で 60 周歩かせ、表から予言した語の列と1歩ずつ比べる
  python3 rings.py words words.txt             # nature.cpp が環を見分けるための語の表

書き出す形式は1行1環:  名前  予想(S=渦, H=ハイウェイ)  アリの x y 向き(0北 1東 2南 3西)  黒マス x,y ...
予想は規則だけから付け、結末は見ない。settle（C++）が素の実行で結末を求めて照合する。
ファイル名を - にすると標準出力へ書く:  python3 rings.py offset 7000 2 - | ./settle -
"""
import itertools, random, sys
from classify import CLEAR, CORNER, DISP, GAIN, LAPS, PIECES, STEP, V, along, disp, ordered, rot, speed

JOINT = [n for n in PIECES if n not in CORNER]


def walk(w, x, y, h):
    """語 w のとおりに歩く。踏んだ順の (x, y, 曲がり) と、着いた場所・向き"""
    out = []
    for c in w: out.append((x, y, c)); h = (h + (3 if c == "L" else 1)) % 4; x += STEP[h][0]; y += STEP[h][1]
    return out, (x, y, h)


# ---------------------------------------------------------------- 部品ごとの有限検査
def shifts(w0, w1):
    """語が w0 の周から w1 の周へ移るときに許される（始点の移動, 終点の移動）。どちらの壁も外へ2、壁に沿って 2 (mod 4)"""
    (x0, y0, t), (x1, y1, t1) = disp(w0), disp(w1); r = []
    for k in range(-2, 3) if t == t1 else ():
        s = (2, 2 + 4 * k); e = rot(s[0] + x1 - x0, s[1] + y1 - y0, -t)
        if e[0] == 2 and e[1] % 4 == 2: r.append((s, e))
    return r


def stack(w, s, laps=12, wall=26, first=3):
    """両側が長い壁の部品を laps 周重ねる。first 周目からあとで色が1回でも合わなければ偽（新しいマスは白でなければならない）"""
    seen = {}; p = (0, 0)
    for j in range(laps):
        ev, _ = walk(V * wall + w[j % 2] + V * wall, p[0], p[1] - 4 * wall, 1); lo = 32 * (3 + j); hi = len(ev) - lo      # 壁の切り口の近くは調べない
        for i, (x, y, c) in enumerate(ev):
            if j >= first and lo <= i < hi and (c == seen[x, y] if (x, y) in seen else c == "L"): return False
            seen[x, y] = c
        p = (p[0] + s[j % 2][0], p[1] + s[j % 2][1])
    return True


def repeats(w0, w1):
    """語 w0, w1 を1周ごとに交互に使って永久に繰り返せる移動のしかた。部品ならちょうど1通り、部品でなければ空"""
    return [(a, b) for a in shifts(w0, w1) for b in shifts(w1, w0) if stack((w0, w1), (a[0], b[0]), 5, 9) and stack((w0, w1), (a[0], b[0]))]


SHIFT = {}
for _n in PIECES:
    _r = repeats(*PIECES[_n]); assert len(_r) == 1, (_n, _r); SHIFT[_n] = _r[0]           # SHIFT[部品][形] = (始点の移動, 終点の移動)
    assert (SHIFT[_n][0][0][1], SHIFT[_n][1][0][1]) == along(_n) and (_n not in CORNER or SHIFT[_n][0][1] == SHIFT[_n][1][1] == (2, -2))      # classify.py の表と同じ


def reach():
    """命題A に使う数を部品の表から求める: (内への張り出し, 外への張り出し, 何周前の跡まで触れうるか, 入口側の幅, 出口側の幅, 壁の長さ, 周の数)"""
    back = out = 0
    for n, ws in PIECES.items():
        (dx, _, t), e = DISP[ws[0]], DISP[ws[1]]
        assert dx == e[0] and (t or dx == 0 or (dx < 0 and speed(n) == 1))         # 継ぎ目のうち壁の線を動かすのは N, P, Q だけで、線は内へ下がり、速さは +1
        for w in ws:                                                              # 前後の壁ごと見る。入る壁は x=0、出る壁は（角なら）y=qy の線
            ev, _ = walk(V * 3 + w + V * 3, 0, -12, 1); qy = disp(w)[1]
            back = max(back, max(min(-x, qy - y) if t else -x for x, y, _ in ev)); out = max(out, max(max(x, y - qy) if t else x for x, y, _ in ev))
    K = (back + out) // 2; wide = [0, 0]                                          # 1周ごとに2マス外へ出るので、2k > back + out なら k 周前には触れない
    for n, ws in PIECES.items():
        ev = [(p, disp(w)) for w in ws for p in walk(w, 0, 0, 1)[0]]
        for i, sgn, own in ((0, -1, max(-y for (x, y, _), _ in ev)), (1, 1, max(qx - x if t else y - qy for (x, y, _), (qx, qy, t) in ev))):
            m = 0                                                                 # 部品の端が K 周前までに、今より壁の側へどれだけ張り出していたか
            for f in (0, 1):
                c = 0
                for k in range(K): c -= SHIFT[n][(f + k) % 2][i][1]; m = max(m, sgn * c)
            wide[i] = max(wide[i], m + max(own, 1))                               # 1 は壁 V 自身の張り出し
    L = -(-(sum(wide) + 5) // 4)                                                  # どちらの部品の跡も届かない所が4マス以上残る長さ
    return back, out, K, *wide, L, 2 * (L + 1) + 2                                # 伸びる壁は -1 ブロックから2周で1ブロック以上伸びる


# ---------------------------------------------------------------- 環: sides=各辺の部品名, runs=各部品の前の壁 V の個数, forms=今の周で使う語
def lap(sides, runs, forms): return "".join(V * a + PIECES[p][f] for s, r, q in zip(sides, runs, forms) for p, a, f in zip(s, r, q))


def other_lap(sides, runs, forms, sign):
    """次の周 (sign=1) または前の周 (sign=-1) の壁の長さと語"""
    idx = [(i, j) for i, s in enumerate(sides) for j in range(len(s))]; R = [list(r) for r in runs]; F = [[1 - f for f in q] for q in forms]
    old = forms if sign > 0 else F                                              # 移動は「早いほうの周の語」で決まる
    for n, (i, j) in enumerate(idx):
        a, b = idx[n - 1]; g = old[a][b] if n else 1 - old[a][b]                # 最初の壁は、1つ前の周の最後の角から始まる
        d = SHIFT[sides[i][j]][old[i][j]][0][1] - SHIFT[sides[a][b]][g][1][1]; assert d % 4 == 0
        R[i][j] += sign * d // 4
    return R, F


def charge(sides):
    """部品の変位を、角を曲がるたびに 90 度回しながら足した和 (mod 4)。環が閉じるには (2,2) が要る"""
    x = y = 0
    for i, s in enumerate(sides):
        for p in s: dx, dy = rot(*DISP[PIECES[p][0]][:2], i); x += dx; y += dy
    return x % 4, y % 4


def lengths(sides, forms, rnd, eps, lo, hi):
    """1周の終わりが、始めから (2,-2)+eps の位置に来るように壁の長さを決める"""
    runs = [[rnd.randint(lo, hi) for _ in s] for s in sides]; x, y, h = walk(lap(sides, runs, forms), 0, 0, 1)[1]; assert h == 1
    a, b = eps[1] - 2 - y, eps[0] + 2 - x; assert a % 4 == b % 4 == 0; a //= 4; b //= 4
    i = 0 if a >= 0 else 2; runs[i][rnd.randrange(len(runs[i]))] += abs(a); i = 3 if b >= 0 else 1; runs[i][rnd.randrange(len(runs[i]))] += abs(b)
    return runs


def replay(sides, runs, forms, laps, settle):
    """予言した語のとおりに laps 周歩いて、最初に黒でなければならないマスを集める。同じマスの色が食い違えば None"""
    last = {}; black = set(); x = y = 0; h = 1
    for j in range(laps):
        ev, (x, y, h) = walk(lap(sides, runs, forms), x, y, h)
        for a, b, c in ev:
            if (a, b) in last:
                if last[a, b] == c: return None
            elif c == "L":
                if j >= settle: return None
                black.add((a, b))
            last[a, b] = c
        runs, forms = other_lap(sides, runs, forms, 1)
        if min(map(min, runs)) < 0: return None
    return black


def forced(sides, runs, forms, q=4, depth=5):
    """それまでの depth 周ぶんの跡を敷き、今の周を最後まで予定どおり歩かせる盤面。アリは最初の壁の q ブロック先から始める"""
    past = []; R, F = runs, forms; x = y = 0
    for _ in range(depth):
        R, F = other_lap(sides, R, F, -1); x -= 2; y += 2
        if min(map(min, R)) < 1: return None
        past.append((R, F, x, y))
    b = set()
    for R, F, x, y in reversed(past):
        for a, c, _ in walk(lap(sides, R, F), x, y, 1)[0]: b ^= {(a, c)}
    w = lap(sides, runs, forms); col = {(a, c): t == "R" for a, c, t in walk(w[:32 * q], 0, 0, 1)[0]}
    b = {p for p in b if p not in col} | {p for p, v in col.items() if v}; seen = set()
    for a, c, t in walk(w[32 * q:], 0, 4 * q, 1)[0]:
        if (a, c) not in seen and ((a, c) in b) != (t == "L"): b ^= {(a, c)}
        seen.add((a, c))
    return b


def side(rnd, m, sort):
    js = [rnd.choice(JOINT) for _ in range(rnd.randint(0, m))]
    if sort: js.sort(key=speed)
    return "".join(js) + rnd.choice(CORNER)


def long_run(N, laps, seed):
    """最初の配置だけを与えて素の規則で歩かせ、曲がり方が other_lap の予言と違う歩を数える。黒マスの増え方も部品の表と比べる。壁は0ブロックから"""
    rnd = random.Random(seed); n = none = steps = wrong = gain = 0; used = set()
    while n < N:
        sides = [side(rnd, 3, True) for _ in range(4)]
        if charge(sides) != (2, 2): continue
        forms = [[rnd.randint(0, 1) for _ in s] for s in sides]; runs = lengths(sides, forms, rnd, (0, 0), 0, 5)
        if min(map(min, runs + other_lap(sides, runs, forms, 1)[0])) < 0: continue
        black = replay(sides, runs, forms, 14, 8); n += 1
        if black is None: none += 1; continue                                      # 部品どうしが近すぎて、この組み合わせでは敷けない
        x = y = 0; h = 1; used |= set("".join(sides)); num = []
        for _ in range(laps):
            for c in lap(sides, runs, forms):
                b = (x, y) in black; wrong += b != (c == "L"); steps += 1
                if b: black.discard((x, y)); h = (h + 3) % 4
                else: black.add((x, y)); h = (h + 1) % 4
                x += STEP[h][0]; y += STEP[h][1]
            runs, forms = other_lap(sides, runs, forms, 1); num.append(len(black))
        gain += any(b - a != sum(GAIN[p] for s in sides for p in s) for a, b in zip(num[LAPS:], num[LAPS + 2:]))
    print(f"環 {n} 個のうち、部品どうしが近すぎて敷けないもの {none} 個。残りを {laps} 周ずつ、のべ {steps} 歩（使われた部品 {' '.join(sorted(used))}）")
    print(f"予言と違った歩 {wrong}、黒マスの増え方が表の和と違った環 {gain}")


def main():
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    line = lambda f, name, exp, x, y, h, b: f.write(f"{name} {exp} {x} {y} {h} " + " ".join(f"{p},{q}" for p, q in sorted(b)) + "\n")
    if a[0] == "pieces":
        print("部品  語の長さ    変位(北へ伸びる壁から)   ずれ(mod 4)  左折  速さ(2周あたりのブロック数)  黒の増加(2周あたり)  周ごとの始点の移動   部品ごとの有限検査")
        for n, (p, q) in PIECES.items():
            (x, y, t), (x1, y1, _) = DISP[p], DISP[q]
            print(f"{n}    {len(p):3d}/{len(q):3d}    ({x},{y}) / ({x1},{y1})    ({x % 4},{y % 4})    {t}    {speed(n):+d}    {GAIN[n]}    {SHIFT[n][0][0]}, {SHIFT[n][1][0]}    合格")
        back, out, K, w0, w1, L, laps = reach(); assert K + 2 <= 12 and (laps, K + 1) == (LAPS, CLEAR)      # 検査した12周には、K 周前までそろった周が偶奇とも入っている
        print(f"壁の線からの張り出しは内へ {back}、外へ {out} マスまで。1周ごとに2マス外へ出るので、今の周が触れうるのは {K} 周前までの跡だけ")
        print("検査は12周ぶんなので、どの部品も、無限に長い壁のあいだなら永久に繰り返せる")
        print(f"{K} 周のあいだに部品の端が動く幅（張り出しを含む）は、入口側 {w0}、出口側 {w1} マスまで。壁が {L} ブロック以上あれば、どちらの跡も届かない所が4マス以上残る")
        print(f"伸びる壁は2周で1ブロック以上伸びるので、{laps} 周続けば命題A の条件がそろう")
        return
    if a[0] == "words": return words(a[1])
    if a[0] == "long": return long_run(*map(int, a[1:4]))
    out = sys.stdout if a[-1] == "-" else open(a[-1], "w", encoding="utf-8")
    if a[0] == "all":
        M = int(a[1]); rnd = random.Random(100); n = c = bad = 0
        for v in itertools.product(range(M + 1), repeat=8):
            j, k = v[:4], v[4:]; sides = ["J" * j[i] + "N" * k[i] + "α" for i in range(4)]; J = sum(j); ok = charge(sides) == (2, 2); n += 1
            assert ok == ((k[0] + k[2] - J) % 2 == 0 and (k[1] + k[3] - J) % 2 == 0 and (k[2] + k[3] - k[0] - k[1] + 2 * (j[3] - j[1])) % 4 == 2)      # 個数で書いた同じ条件
            if not ok: continue
            c += 1; forms = [[rnd.randint(0, 1) for _ in s] for s in sides]; b = replay(sides, lengths(sides, forms, rnd, (0, 0), 4, 8), forms, 12, 6)
            if b is None: bad += 1; continue
            line(out, "/".join(sides), "S", 0, 0, 1, b)
        print(f"環の型 {n}、ずれの和が (2,2) になる型 {c}、組み立てで色が食い違った型 {bad}", file=sys.stderr); return
    N, rnd = int(a[1]), random.Random(int(a[2])); n = bad = 0
    while n < N:
        if a[0] == "good":
            sides = [side(rnd, 2, True) for _ in range(4)]
            if charge(sides) != (2, 2): continue
            forms = [[rnd.randint(0, 1) for _ in s] for s in sides]; b = replay(sides, lengths(sides, forms, rnd, (0, 0), 5, 9), forms, 12, 6); n += 1
            if b is None: bad += 1
            else: line(out, "/".join(sides), "S", 0, 0, 1, b)
        elif a[0] == "order":
            sides = [side(rnd, 3, False) for _ in range(4)]
            if charge(sides) != (2, 2) or all(map(ordered, sides)): continue
            forms = [[rnd.randint(0, 1) for _ in s] for s in sides]; runs = lengths(sides, forms, rnd, (0, 0), 5, 9); R, F, k = runs, forms, 0
            while min(map(min, R)) >= 0: R, F = other_lap(sides, R, F, 1); k += 1              # k 周は予定どおり歩ける
            b = replay(sides, runs, forms, max(1, min(k - 1, 12)), 99); n += 1
            if b is None: bad += 1
            else: line(out, "/".join(sides) + f"|{k}周", "H", 0, 0, 1, b)
        elif a[0] == "offset":
            sides = [side(rnd, 2, True) for _ in range(4)]; c = charge(sides); forms = [[rnd.randint(0, 1) for _ in s] for s in sides]
            ex, ey = (c[0] - 2) % 4 + 4 * rnd.randint(-2, 1), (c[1] - 2) % 4; ey -= 4 * (ey == 3); b = forced(sides, lengths(sides, forms, rnd, (ex, ey), 8, 12), forms)
            if b is None: continue
            n += 1; slow = any(speed(p) < 1 for p in sides[0]); exp = "S" if (ex, ey) == (0, 0) or ((ex, ey) == (1, -1) and not slow) else "H"
            line(out, "/".join(sides) + f"|{ex},{ey}" + ("" if (ex, ey) != (1, -1) else "遅い継ぎ目あり" if slow else "遅い継ぎ目なし"), exp, 0, 16, 1, b)
        else: sys.exit(__doc__)
    print(f"環 {n} 個、組み立てで色が食い違った環 {bad} 個", file=sys.stderr)


def words(fn):
    """部品3つまでを短い壁 V^m (m=-1,0,1) でつないだ語をすべて並べる"""
    forms = [(n, w) for n in PIECES for w in dict.fromkeys(PIECES[n])]; D = {}; two = []; turn = lambda el: sum(e[0] in CORNER for e in el)
    def join(a, b, m):
        if m >= 0: return a + V * m + b
        return next((a[:len(a) - 32 + t] + b[t:] for t in range(33) if b.startswith(V[:t]) and a.endswith(V[t:])), None)
    for n, w in forms: D.setdefault(w, [(n, w)])
    for (n, w), (n2, w2), m in itertools.product(forms, forms, (-1, 0, 1)):
        z = join(w, w2, m)
        if z: el = [(n, w), ("V", m), (n2, w2)]; D.setdefault(z, el); two.append((z, el))
    for (z, el), (n2, w2), m in itertools.product(two, forms, (-1, 0, 1)):
        q = join(z, w2, m) if turn(el) + (n2 in CORNER) <= 2 else None
        if q: D.setdefault(q, el + [("V", m), (n2, w2)])
    code = {n: chr(65 + i) for i, n in enumerate(PIECES)}                       # C++ 側では1文字の英字で扱う
    with open(fn, "w") as f:
        f.write("# " + " ".join(f"{code[n]}:{speed(n)}:{int(n in CORNER)}" for n in PIECES) + "\n")
        for w, el in D.items(): f.write(w + f" {len(el)}" + "".join(f" . {e[1]} 0 0" if e[0] == "V" else " %s %d %d %d" % (code[e[0]], DISP[e[1]][2], *DISP[e[1]][:2]) for e in el) + "\n")
    print(f"{len(D)} 語")


if __name__ == "__main__": main()
