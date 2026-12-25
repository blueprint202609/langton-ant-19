#!/usr/bin/env python3
"""classify.py - 有限個の黒マスから始めたアリが、ハイウェイを作るかどうかを判定する（標準ライブラリのみ）

  python3 classify.py cells.txt [最大歩数]      # cells.txt は「x y」を1行1マス。アリは (0,0) から北向き（既定 200万歩）
  python3 classify.py --list starts.txt        # starts.txt の形式（1行1配置。- なら標準入力）をまとめて判定し、環の型を表にする

判定
  ハイウェイができる   : 104歩周期に入り、それまでに触れた範囲と残りの黒マスの外へ出た（確定）
  ハイウェイができない : 踏むことになる初期の黒マスをすべて踏んだあと、環が続けて5回「正しく」閉じた（分類予想による判定）
                         さらに同じ環が24周続き、前からある黒マスがすべて内側にあれば、命題A により確定
                         表にない語でも、2周ぶんの手順が同じ形で伸び続けていれば渦と答える（こちらは確定ではない）
  見かけの渦           : 環は閉じているが、速い継ぎ目の先に遅い継ぎ目がある（ぶつかる周を予測し、実際に走らせて確かめる）

環が「正しく」閉じるとは
  (1) 左回りに1回転（左に曲がる角が4つ）し、自分と交わらない
  (2) 部品の変位を向きをそろえて足すと、前の周より外へちょうど2マス、壁に沿って 2 (mod 4) マスずれる
      余りが (1,-1) のときは、その辺に遅い継ぎ目がなければ N が1つ生まれて閉じる
  (3) どの辺でも、継ぎ目が遅い順（X, J, その他）に並ぶ
予想と命題A（定理5）は ../CLASSIFICATION.ja.md にある。
"""
import bisect, re, sys

V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"                    # 壁: 32歩で4マス進む
# 部品: 1周ごとに交互に使う2つの語（V と同じ位相で切り出したもの）。ギリシャ文字は左に曲がる角、英字は継ぎ目
PIECES = {
    "α": ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR"),
    "J": ("RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"),
    "N": ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"),
    "β": ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRLLRRRRLLRRLRRLRRRRLRLRLLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLLLLRLLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR"),
    "γ": ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR"),
    "δ": ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLLLLRLLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRLLRRRRLLRRLRRLRRRRLRLRLLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR"),
    "P": ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"),
    "Q": ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"),
    "X": ("RRRLRLLLLRRRRLRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR",
          "RRRLRLLLLRRRRLRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR"),
}
CORNER = "αβγδ"
ALONG = {"X": (-2, -2), "J": (-2, 2)}                     # 部品の始点が壁に沿って何マス動くか（1つ目の語の周のあと, 2つ目の語の周のあと）。ほかはすべて (-2, 6)
GAIN = {"α": 30, "β": 46, "γ": 46, "δ": 46, "X": 16, "J": 16, "N": 24, "P": 32, "Q": 24}      # 2周あたりの黒マスの増加（環ではこの和になる）
STEP = [(0, 1), (1, 0), (0, -1), (-1, 0)]                 # 北 東 南 西
FORMS = [(n, w) for n, ws in PIECES.items() for w in dict.fromkeys(ws)]
along = lambda c: ALONG.get(c, (-2, 6))
speed = lambda c: sum(along(c)) // 4                      # 2周あたり何ブロック進むか


def disp(w):
    """北へ伸びる壁から始めたときの変位 (dx,dy) と左折の回数"""
    x = y = 0; h = 1
    for c in w: h = (h + (3 if c == "L" else 1)) % 4; x += STEP[h][0]; y += STEP[h][1]
    return x, y, (1 - h) % 4


DISP = {w: disp(w) for _, w in FORMS}


def parse(w, memo={}):
    """壁と壁のあいだの語を、部品と短い壁 V^m (m=-1,0,1) に分ける。分けられなければ None"""
    if w in memo: return memo[w]
    memo[w] = None; best = None
    for n, p in FORMS:
        if w == p: best = [(n, p)]; break
        if w.startswith(p):
            r = w[len(p):]; m = 0
            if r.startswith(V) and parse(r) is None: r = r[32:]; m = 1
            q = parse(r)
            if q: best = [(n, p), ("V", m)] + q; break
    if not best:
        for n, p in FORMS:                                # 境目で V の一部が打ち消しあう場合 (m=-1)
            for t in range(1, 32):
                if p.endswith(V[t:]) and w.startswith(p[:t - 32]) and len(w) > len(p) - 32 + t:
                    q = parse_exact(V[:t] + w[len(p) - 32 + t:])
                    if q: best = [(n, p), ("V", -1)] + q; break
            if best: break
    memo[w] = best; return best


def parse_exact(w):
    for n, p in FORMS:
        if w == p: return [(n, p)]
    return parse(w) if len(w) < 900 else None


def runs(t):
    return [(m.start(), (m.end() - m.start()) // 32) for m in re.finditer("(?:%s){2,}" % V, t)]


def rot(x, y, k):
    for _ in range(k % 4): x, y = -y, x
    return x, y


def rings(t, after):
    """最後の壁まで途切れず続く部品の列から、環の閉じ方を順に返す: (開始歩, ずれx, ずれy, 次の4辺)。辺は ("V", 個数) と (部品, 語の番号) の列"""
    d = runs(t); e = len(d) - 1; seq = []
    if e < 1: return []
    j = e
    while j > 0:
        a = d[j - 1][0] + 32 * d[j - 1][1]; q = parse(t[a:d[j][0]]) if d[j][0] - a < 1400 else None
        if not q or a <= after: break
        seq = [(n, w, a) for n, w in q] + ([("V", d[j][1], a)] if j < e else []) + seq; j -= 1
    x = y = r = 0; cp = []; sides = []; cur = []
    for n, w, a in seq:
        if n == "V": dx, dy = rot(0, 4 * w, r); x += dx; y += dy; cur.append((n, w)); continue
        dx, dy, q = DISP[w]; dx, dy = rot(dx, dy, r); x += dx; y += dy; r += q; cur.append((n, PIECES[n].index(w)))
        if n in CORNER: cp.append((x, y, r, a)); sides.append(cur); cur = []
    out = []
    for m in range(len(cp) - 4):
        dx, dy = rot(cp[m + 4][0] - cp[m][0], cp[m + 4][1] - cp[m][1], -cp[m][2]); ey = (dy + 2) % 4
        out.append((cp[m][3], dx - 2, ey - 4 if ey == 3 else ey, sides[m + 1:m + 5]))
    return out


names = lambda side: "".join(n for n, _ in side if n != "V")
ordered = lambda s: all(speed(a) <= speed(b) for a, b in zip(s, s[1:]))


def chase(side):
    """速い継ぎ目が遅い継ぎ目に追いつくまでの周の見込み"""
    p = [i for i, (n, _) in enumerate(side) if n != "V"]; r = []
    for i, k in zip(p, p[1:]):
        a, b = side[i][0], side[k][0]
        if speed(a) > speed(b): r.append(2 * sum(m for _, m in side[i + 1:k]) // (speed(a) - speed(b)))
    return min(r) if r else None


def steady(a, b):
    """1周前の辺 a から今の辺 b へ、部品の並びが同じで、語が入れ替わり、壁の長さが表のとおりに変わっているか"""
    A, B = ([e for e in s if e[0] != "V"] for s in (a, b)); wa, wb = ([m for n, m in s if n == "V"] for s in (a, b)); e = -2      # e = 手前の壁の始まりが沿って動いた量。角のあとは -2
    if names(a) != names(b) or not len(A) == len(wa) == len(wb): return False
    for (n, f), (_, g), p, q in zip(A, B, wa, wb):
        w = PIECES[n]
        if w[g] != w[1 - f] or 4 * (q - p) != along(n)[f] - e: return False
        e = along(n)[f] + DISP[w[1 - f]][1] - DISP[w[f]][1]
    return True


def apart(pos, step):
    """step[m] = m 番目の角の始まりの歩。最後の2周で踏んだマスを、その前の CLEAR 周のあいだに向かい側の辺が踏んでいなければ真"""
    who = {}; n = len(step) - 1
    for m in range(n - 4 * (CLEAR + 2), n):
        for c in pos[step[m]:step[m + 1]]:
            r = who.setdefault(c, [-99] * 4)
            if m >= n - 8 and m - r[(m + 2) % 4] <= 4 * CLEAR + 4: return False
            r[m % 4] = m
    return True


def recipe(t):
    """表にない語でもよい: V の並びの長さが周期ごとに一定ずつ伸び、ほかの語が変わらない手順を探す"""
    d = runs(t)[:-1]; n = len(d); k = [c for _, c in d]; g = [None] + [t[d[j - 1][0] + 32 * k[j - 1]:d[j][0]] for j in range(1, n)]
    for p in range(1, 65):
        j = n - 1
        while j - 2 * p >= 1 and g[j] == g[j - p] and k[j] - k[j - p] == k[j - p] - k[j - 2 * p] >= 0: j -= 1
        if n - 1 - j >= 2 * p and any(k[n - 1 - q] > k[n - 1 - q - p] for q in range(p)): return p, [len(x) for x in g[n - p:]]
    return None


def enclosed(loop):
    """閉じた折れ線 loop（格子点の列）の線上か内側にあるかどうかを答える関数"""
    on = set(loop); rows = {}
    for (x1, y1), (x2, y2) in zip(loop, loop[1:] + loop[:1]):
        for y in range(min(y1, y2), max(y1, y2)): rows.setdefault(y, []).append(x1 + (y - y1) * (x2 - x1) / (y2 - y1))
    for r in rows.values(): r.sort()
    def test(c): r = rows.get(c[1], ()); return c in on or (len(r) - bisect.bisect_right(r, c[0])) % 2 == 1
    return test


LAPS, CLEAR = 24, 8                                       # 命題A: 正しい環が LAPS 周続けば永久に続く。CLEAR 周以上前の環とその内側には、もう触れない


def classify(cells, limit=2000000, say=print, start=(0, 0, 0)):
    """(判定, 歩数, 確定か) を返す。判定は H=ハイウェイ, S=渦, U=未決"""
    black = set(cells); fresh = set(cells); x, y, h = start; turns = []; pos = []; last = -1; T = 0; nxt = 2000; warned = False; found = None
    while T < limit:
        for _ in range(min(nxt, limit) - T):
            c = (x, y); pos.append(c); b = c in black
            if c in fresh: fresh.discard(c); last = T if b else last
            if b: black.discard(c); h = (h + 3) % 4; turns.append("L")
            else: black.add(c); h = (h + 1) % 4; turns.append("R")
            x += STEP[h][0]; y += STEP[h][1]; T += 1
        nxt = max(T + 2000, T * 9 // 8); t = "".join(turns)
        if len(t) > 1300 and t[-1144:-104] == t[-1040:]:           # 104歩周期が10周期続いた
            i = len(t) - 1
            while i >= 104 and t[i] == t[i - 104]: i -= 1
            i -= 103; dx, dy = x - pos[-104][0], y - pos[-104][1]; old = pos[:max(i, 1)] + list(fresh)
            if all((x - a) * dx > 60 or (y - b) * dy > 60 for a, b in ((max(p[0] for p in old) if dx > 0 else min(p[0] for p in old), max(p[1] for p in old) if dy > 0 else min(p[1] for p in old)),)):
                if found is not None: say("予想の反例: 5回続けて正しく閉じた環が、あとで崩れました")
                say(f"判定: ハイウェイができる（{i} 歩目から。確定）"); return "H", i, True
            continue
        R = rings(t, last); good = 0
        for a, ex, ey, s in R:
            nm = [names(q) for q in s]; ok = all(map(ordered, nm)) and ((ex, ey) == (0, 0) or ((ex, ey) == (1, -1) and min(map(speed, nm[0])) > 0))
            good = good + 1 if ok else 0
        if not R:
            q = recipe(t) if T > 8000 and not fresh and found is None else None
            if q: say(f"判定: ハイウェイができない（渦。部品表にない語 {q[1]} を含む手順が3周期続いた。命題A の対象外なので確定ではない）"); return "S", T, False
            continue
        a, ex, ey, s = R[-1]; nm = [names(q) for q in s]; loop = pos[a:] if len(R) < 5 else pos[R[-5][0]:R[-1][0]]
        if good >= 5 and all(map(enclosed(loop), fresh)):
            if found is None:
                k = min(range(4), key=lambda i: nm[i:] + nm[:i]); ring = nm[k:] + nm[:k]; found = R[len(R) - good][0]
                say(f"判定: ハイウェイができない（渦。{found} 歩目からの環が正しく閉じ続けている）"); say(f"  環（各辺の部品、左回り）: {' / '.join(ring)}")
                say(f"  2周ごとの黒マスの増加: {sum(GAIN[c] for c in ''.join(ring))}")
            z = R[-4 * LAPS - 5:]                                   # z[m][3][0] は m 番目の角のすぐ先の辺。4つ後が、その次の周の同じ辺
            if good >= len(z) == 4 * LAPS + 5 and all(e[1:3] == (0, 0) for e in z) and all(steady(p[3][0], q[3][0]) for p, q in zip(z, z[4:])):
                when = {c: i for i, c in enumerate(pos)}; m = 4 * (LAPS - CLEAR); inner = enclosed(pos[z[m][0]:z[m + 4][0]])
                if apart(pos, [e[0] for e in z]) and all(inner(c) for c in black if when.get(c, -1) < z[0][0]):      # この 24 周より前からある黒マスが、すべて17周目の環の内側にあるか
                    say(f"  この環が {LAPS} 周続き、前からある黒マスはすべて内側。命題A により永久に渦（確定）"); return "S", T, True
        late = [chase(q) for q in s if chase(q) is not None]
        if (ex, ey) == (0, 0) and late and not warned and all(map(enclosed(loop), fresh)):
            warned = True; say(f"見かけの渦: 環は閉じているが順序が悪い（{' / '.join(nm)}）。約 {min(late)} 周後にぶつかって崩れる見込み。走らせて確かめます")
    if found is not None: return "S", T, False
    say(f"{limit} 歩では決まりませんでした"); return "U", T, False


def main():
    if len(sys.argv) < 2: sys.exit(__doc__)
    if sys.argv[1] != "--list":
        cells = [tuple(map(int, l.split()[:2])) for l in open(sys.argv[1]) if l.strip()]
        print(f"黒 {len(set(cells))} マス"); classify(cells, int(sys.argv[2]) if len(sys.argv) > 2 else 2000000); return
    count = {}; differ = 0
    for l in sys.stdin if sys.argv[2] == "-" else open(sys.argv[2], encoding="utf-8"):
        if l[0] == "#" or not l.strip(): continue
        n, known, a, b, c, *cells = l.split(); out = []; v, T, sure = classify([tuple(map(int, q.split(","))) for q in cells], 2000000, out.append, (int(a), int(b), int(c)))
        find = lambda k: next((q.split(k)[1] for q in out if k in q), None); ring, gain = find("左回り）: "), find("増加: "); key = {"H": "ハイウェイ", "S": "渦", "U": "未決"}[v] + ("（確定）" if sure else "")
        count[key] = count.get(key, 0) + 1; differ += v != known
        if ring: side = ring.split(" / "); ring = " / ".join(min(side[i:] + side[:i] for i in range(4)))
        print(f"{n}\t黒{len(cells)}\t{key}\t{ring or ('表にない語 ' + find('表にない語 ').split(' を')[0] if v == 'S' else f'{T} 歩目から' if v == 'H' else '')}" + (f"\t2周ごとに黒+{gain}" if gain else ""))
    print("合計: " + "、".join(f"{k} {c}" for k, c in count.items()) + f"。2列目に書いてある結末と違う判定 {differ}")


if __name__ == "__main__": main()
