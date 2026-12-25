"""Add the 8 starts of Aether-254 to boards.json, so that it holds the 842 starts of the text.

    git clone https://github.com/Aether-254/langtonsant
    python3 add_aether.py langtonsant

We found no licence in that repository, so its boards are not copied here.
"""
import glob, json, os, re, sys

B = json.load(open('boards.json'))
have = {(tuple(b['start']), tuple(sorted(map(tuple, b['cells'])))) for b in B}
for f in sorted(glob.glob(os.path.join(sys.argv[1], 'research/spiral-joints/corners/**/*.txt'), recursive=True)):
    lines = open(f).read().split('\n')
    head = lines[0].split()
    if len(head) != 3 or not all(re.fullmatch(r'-?\d+', z) for z in head):
        continue
    r, c, h = map(int, head)
    cells = sorted((x, -y) for y, l in enumerate(lines[1:]) for x, ch in enumerate(l) if ch == 'X')
    if cells and ((c, -r, h), tuple(cells)) not in have:
        have.add(((c, -r, h), tuple(cells)))
        B.append(dict(n=796 + sum(b['src'].startswith('Aether') for b in B), name='aether-' + os.path.basename(f)[:-4], src='Aether-254/langtonsant', who='Aether-254', start=[c, -r, h], cells=cells))
json.dump(B, open('boards.json', 'w'))
print(len(B), 'starts (the text used the 8 starts that were public on 25 December 2026)')
