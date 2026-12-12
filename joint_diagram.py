"""Check the rank arithmetic and draw the positions of simultaneous preimages.

Only Lean verifies the interval inequalities. This script checks the signs
used after those inequalities and the reduction to eight rank orders.
"""
import ast
import re
from pathlib import Path
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape

root = Path(__file__).resolve().parent


def read(name):
    return (root / 'Proofs' / name).read_text(encoding="utf-8")


def inverse(word):
    return [word.index(k) + 1 for k in range(1, 12)]


def mirror(word):
    return [12 - j for j in word[::-1]]


def audit(case, k, row):
    """Read the pair (rank, gap) and two range comparisons from each application."""
    text = read(f'Joint{k}.lean')
    word = ast.literal_eval(re.search(r'Realizes f g x (\[[^\]]+\])', text)[1])
    assert survivors[row] == word
    assert inverse(word) == survivors[row + (2 if k == 2 else 1)]
    ranks = {'f': [0] + word, 'g': [0] + inverse(word)}
    pairs = re.findall(r'Repeat f g x (\d+) (\d+)', text)
    steps = [line for line in text.splitlines() if '· apply joint c' in line]
    assert len(steps) == len(pairs) == (4 if case == 'C' else 2)
    result = []
    for (anchor, gap), line in zip(pairs, steps):
        e, j = int(anchor), int(gap)
        assert e % 2 == 0 and e not in (j, j + 1)
        intervals = re.findall(r'\((upper|lower) I(\d+)\.([fg])I I(\d+)\.\3I', line)
        assert [x[2] for x in intervals] == ['f', 'g']
        ref = int(intervals[0][1])
        signs, scores = [], []
        for bound, reference, name, target in intervals:
            assert int(reference) == ref and int(target) == j and e in (ref, ref + 1)
            p = ranks[name]
            sign = 1 if bound == 'upper' else -1
            signs.append('+' if sign == 1 else '-')
            # The reference gap extends on the claimed side at its other endpoint.
            assert sign * (p[2 * ref + 1 - e] - p[e]) > 0
            scores.append([sign * (p[v] - p[e]) for v in (j, j + 1)])
        left, right = (min(v) for v in zip(*scores))
        assert min(left, right) < 0 < max(left, right)
        table.append((case, j, e, ref, *signs, j if left > 0 else j + 1))
        result.append((j, e))
    return sorted(result)


data = read('Classification.lean').split('def survivors : List (List ℕ) :=')[1]
survivors = ast.literal_eval(data.split('/--')[0].strip())
assert len(survivors) == 8
table = []
A = audit('A', 9, 0)
B = audit('B', 17, 2)
C = audit('C', 2, 4)
R = sorted((11 - j, 12 - e) for j, e in C)
assert mirror(survivors[4]) == survivors[7] and inverse(survivors[7]) == survivors[5]
assert R == [(2, 10), (4, 8), (7, 6), (9, 4)]
assert all(len(dict(u)) == len(u) for u in (A, B, C, R))
print('Case, gap, rank, reference gap, signs for f and g, positive endpoint')
for row in sorted(table):
    print(*row)
print('Checked the endpoint signs for eight forced returns and the eight rank orders.')

ink='#132f44'; muted='#456273'; teal='#116e65'; orange='#ab4417'
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="548" viewBox="0 0 1120 548" role="img" aria-labelledby="title desc">',
'<title id="title">Extra inputs that repeat a fixed point’s two outputs</title>',
'<desc id="desc">The eleven fixed points are shown in order. Case A repeats rank six on both sides. Case B repeats ranks two and ten. Case C repeats four different ranks in four gaps.</desc>',
'<rect width="1120" height="548" fill="#ffffff"/>']
def label(x,y,t,size=18,color=ink,weight=400,anchor='start'):
    svg.append(f'<text font-family="Arial, sans-serif" x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}" fill="{color}">{escape(str(t))}</text>')
def dot(x,y,r,fill):
    svg.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{fill}"/>')
label(35,47,'Where both maps repeat a pair of outputs',30,ink,700)
label(35,84,'The dots mark the eleven fixed points in increasing order. An orange box marks an extra input in that gap.',19,muted)
label(35,112,'Its number gives the fixed point with the same two outputs. Only the order matters.',19,muted)
X=lambda a:222+72*(a-1)
label(36,164,'Case',17,muted,700)
for a in range(1,12):label(X(a),164,a,18,muted,700,'middle')
label(1035,164,'Extra',17,muted,700,'middle')
for j,(name,data) in enumerate([('A',A),('B',B),('C',C),('C reflected',R)]):
    y=205+j*71
    if j%2==0:svg.append(f'<rect x="28" y="{y-32}" width="1064" height="64" rx="6" fill="#f1f6f7"/>')
    label(38,y+7,name,20,ink,700)
    svg.append(f'<path d="M222 {y}h720" stroke="#a2bcc4" stroke-width="2"/>')
    for a in range(1,12):
        dot(X(a),y,8 if a in dict(data).values() else 5,teal if a in dict(data).values() else '#577688')
    for place,target in data:
        xx=X(place)+36
        svg.append(f'<rect x="{xx-17}" y="{y-16}" width="34" height="32" fill="{orange}" rx="5"/>')
        label(xx,y+6,target,17,'white',700,'middle')
    label(1035,y+7,'+'+str(len(data)),21,ink,700,'middle')
label(36,484,'Example',18,teal,700)
label(130,484,'In case A, an input between 4 and 5 and another between 7 and 8 both repeat the outputs at 6.',18,ink)
label(36,518,'These inputs are outside the fixed set. Exchanging the maps preserves each row.',18,muted)
svg.append('</svg>')
ET.fromstring(''.join(svg))
(root/'figures'/'joint.svg').write_text('\n'.join(svg)+'\n')
