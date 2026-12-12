"""Case C and the two-cycle in cases A and B. No metric scale."""

import ast
import re
from html import escape
from itertools import product
from pathlib import Path
from xml.etree import ElementTree as ET

root = Path(__file__).resolve().parent
src = (root / "Proofs" / "Classification.lean").read_text()


def table(name):
    return ast.literal_eval(
        re.search(
            r"def " + name + r" : List \(List ℕ\) :=\s*(\[\[.*?\]\])",
            src,
            flags=re.DOTALL,
        )[1]
    )


orders = table("survivors")
third = table("thirdClass")


def inverse(p):
    return [p.index(i) + 1 for i in range(1, 12)]


def mirror(p):
    return [12 - j for j in p[::-1]]


def at(p, i):
    return p[i - 1]


p0 = [3, 4, 7, 8, 11, 10, 9, 6, 5, 2, 1]
assert len(orders) == 8 and len(third) == 4
assert sorted(third) == sorted([p0, mirror(p0), inverse(p0), inverse(mirror(p0))])
opposite = []
for p in orders:
    q = inverse(p)
    assert not any(at(p, i) == i for i in range(1, 12))
    common = [i for i in range(1, 12) if at(p, i) == at(q, i)]
    assert common == ([] if p in third else [4, 8])
    for i in range(1, 12):
        if at(p, at(p, at(p, i))) == i:
            assert at(p, i) != at(q, i)
            opposite.append((p, i))
print(
    "Rank orders",
    len(orders),
    "rank triples with a return but opposite directions, counted by start and order",
    len(opposite),
)
assert len(opposite) == 36

# These arrows are analytic inputs, proved in RouteRanges, RouteOrder
# and RouteWalk. The two exterior regions have labels 0 and 11.
G = {0: {0, 2}, 2: {4, 5}, 4: {8}, 5: {11}, 8: {5}, 11: {0}}


def paths(G, v, s=()):
    if s and v == 0:
        yield s + (v,)
        return
    if v in s:
        raise ValueError((s, v))
    for w in sorted(G[v]):
        yield from paths(G, w, s + (v,))


P = list(paths(G, 2))
assert P == [(2, 4, 8, 5, 11, 0), (2, 5, 11, 0)]
print("Segments from gap 2 to the left exterior", P)
for mirror_image in (False, True):
    for row in P:
        if mirror_image:
            row = tuple(11 - i for i in row)
        assert len(set(row)) == len(row) and row[3] != row[0]
# Check the period-three conclusion using just coarse positions, including L -> L.
for i, j, k in product(G, repeat=3):
    if j in G[i] and k in G[j] and i in G[k]:
        assert i == j == k == 0
print(
    "Only three-step closed path is wholly on the left. The strict sign of H rules it out."
)
print("All finite checks passed. The diagram shows necessary conditions.")

routes = P
ink = "#142f4b"
red = "#a33617"
teal = "#006b5c"
blue = "#285a91"
muted = "#415a70"
plum = "#754178"
a = [
    '<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="618" viewBox="0 0 1060 618" role="img" aria-labelledby="title desc">',
    '<title id="title">Two possible patterns at eleven fixed points</title>',
    '<desc id="desc">In A and B all orbits starting where the maps agree settle on a two-cycle. In C every such orbit visits gap two and gap five. It can visit gaps four and eight between them. The next steps put it to the right and then to the left of the entire fixed set.</desc>',
    '<rect width="1060" height="618" fill="white" rx="14"/>',
]


def label(x, y, t, z=17, c=ink, b=False, align="start"):
    a.append(
        f'<text x="{x}" y="{y}" text-anchor="{align}" font-family="Helvetica, Arial, sans-serif" font-weight="{700 if b else 400}" font-size="{z}" fill="{c}">{escape(t)}</text>'
    )


def dot(x, y, c, r):
    a.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')


def path(d, c, w):
    a.append(
        f'<path d="{d}" fill="none" stroke="{c}" stroke-width="{w}" stroke-linecap="round" stroke-linejoin="round"/>'
    )


def box(x, y, w, h, fill):
    a.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="10" fill="{fill}"/>')


def arrow(x, u, y, c):
    path(f"M{x} {y}H{u}", c, 2.4)
    d = 1 if u > x else -1
    path(f"M{u - 8 * d} {y - 6} L{u} {y} L{u - 8 * d} {y + 6}", c, 2.4)


label(35, 42, "Where the two maps take an agreement point", 28, ink, True)
label(
    35,
    73,
    "If the composition fixes exactly eleven points, a common orbit must follow one of these patterns.",
    18,
    muted,
)
box(27, 95, 1006, 116, "#eaf6f2")
label(49, 134, "A or B", 22, teal, True)
label(
    49, 167, "After a bounded wait, both maps alternate between ranks 4 and 8.", 18, ink
)
for x, i in [(794, 4), (950, 8)]:
    dot(x, 152, teal, 28)
    label(x, 160, str(i), 22, "white", True, "middle")
arrow(834, 910, 145, teal)
arrow(910, 834, 159, teal)
box(27, 228, 1006, 302, "#f1f5fa")
label(49, 264, "C", 22, blue, True)
label(
    85,
    264,
    "Each visit to gap 2 starts one of two routes in the orientation shown.",
    18,
    ink,
)


def step(x, y, i):
    color = {0: teal, 11: red, 4: plum, 8: plum}.get(i, blue)
    t = {0: "Left", 11: "Right"}.get(i, "Gap " + str(i))
    box(x - 58, y - 23, 116, 46, color)
    label(x, y + 7, t, 19, "white", True, "middle")


xs = [111, 276, 443, 610, 777, 945]
for y, row, ids in [(327, routes[1], [0, 3, 4, 5]), (410, routes[0], range(6))]:
    prev = None
    for i, j in zip(row, ids):
        step(xs[j], y, i)
        if prev is not None:
            arrow(prev + 67, xs[j] - 67, y, muted)
        prev = xs[j]
label(
    49,
    473,
    "From the left, the orbit can stay there for several steps before returning to gap 2.",
    18,
    ink,
)
label(
    49,
    503,
    "Gap i lies between ranks i and i + 1. Left and Right lie strictly outside all eleven ranks.",
    17,
    muted,
)
label(
    35,
    567,
    "A return after three steps is impossible when the maps move together.",
    21,
    ink,
    True,
)
label(
    35,
    598,
    "This restriction allows two maps to traverse the same three points in opposite directions.",
    17,
    muted,
)
a.append("</svg>")
s = "\n".join(a) + "\n"
ET.fromstring(s)
(root / "figures" / "agreement.svg").write_text(s)
