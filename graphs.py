#!/usr/bin/env python3
"""Independent finite cross-checks and static figures. Python 3, no dependencies.

The Lean proofs do not import the output of this script.
"""
from ast import literal_eval
import csv
from html import escape
from itertools import permutations, product
from math import log10
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FIG = ROOT / "figures"
FIG.mkdir(exist_ok=True)
INK, SLATE, LINE = "#142f41", "#486276", "#cbdbdf"
TEAL, AMBER, BLUE = "#006c60", "#a54516", "#28599b"
PALE, MIST = "#e0f3ee", "#f0f5f7"


def inverse(w):
    return tuple(w.index(i) + 1 for i in range(1, 12))


def mirror(w):
    return tuple(12 - a for a in reversed(w))


def orbit(w):
    return {w, inverse(w), mirror(w), mirror(inverse(w))}


def enumerate_words():
    """Generate parity-preserving derangements, then test adjacent gaps."""
    odd, even = range(1, 12, 2), range(2, 12, 2)
    for p in permutations(odd):
        if any(a == b for a, b in zip(p, odd)):
            continue
        for q in permutations(even):
            if any(a == b for a, b in zip(q, even)):
                continue
            w = tuple((q if i % 2 else p)[i // 2] for i in range(11))
            if all(j < i if i % 2 else i + 1 < j
                   for i, (a, b) in enumerate(zip(w, w[1:]), 1)
                   for j, t in enumerate(w, 1) if min(a, b) < t < max(a, b)):
                yield w


def lean_words(module, name):
    text = (ROOT / "Proofs" / (module + ".lean")).read_text()
    part = text.split("def " + name + " :", 1)[1]
    raw = part[part.index("[["):part.index("]]") + 2]
    return [tuple(w) for w in literal_eval(raw)]


def short(w):
    return "".join("0123456789AB"[i] for i in w)


WORDS = sorted(enumerate_words())
REPS = sorted({min(orbit(w)) for w in WORDS})
CLASSES = {9: "A", 17: "B", 2: "C"}
SURVIVORS = set().union(*(orbit(REPS[i]) for i in CLASSES))
assert len(WORDS) == 66 and len(REPS) == 21 and len(SURVIVORS) == 8
assert sorted(lean_words("Eleven", "candidates11")) == WORDS
assert sorted(lean_words("Classification", "survivors")) == sorted(SURVIVORS)
assert set(lean_words("Classification", "thirdClass")) == orbit(REPS[2])

with (FIG / "words.csv").open("w", newline="") as out:
    table = csv.writer(out, lineterminator="\n")
    table.writerow(["class_index", "outcome", "representative", "size", "orientations"])
    for i, w in enumerate(REPS):
        group = sorted(short(v) for v in orbit(w))
        table.writerow([i, CLASSES.get(i, "excluded"), short(w), len(group), " ".join(group)])

# Regions below x1, from x1 to x4, from x4 to x8, from x8 to x11, above x11.
F = [{0, 1, 2}, {2}, {2, 3, 4}, {0, 1}, {1, 2}]
G = [{2, 3}, {3, 4}, {0, 1, 2}, {2}, {2, 3, 4}]


def weight(i, k):
    return int(i == 4 and k <= 2) - int(i == 0 and k >= 2)


def gain(i, j, k, l):
    return weight(j, l) + int(i >= 3) - weight(i, k) - int(k >= 3)


allowed = [t for t in product(range(5), repeat=4)
           if t[1] in F[t[0]] and t[2] in G[t[1]] and t[3] in F[t[2]]]
assert all(gain(*t) >= 0 for t in allowed)
assert gain(2, 4, 2, 2) == 1
with (FIG / "transitions.csv").open("w", newline="") as out:
    table = csv.writer(out, lineterminator="\n")
    table.writerow(["t", "f(t)", "H(t)", "f(H(t))", "gain"])
    for t in allowed:
        table.writerow([*t, gain(*t)])


class Figure:
    def __init__(self, height, title, caption):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" '
            f'viewBox="0 0 1120 {height}" role="img" aria-labelledby="title description">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="description">{escape(caption)}</desc>',
            f'<rect width="1120" height="{height}" fill="#ffffff"/>']
        self.text(38, 42, title, 28, INK, 700)
        self.text(38, 73, caption, 19, SLATE)

    def text(self, x, y, value, size=18, color=INK, bold=400, align="start", mono=False):
        family = "Courier New, monospace" if mono else "Arial, Helvetica, sans-serif"
        self.items.append(
            f'<text x="{x}" y="{y}" text-anchor="{align}" font-family="{family}" '
            f'font-size="{size}" font-weight="{bold}" fill="{color}">{escape(str(value))}</text>')

    def line(self, x, y, xx, yy, color=LINE, width=1.5, dash=False):
        style = ' stroke-dasharray="6 6"' if dash else ''
        self.items.append(
            f'<path d="M{x},{y} L{xx},{yy}" stroke="{color}" stroke-width="{width}"{style}/>')

    def rect(self, x, y, w, h, color, radius=0):
        self.items.append(
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}" fill="{color}"/>')

    def dot(self, x, y, r, color):
        self.items.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>')

    def save(self, name):
        (FIG / (name + ".svg")).write_text("\n".join(self.items + ["</svg>", ""]), encoding="utf-8")


def guarantee(n):
    """Lower bound for |Fix(H^n)|, checked against closed walks."""
    assert n >= 1
    a, b = 11, 133
    for _ in range(1, n):
        a, b = b, 11 * b + 6 * a
    return a


def check_counts():
    # State 0 is the extra interval. Only six branches reach that far.
    wide = {1, 2, 5, 6, 9, 10}
    states = range(12)
    walks = [[int(i == j) for j in states] for i in states]
    for n in range(1, 13):
        walks = [[sum(walks[k][j] for k in states if k or i in wide)
                  for j in states] for i in states]
        assert sum(walks[i][i] for i in states) == guarantee(n)
        assert guarantee(n) >= 11 ** n


def growth():
    check_counts()
    fig = Figure(480, "If H has eleven fixed points", "Lower bounds for the number of fixed points of each iterate. The vertical scale is logarithmic.")
    ax = lambda j: 145 + 171 * j
    ay = lambda v: round(406 - 46 * log10(v), 2)
    for k in range(7):
        y = ay(10 ** k)
        fig.line(125, y, 1082, y)
        fig.text(114, y + 6, f"{10 ** k:,}", 17, SLATE, align="end")
    for j in range(6):
        x, y = ax(j), ay(guarantee(j + 1))
        if j:
            fig.line(ax(j - 1), ay(guarantee(j)), x, y, TEAL, 4)
        fig.dot(x, y, 9, "#ffffff")
        fig.dot(x, y, 6, TEAL)
        fig.rect(x - 58, y - 37, 116, 22, "#ffffff")
        fig.text(x, y - 17, f"{guarantee(j + 1):,}", 21, TEAL, 700, "middle")
        fig.text(x, 432, j + 1, 19, SLATE, align="middle")
    fig.text(565, 465, "Number of iterations of H", 18, INK, 700, "middle")
    fig.save("growth")


def patterns():
    fig = Figure(582, "The 21 symmetry classes", "Each panel shows the rank of f(xᵢ) at positions 1 to 11. Only the three labelled panels survive the exclusions.")
    for i, w in enumerate(REPS):
        x, y = 33 + 151 * (i % 7), 96 + 143 * (i // 7)
        keep = i in CLASSES
        color = TEAL if keep else "#567184"
        fig.rect(x, y, 143, 133, PALE if keep else MIST, 7)
        fig.text(x + 10, y + 21, f"{i:02}", 15, color, 700)
        if keep:
            fig.text(x + 132, y + 21, "Case " + CLASSES[i], 16, color, 700, "end")
        for a in (1, 6, 11):
            fig.line(x + 16, y + 104 - 7 * a, x + 126, y + 104 - 7 * a, LINE, 1)
        fig.line(x + 16, y + 97, x + 126, y + 27, "#a4b9bf", 1.4, True)
        for pos, k in enumerate(w):
            fig.dot(x + 16 + 11 * pos, y + 104 - 7 * k, 3.8, color)
        fig.text(x + 71, y + 121, short(w), 17, color, 700, "middle", True)
    fig.text(38, 557, "A = 10 and B = 11 inside each word. The dashed line marks unchanged ranks.", 18, SLATE)
    fig.save("classes")


def matrices():
    fig = Figure(455, "Allowed transitions in cases A and B", "Read across a row. A coloured cell permits the indicated move between regions. Pale cells are excluded.")
    for k, (matrix, name, color) in enumerate([(F, "First map  f", TEAL), (G, "Second map  g", BLUE)]):
        a = 125 + 552 * k
        fig.text(a + 150, 114, name, 22, color, 700, "middle")
        for i in range(5):
            fig.text(a + 61 * i + 28, 144, i, 19, SLATE, 700, "middle")
            fig.text(a - 21, 182 + i * 44, i, 19, SLATE, 700, "middle")
            for j in range(5):
                x, y = a + 61 * j, 155 + 44 * i
                yes = j in matrix[i]
                fig.rect(x, y, 56, 39, color if yes else "#f0f4f6", 4)
                if yes:
                    fig.dot(x + 28, y + 19.5, 4, "#ffffff")
        fig.text(a - 62, 144, "From", 16, SLATE, align="end")
        fig.text(a + 319, 144, "To", 16, SLATE)
    fig.line(560, 101, 560, 380)
    fig.text(560, 420, "The five regions run from left to right, separated by fixed points 1, 4, 8 and 11.", 19, INK, 400, "middle")
    fig.save("regions")


def crossing():
    fig = Figure(376, "Case C forces eleven covering intervals", "A schematic of the required inequalities. A connecting line does not assume that H is monotone.")
    x = lambda i: 112 + 83 * i
    y = lambda i: 118 if i % 2 == 0 else 284
    for level, label in ((141, "b"), (261, "a")):
        fig.line(95, level, 1050, level, LINE, 2, True)
        fig.text(77, level + 6, label, 21, SLATE, 700, "end")
    for j in range(11):
        fig.line(x(j), y(j), x(j + 1), y(j + 1), TEAL if j % 2 == 0 else BLUE, 3.6)
        fig.text(x(j) + 41.5, 322, j + 1, 18, INK, 700, "middle")
    for j in range(12):
        fig.dot(x(j), y(j), 6, INK)
        fig.line(x(j), 304, x(j), 326)
    fig.text(x(0), 350, "a", 19, SLATE, 700, "middle")
    fig.text(x(11), 350, "b", 19, SLATE, 700, "middle")
    fig.text(560, 353, "Each interval maps across the whole of [a, b].", 18, SLATE, align="middle")
    fig.save("covering")


def separated():
    fig = Figure(238, "A gap between every pair of witnesses",
                 "The selected points appear in spatial order. The spacing is schematic.")
    fig.line(62, 132, 1058, 132, SLATE, 2)
    for x in (62, 1058):
        fig.line(x, 123, x, 141, SLATE, 2)
    def gap(x, y):
        fig.rect(x - 11, y - 11, 22, 22, "#ffffff")
        fig.line(x - 7, y - 7, x + 7, y + 7, AMBER, 3.8)
        fig.line(x - 7, y + 7, x + 7, y - 7, AMBER, 3.8)
    for x in (129, 301, 530, 753, 911, 1018):
        fig.dot(x, 132, 9.5, TEAL)
    for x in (221, 404, 597, 854, 952):
        gap(x, 132)
    fig.dot(115, 199, 9.5, TEAL)
    fig.text(139, 206, "Chosen point of least period n", 21, INK)
    gap(553, 199)
    fig.text(577, 206, "Point that does not return after n steps", 21, INK)
    fig.save("separated")


def check_traversals():
    """Test the two displacement inequalities for each order and orientation.

    This independent finite check infers ALL forced low and high barriers
    from the rank gaps. The Lean proof uses only gaps 4 and 7.
    """
    def conflicts(p, starts_low, other_low):
        # The endpoint images on gap i bracket every t in [lo, hi].
        # On an odd gap, g(t) <= x_(i+1). On an even gap, g(t) >= x_i.
        first = 4 if starts_low and other_low and inverse(p)[0] > 3 else 3
        targets = [(first, 6, starts_low), (6, 9, not starts_low)]
        for i, (a, b) in enumerate(zip(p, p[1:]), 1):
            lo, hi = sorted((a, b))
            for left, right, high in targets:
                if lo <= left and right <= hi:
                    if high and i % 2 == 1 and i + 1 < 9:
                        return True
                    if not high and i % 2 == 0 and i > 3:
                        return True
        return False

    count = 0
    for p in sorted(SURVIVORS):
        for f_low, g_low in product((False, True), repeat=2):
            assert (conflicts(p, g_low, f_low) or
                    conflicts(inverse(p), f_low, g_low)), (p, f_low, g_low)
            count += 1
    assert count == 32
    print(f"{count} rank and orientation combinations excluded")


def traversals():
    fig = Figure(480, "Three crossings in each direction",
                 "Schematic only. The shaded band in each panel represents the other interval.")
    for x, name, colour, source, target, levels in [
        (42, "f", TEAL, "X", "Y", (265, 141, 278, 137)),
        (590, "g", BLUE, "Y", "X", (139, 274, 141, 265)),
    ]:
        fig.text(x, 115, name + " crosses " + target + " three times", 21, colour, 700)
        x0 = x + 64
        fig.rect(x0, 159, 412, 92, PALE if source == "X" else "#e8f0fa")
        for upper, y in [(True, 159), (False, 251)]:
            fig.text(x0-10, y+6, "high" if upper else "low", 18, SLATE, align="end")
            fig.line(x0, y, x0+412, y, colour, 1.5, True)
        positions = [x0, x0+125, x0+302, x0+412]
        for j, (xx, yy) in enumerate(zip(positions, levels)):
            if j:
                fig.line(positions[j-1], levels[j-1], xx, yy, colour, 3.5)
            fig.dot(xx, yy, 6, colour)
            fig.text(xx, 310, source+str(j), 19, INK, 600, "middle")
    fig.line(40, 335, 1080, 335)
    fig.text(40, 370, "Fixed points forced by the theorem", 21, INK, 700)
    for i, colour in enumerate((TEAL, BLUE, TEAL)):
        x = 56 + 335 * i
        fig.line(x, 411, x+335, 411, LINE, 3)
        fig.line(x, 400, x, 422, SLATE, 2)
        for k in (0.25, 0.5, 0.75):
            fig.dot(x+335*k, 411, 7.5, colour)
        fig.text(x+167.5, 454, "at least 3", 19, colour, 700, "middle")
    fig.line(1061, 400, 1061, 422, SLATE, 2)
    fig.text(1078, 370, "At least 9 inside Y and at least 13 on the full unit interval.",
             19, SLATE, align="end")
    fig.save("traversals")



if __name__ == "__main__":
    check_traversals()
    traversals()
    growth()
    patterns()
    matrices()
    crossing()
    separated()
    print("66 words, 21 classes, 8 surviving words in 3 classes")
    print(f"{len(allowed)} allowed transitions, {sum(gain(*t) > 0 for t in allowed)} strict")
