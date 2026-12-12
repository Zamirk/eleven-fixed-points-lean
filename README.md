# Eleven fixed points and their iterates

[![Lean verification](https://github.com/Zamirk/eleven-fixed-points-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/eleven-fixed-points-lean/actions/workflows/verify.yml)

Let $f$ and $g$ be commuting continuous maps of the closed unit interval into itself, with no common fixed point. Write $H=f\circ g$. **If $H$ has exactly 11 fixed points, then at least 133 points return after two steps and 1,529 after three.**

[Research note · PDF](Eleven-fixed-points-and-their-iterates.pdf) · [Simultaneous preimages · PDF](Simultaneous-preimages.pdf) · [Agreement orbits · PDF](Agreement-orbits.pdf) · [Growth theorem](Proofs/MainResult.lean) · [Proof guide](Proof.md) · [Earlier work](ATTRIBUTION.md) · [Lean audit](verification/lean.txt)

## The question

[Jeff Norden asks](https://mathoverflow.net/questions/200568) whether $H$ can have exactly eleven fixed points. The known Boyce and Huneke examples have thirteen. **Existence at eleven remains unresolved here.** This project proves necessary conditions for any such example.

## The growth theorem

For every $n\ge1$, the [formal proof](Proofs/MainResult.lean#L94-L119) gives at least $c_n$ distinct fixed points of $H^n$, where

$$
c_1=11,\qquad c_2=133,\qquad c_{n+2}=11c_{n+1}+6c_n.
$$

In particular $c_n\ge11^n$. The full fixed set of a later iterate can be infinite.

![Lower bounds for the first six iterates, ranging from 11 to 2,338,273 on a logarithmic scale](figures/growth.svg)

The bound concerns points returning after $n$ steps. Their *least* period can divide $n$. For example, at least 133 points return after two steps. Removing the eleven fixed points leaves at least 122 points of least period two, giving at least **61 distinct two-cycles**. The same reasoning gives at least **506 three-cycles**.

## Why the count grows

The two functions permute the eleven fixed points in inverse orders. Lean checks the reduction from 66 possible orderings to [three families](Proof.md#the-three-cases) recorded by [Boyce in 1969, page 78](https://zengfk.com.cn/appendix_files/COMMUTING_FUNCTIONS_WITH_NO_COMMON_FIXED_POINT.pdf#page=2).

| Case | What any example would force | Proof |
|---|---|---|
| A and B | For each $n\ge2$, infinitely many points of least period $n$ in different connected components of the fixed set of $H^n$ | [Five regions](Proofs/AllPeriods.lean) and [separation](Proofs/Components.lean) |
| C | Eleven intervals covering their union, with six also covering an extra interval | [Extra crossing](Proofs/Additional.lean) and [counting returns](Proofs/TwoTargets.lean) |

In particular, if the fixed set of even one later iterate is a finite union of intervals and individual points, [only C remains possible](Proofs/MainResult.lean#L144-L153).

Two more consequences hold for the original question.

- [Exactly twelve is impossible](Proofs/MainResult.lean#L27-L38). Eleven marked crossings would leave one point fixed by both functions.
- [An exterior two-cycle is compulsory at eleven](Proofs/MainResult.lean#L123-L132). There must be points $a<b$ with $H(a)=b$ and $H(b)=a$ such that **every** fixed point lies strictly between them. A fixed endpoint therefore forces at least thirteen fixed points if the set is finite.

## When thirteen fixed points are unavoidable

Suppose there are intervals $X,Y\subseteq[0,1]$ such that $f$ crosses $Y$ three times on $X$ and $g$ crosses $X$ three times on $Y$. At four increasing positions the values must alternate between at or below the lower endpoint and at or above the upper endpoint. Either map may start high or low.

**Then $H$ has at least thirteen distinct fixed points.** The intervals can overlap or differ. The maps can turn between the four marked positions. The [Lean theorem](Proofs/Reciprocal.lean#L247-L265) includes the case of infinitely many fixed points.

![Four values of each map alternate across the other interval. Each of three pieces of Y contains at least three fixed points.](figures/traversals.svg)

The [rank argument](Proof.md#three-crossings-in-each-direction) explains why the nine visible witnesses force at least thirteen points in total. This gives a test for rejecting candidate constructions at eleven. Whether every candidate must have such a pair of intervals is open here.

## Thirteen inputs where both outputs are fixed

Write $X$ for the fixed set of $H$. There are [at least thirteen distinct inputs](Proofs/JointCount.lean#L92) $t$ with $f(t)\in X$ and $g(t)\in X$. This holds without the crossing hypothesis above.

**What if exactly eleven points are fixed?** At least two other inputs must repeat the pair of outputs of a fixed point. One lies on each side of the sixth fixed point. Each extra input lands on a fixed point after one application of $H$ and stays there.

![In case A two extra inputs repeat rank 6. In B two inputs repeat ranks 2 and 10. C requires four such inputs.](figures/joint.svg)

For example, the two orange boxes in row A give two inputs with the same two outputs as the sixth fixed point. These inputs are **outside** the fixed set. If any later iterate has only finitely many fixed points, only C can occur at eleven. The four extra inputs then raise the count to [at least fifteen](Proofs/JointConsequences.lean#L34).

[Two-page supplement](Simultaneous-preimages.pdf) · [Proof and interval table](Proof.md#simultaneous-preimages) · [Consequence for injective pairs](Proofs/JointConsequences.lean#L62)

## When the maps agree on a three-cycle

**If $f(z)=g(z)$ and $f^3(z)=z$ at even one input in the interval, $H$ has at least thirteen distinct fixed points.** The conclusion allows an infinite fixed set.

Commutation keeps the maps together after their first agreement. If there were exactly eleven fixed points, this common orbit would eventually alternate between two of them or follow one of the routes below repeatedly. Neither pattern permits a return in three steps.

![Cases A and B lead to a two-cycle. In C a common orbit goes from gap 2 to gap 5, possibly through gaps 4 and 8, before crossing the entire fixed set.](figures/agreement.svg)

The agreement hypothesis matters. Two maps can go around the same three points in opposite directions. In that case the composition fixes all three, and this test does not apply.

[Illustrated supplement](Agreement-orbits.pdf) · [Why the routes repeat](Agreement-orbits.md) · [Lean theorem](Proofs/ThreeCycle.lean)

## Reproduce the checks

Install the toolchain manager [Elan](https://github.com/leanprover/elan). In the repository root run

```bash
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' Proofs/*.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
python3 joint_diagram.py
python3 agreement_diagram.py
```

Lean 4.33.1 and the Mathlib revision are pinned. The [verification script](verify.sh) builds 57 modules in a clean directory, checks the axioms of 109 named declarations and runs `leanchecker` on each module. [GitHub Actions](.github/workflows/verify.yml) repeats the checks and verifies the committed figures and checksums.

The [Python enumeration](graphs.py) reproduces the [66 words](figures/words.csv) and [60 local transitions](figures/transitions.csv). It checks all 32 combinations of starting directions and rank orders in the crossing argument. It also cross-checks the recurrence against closed walks among twelve intervals for the first twelve iterates. The [second script](joint_diagram.py) prints the eight rows of the interval table and checks the endpoint signs. The [third script](agreement_diagram.py) checks the rank orders and possible routes for agreement points. Lean checks the bounds independently of Python.

## Authorship and scope

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)), with OpenAI Codex assistance in research, formalisation, computation and writing. [Source credits and modifications](ATTRIBUTION.md) include the upstream Lean work and an earlier submission proving the lower bound of eleven. This repository makes no claim to a first solution of that lower bound, historical priority or human peer review.

[Apache 2.0](LICENSE) · [Upstream notice](NOTICE) · [Citation](CITATION.cff)
