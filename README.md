# Eleven fixed points and their iterates

[![Lean verification](https://github.com/Zamirk/eleven-fixed-points-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/eleven-fixed-points-lean/actions/workflows/verify.yml)

**If the composition has exactly 11 fixed points, its nth iterate has at least $11^n$ fixed points.** The proof covers every positive integer $n$.

[Research note · PDF](Eleven-fixed-points-and-their-iterates.pdf) · [Main theorems](Proofs/MainResult.lean) · [Proof guide](Proof.md) · [Earlier work](ATTRIBUTION.md) · [Lean audit](verification/lean.txt)

## The question

Take two continuous maps $f$ and $g$ of the closed unit interval into itself. Assume they commute and no point is fixed by both. Write $H=f\circ g=g\circ f$.

[Jeff Norden asks](https://mathoverflow.net/questions/200568) whether $H$ can have exactly eleven fixed points. The known Boyce and Huneke examples have thirteen. **Existence at eleven remains unresolved here.** This project proves necessary conditions for any such example.

![Lower bounds for the first six iterates, ranging from 11 to 1,771,561 on a logarithmic scale](figures/growth.svg)

The bound concerns points returning after $n$ steps. Their *least* period can divide $n$. For example, at least 121 points return after two steps. Removing the eleven fixed points leaves at least 110 points of least period two, giving at least **55 distinct two-cycles**.

## Why the count grows

The two functions permute the eleven fixed points in inverse orders. Lean checks the reduction from 66 possible orderings to [three families](Proof.md#the-three-cases) recorded by [Boyce in 1969, page 78](https://zengfk.com.cn/appendix_files/COMMUTING_FUNCTIONS_WITH_NO_COMMON_FIXED_POINT.pdf#page=2).

| Case | What any example would force | Proof |
|---|---|---|
| A and B | Infinitely many points of each **least period** $n\ge 2$ | [Five regions and a finite sum](Proofs/AllPeriods.lean) |
| C | Eleven consecutive intervals, each mapping across their union | [Covering intervals](Proofs/ElevenFold.lean) and [subdivision](Proofs/Subdivision.lean) |

In particular, if even one later iterate has only finitely many fixed points, [only C remains possible](Proofs/MainResult.lean#L61-L67).

Two more consequences hold for the original question.

- [Exactly twelve is impossible](Proofs/MainResult.lean#L27-L38). Eleven marked crossings would leave one point fixed by both functions.
- [An exterior two-cycle is compulsory at eleven](Proofs/MainResult.lean#L99-L110). There must be points $a<b$ with $H(a)=b$ and $H(b)=a$ such that **every** fixed point lies strictly between them. A fixed endpoint therefore forces at least thirteen fixed points if the set is finite.

## Reproduce the checks

Install the toolchain manager [Elan](https://github.com/leanprover/elan). In the repository root run

```bash
lake update
lake exe cache get $(sed -n 's/^import \(Mathlib.*\)/\1/p' Proofs/*.lean | sort -u)
lake env bash verify.sh
python3 graphs.py
```

Lean 4.33.1 and the Mathlib revision are pinned. The [verification script](verify.sh) builds 35 modules in a clean directory, checks the axioms of 29 named declarations and runs `leanchecker` on each module. [GitHub Actions](.github/workflows/verify.yml) repeats the checks and verifies the committed figures and checksums.

[The independent Python enumeration](graphs.py) reproduces the [66 words](figures/words.csv) and [60 local transitions](figures/transitions.csv). The proofs rely on Lean’s kernel and do not read either CSV.

## Authorship and scope

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)), with OpenAI Codex assistance in research, formalisation, computation and writing. [Source credits and modifications](ATTRIBUTION.md) include the upstream Lean work and an earlier submission proving the lower bound of eleven. This repository makes no claim to a first solution of that lower bound, historical priority or human peer review.

[Apache 2.0](LICENSE) · [Upstream notice](NOTICE) · [Citation](CITATION.cff)
