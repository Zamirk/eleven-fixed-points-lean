# A three-cycle test for thirteen fixed points

**Suppose two continuous maps of the unit interval commute and have no common fixed point. If they agree at an input $z$ with $f^3(z)=z$, then their composition has at least thirteen distinct fixed points.** The conclusion allows an infinite fixed set.

[Illustrated supplement](Agreement-orbits.pdf) · Samir Kahvedzic (Zamirk) · 12 December 2026

AI-assisted work with OpenAI Codex. [Lean statement and proof](Proofs/ThreeCycle.lean) · [Verification](verification/lean.txt) · [Diagram source](agreement_diagram.py)

A single witness suffices. The condition $f(z)=g(z)$ matters. The maps may travel through the same triple in opposite directions, in which case every point of the triple is fixed by their composition. Our hypothesis requires both maps to take the **same step**.

![Common orbits under the three possible orders](figures/agreement.svg)

## Setup

Write $J=[0,1]$, $H=f\circ g=g\circ f$, $X=\{t\in J:H(t)=t\}$ and $Z=\{t\in J:f(t)=g(t)\}$. If $z\in Z$, commutation gives $f(f(z))=g(f(z))$, so $f(Z)\subseteq Z$. Write $a_k=f^k(z)=g^k(z)$. Every second step is an application of $H$.

The [existing bound and size gap](Proofs/MainResult.lean#L27-L38) leave eleven as the only possible size below thirteen. We therefore study the case $X=\{x_1<\cdots<x_{11}\}$, where the maps permute the ranks in inverse orders. Write $I_j=(x_j,x_{j+1})$, $K=H([x_1,x_{11}])$. The three classes A, B and C are those of the [earlier classification](Proofs/Classification.lean).

## 1. Why starting far outside the fixed set cannot help

The following [entry theorem](Proofs/Capture.lean) is independent of the number of fixed points. Let $l=\min X$ and $r=\max X$. Suppose $f(l)\ne g(l)$ and $f(r)\ne g(r)$. Then some integer $N$, depending only on the two maps, satisfies

$$
\forall z\in Z\quad \exists\,0\le i\le N\quad l<f^i(z)<r.
$$

The conclusion also applies after restarting at any point in the orbit. To see it, put $S_0=Z\setminus(l,r)$ and $S_{n+1}=S_0\cap f(S_n)$. These are nested compact sets. If no uniform bound exists, every $S_n$ is nonempty. The intersection $T$ is then nonempty. For any $y\in T$, the nested compact sets $S_n\cap f^{-1}(\{y\})$ are nonempty. Thus every point of $T$ has a predecessor in $T$.

Let $a=\min T$, $d=\max T$. Choose $p,q\in T$ with $f(p)=a$ and $f(q)=d$. Both $p$ and $q$ are strictly outside $[l,r]$. Commutation makes $f(X)\subseteq X$. Continuity gives $H(u)>u$ for $u<l$ and $H(u)<u$ for $u>r$.

- **If $p<l$**, then $f(p)=a\le p$ and $f(l)\ge l$. Some $u\in[p,l]$ has $f(u)=p$. Hence $H(u)=g(p)=a\le u$, impossible even at $u=l$ since $a<l$. Therefore $p>r$.
- **If $q>r$**, apply the same reasoning on $[r,q]$, using $f(r)\le r$ and $f(q)=d\ge q$. Some $u$ there has $H(u)=g(q)=d\ge u$, also impossible. Therefore $q<l$.
- **The two remaining positions conflict.** The interval $[q,l]$ maps under $f$ across $p$, since $f(q)=d\ge p$ and $f(l)\le r<p$. At the point $u$ mapping to $p$, $H(u)=a\le q\le u$, again impossible.

Consequently $T$ cannot exist. This proof works for arbitrary closed fixed sets of the composition when the two endpoint inequalities hold.

## 2. Cases A and B have one eventual two-cycle

The earlier [shared-output result](Proofs/CoinTwo.lean) states that $f(Z\cap K)=\{x_4,x_8\}$ and both maps exchange these points. Neither endpoint $x_1,x_{11}$ can be in $Z$. Indeed, an agreement at a fixed point of $H$ returns to itself in two steps, so an endpoint in $Z$ would have to belong to the pair.

By the entry theorem every common orbit reaches the open span within a uniform time. Since $H$ fixes both endpoints, $[x_1,x_{11}]\subseteq K$. One step after entry the orbit is on the pair, where it stays. This proves [uniform capture](Proofs/RouteResult.lean) even for starts outside $K$.

## 3. Case C has two possible routes

Use the representative in which the images under $f$ have ranks $(3,4,7,8,11,10,9,6,5,2,1)$. Write $L=K\cap[0,x_1)$ and $R=K\cap(x_{11},1]$. None of the eleven ranks is an agreement point. The [range proof](Proofs/RouteRanges.lean) shows that $K$ is a closed interval with both $f(K)\subseteq K$ and $g(K)\subseteq K$. Once the orbit enters the span it stays in $K$.

| Location of an agreement point | Possible next location |
|---|---|
| $L$ | $L$ or $I_2$ |
| $I_2$ | $I_4$ or $I_5$ |
| $I_4$ | $I_8$ |
| $I_8$ | $I_5$ |
| $I_5$ | $R$ |
| $R$ | $L$ |

Every other open gap has a strict ordering of $f$ and $g$. Most arrows follow by intersecting the ranges of the maps with the possible locations of agreement. Excluding $I_8\to I_4$ takes an additional argument.

### The separating inequality

For every agreement point $a\in I_4$ and every $z\in[x_8,x_9]$, we have **$a<f(z)$**. Here is the [proof in Lean](Proofs/RouteOrder.lean).

Assume instead $f(z)\le a$. On $[a,x_5]$, $H(u)\ge u$, with $H(a)>a$. Since $f(a)\in I_8$ and $f(x_5)=x_{11}$, choose $y\in[a,x_5]$ with $f(y)=x_9$. This gives $H(y)=g(x_9)=x_7$.

If $g(y)\le z$, then $g(x_5)=x_9\ge z$ gives $w\in[y,x_5]$ with $g(w)=z$. We obtain $H(w)=f(z)\le a$, impossible. Thus $g(y)>z\ge x_8$. But $g(y)\le x_{10}$ on this interval, and $f\le x_6$ on $[x_8,x_{10}]$. Hence $H(y)\le x_6$, contradicting $H(y)=x_7$.

This separates the **whole image** of gap 8 under $f$ from every agreement point in gap 4. In particular, if $z$ itself is an agreement, then $f(z)$ is an agreement and cannot belong to gap 4.

### Why the routes repeat

Suppose the orbit is in $K$. Since $Z$ is compact and disjoint from $X$, the continuous function $|H(t)-t|$ has a positive minimum $\varepsilon$ on $Z$ whenever there is an agreement point. The signs of $H(t)-t$ alternate between successive gaps, starting negative in gap 1. Thus the only possible two-step decreases in the table start in gap 5 or in $R$. Either way the next two steps include $R\to L$.

Choose $N$ with $N\varepsilon>1$. Any block of $2N$ steps without such a crossing would increase the orbit by more than one, which is impossible on the unit interval. The entry theorem bounds the initial wait to reach $K$.

The [repeated crossing theorem](Proofs/CrossingOrbit.lean) gives a uniform bound on the waiting time between steps crossing all eleven ranks. In this orientation such a step must go from $R$ to $L$. From $L$ an orbit can leave only through gap 2. It must leave before the next crossing. Thus gap 2 starts one of the two segments in the diagram within a bounded time of any starting index. Swapping the maps leaves the orbit unchanged, and reflection reverses all positions. The [route theorem](Proofs/RouteWalk.lean) and [full alternative](Proofs/RouteResult.lean) cover these symmetries.

## 4. Why three steps force thirteen fixed points

Suppose $f^3(z)=z$ at an agreement point. Then $a_{k+3}=a_k$ for every $k$.

- In A or B the orbit eventually alternates between two distinct points, so equality after three steps fails.
- In C choose $k$ at the start of one of the displayed segments. The orbit starts in gap 2. After three steps it is in $L$ or in gap 5. Neither location is gap 2. Reflection preserves the contradiction.

Thus eleven is impossible under the stated hypothesis. The [final Lean theorem](Proofs/ThreeCycle.lean) supplies a set of thirteen distinct witnesses even when $X$ is infinite.

## Limits and checks

This argument does not force the existence of a three-cycle. A four-cycle still fits the short route. Neither the necessary routes nor any of the finite tests construct a continuous pair. The [question of equality](https://mathoverflow.net/questions/200568) remains open in this work.

[Build and replay](verify.sh) · [Axiom list](Audit.lean) · [Finite checks and diagram](agreement_diagram.py)

The diagram script reads the eight rank orders and checks the two routes in both orientations. It uses the interval bounds proved in Lean. In the graph the only three-step closed walk stays on the left. The strict inequality $H(t)>t$ there prevents such a walk from returning to its initial value.

## Sources and scope

[Boyce, 1969, p. 78](https://zengfk.com.cn/appendix_files/COMMUTING_FUNCTIONS_WITH_NO_COMMON_FIXED_POINT.pdf#page=2) records three orders. [Norden](https://mathoverflow.net/questions/200568) distinguishes the lower bound from equality. [McDowell’s survey](https://topology.nipissingu.ca/tp/reprints/v34/tp34025.pdf) discusses coincidence points. [Hammer’s preprint](https://hexagonmath.org/pdf/2611.00739v1) concerns common return exponents, which allow the maps to act differently. A common return alone does not give the equality of outputs used here.

The proof relies on the [existing project and its credited reductions](ATTRIBUTION.md) including work by @UlteriorAI and @asieke. The [lower-bound PR](https://github.com/lefttosolve2/open-math-agents/pull/261682) concerns at least eleven. This extension appears in a [personal pull request](https://github.com/Zamirk/eleven-fixed-points-lean/pull/1). It carries no platform credit. Historical priority and independent human review are unconfirmed.
