# How to read the proof

Start with [the statement of the growth theorem](Proofs/MainResult.lean#L94-L109). It produces a finite set of exactly $c_n$ distinct points fixed by $H^n$, with $c_1=11$, $c_2=133$ and $c_{n+2}=11c_{n+1}+6c_n$. Other points can also be fixed, and the full set may be infinite.

## The three cases

List the fixed points of $H$ in increasing order as $x_1,\ldots,x_{11}$. The maps act on them as inverse permutations. In a word, the entry at position $i$ is the rank of $f(x_i)$. A and B inside a word mean 10 and 11. The names of the cases follow the order of the three patterns in [Boyce’s paper, page 78](https://zengfk.com.cn/appendix_files/COMMUTING_FUNCTIONS_WITH_NO_COMMON_FIXED_POINT.pdf#page=2).

| Case | Representative | Number of orientations | Certificate |
|---|---|---:|---|
| A | `56789AB4123` | 2 | [Orbit09](Proofs/Orbit09.lean) |
| B | `7658BA94123` | 2 | [Orbit17](Proofs/Orbit17.lean) |
| C | `3478BA96521` | 4 | [Orbit02](Proofs/Orbit02.lean) |

![Permutation plots for all 21 classes, highlighting cases A, B and C](figures/classes.svg)

A permutation and its inverse differ by exchanging the factors. Reversing the interval also reverses the order of the ranks. [Mirror](Proofs/Mirror.lean) proves the symmetry step. The [full list](figures/words.csv) assigns a zero-based index to each class by the lexicographic order of its smallest word. The class numbers in the filenames use this index.

### Why these three are the remaining candidates

1. [Baxter](Proofs/Baxter.lean) extracts the ordered crossings of the diagonal by $H$. Their number is odd, and the permutation preserves parity. A fixed rank would be a common fixed point.
2. [Reduction](Proofs/Reduction.lean), [Five](Proofs/Five.lean) and [Nine](Proofs/Nine.lean) rule out fewer than eleven crossings. These steps build on [earlier work](ATTRIBUTION.md).
3. [Eleven](Proofs/Eleven.lean) proves that the eleven fixed points are all crossings. It enumerates the words satisfying the necessary order constraints. In particular, whenever $p(j)$ lies strictly between $p(i)$ and $p(i+1)$, we must have $j<i$ on odd gaps and $j>i+1$ on even gaps.
4. [Orders](Proofs/Orders.lean) gives twelve exclusions. The remaining exclusions are in [Orbit11](Proofs/Orbit11.lean), [Orbit12](Proofs/Orbit12.lean), [Exclude68](Proofs/Exclude68.lean) and [Exclude1018](Proofs/Exclude1018.lean). [Classification](Proofs/Classification.lean) applies the 21 certificates to all 66 words.

A surviving class satisfies the tests used here. That leaves open whether any continuous pair realises it.

## Reading an interval certificate

For $I_i=[x_i,x_{i+1}]$, the names `f4` and `F4` denote the minimum and maximum of $f$ on $I_4$. The same notation applies to $g$ and $H$. Each [frame](Proofs/Bands.lean) records the three ranges and the equalities $f(g(I))=H(I)=g(f(I))$. Bounds propagate by comparing an attained value with the possible values on another interval.

For example, in case A, $g(x_4)=x_8$ and $g(x_5)=x_1$. Thus $g(I_4)$ contains $x_7$, where $f(x_7)=x_{11}$. Hence $\max H(I_4)\ge x_{11}$. The two exterior intervals are $[u,x_1]$ and $[x_{11},v]$, where $u=\min H(I_7)$ and $v=\max H(I_4)$.

The longer certificates contain generated sequences of explicitly typed inequalities. Every inequality cites a prior one or a proved interval lemma. The original search and the numerical values of the fixed points are unnecessary for checking them.

## Cases A and B

Both generators preserve $[u,v]$. Use the four cuts $x_1,x_4,x_8,x_{11}$ and number the five regions 0 through 4 from left to right. Points of least period above one avoid all cuts.

![Two five-by-five tables of the regions allowed for f and g](figures/regions.svg)

Let $i,j,k,l$ be the regions of $t,f(t),H(t),f(H(t))$. Define $P(i)=1$ if $i\ge 3$, and zero otherwise. Define $W(i,k)$ by these three rules.

- Use $-1$ if $i=0$ and $k\ge2$.
- Use $1$ if $i=4$ and $k\le2$.
- Use zero otherwise.

[Zones](Proofs/Zones.lean) proves that every allowed move satisfies

$$
W(i,k)+P(k)\le W(j,l)+P(i).
$$

Four of the [60 allowed transitions](figures/transitions.csv) make this strict. [Itinerary](Proofs/Itinerary.lean) forces the strict transition $(2,4,2,2)$ for every prescribed least period $n\ge2$. The point starts in $I_4$, visits $I_7$ once, and spends the remaining steps in $I_4$.

Suppose that the set of points of this least period in $[u,v]$ is finite. Both $H$ and $f$ permute it. Summing the inequality over the set cancels the $P$ terms by $H$ and the $W$ terms by $f$. One strict term makes equality impossible. See [Potential](Proofs/Potential.lean) for the finite sum and [AllPeriods](Proofs/AllPeriods.lean) for its application.

### Why the points lie in separate components

An interval of fixed points could account for infinitely many returns in a single connected component. [Components](Proofs/Components.lean) proves a stronger statement. From the point $t$ in the strict transition we get $t,f(t),f^2(t),\ldots$. Every one of these has least period $n$ under $H$. Between any two is a point that fails to return after $n$ steps.

![A point that does not return separates each pair of selected periodic points](figures/separated.svg)

Here is the argument. Write $E=\operatorname{Fix}(H^n)$. Sum $W$ around one $H$-orbit to get a score $S$. The penalty terms cancel around the orbit, so $S(f(s))\ge S(s)$. At $s=t$ the inequality is strict. Thus $S(f^k(t))>S(t)$ whenever $k>0$.

An interval in $E$ containing $t$ cannot reach a marked point. If it did, it would include $x_4$ or $x_5$. Since $H(t)\ge x_7$, some point below $x_6$ in the interval would map to $x_6$ and remain there. No image of the interval under any iterate of $H$ can reach a marked point either, since a periodic point that ever hits a fixed point is itself fixed.

So both endpoints of any such interval follow the same regions under $H$ and have equal scores. This excludes an interval from $t$ to $f^k(t)$ inside $E$. On $E$, the continuous map $H^{n-1}\circ g$ inverts $f$. Applying it $i$ times rules out an interval joining $f^i(t)$ and $f^j(t)$ for $i<j$. These are the [explicit witnesses](Proofs/Components.lean#L15-L21) used in the [component alternative](Proofs/MainResult.lean#L144-L153).

## Case C

Here $H$ attains values alternately above and below a common target on twelve ordered points. The resulting eleven intervals have disjoint interiors, and each covers their union. This is the precise meaning of a horseshoe in this repository.

![Schematic of eleven covering intervals. The lines show alternating inequalities, not a constructed solution.](figures/covering.svg)

[ElevenFold](Proofs/ElevenFold.lean) assembles the inequalities. [Subdivision](Proofs/Subdivision.lean) uses the intermediate value theorem to subdivide each crossing into eleven further crossings. A shared endpoint in the interior maps to or beyond the edge of the target, so it cannot be counted as a fixed point twice. No monotonicity on the intervals is required.

### Why six branches allow a detour

Denote the twelve turning witnesses by $t_0,\ldots,t_{11}$. Put $m=\min H(I_1)$, $L=[u,x_1]$ and $R=[x_{11},v]$. [Orbit02](Proofs/Orbit02.lean) gives $f(R)\subseteq[m,x_2]$ and $\min H(R)\le u$. Choose $y\in f(R)$ with $g(y)\le u$. Since $\min g(I_1)>x_1>u$, we have $m\le y<x_1$.

Now $g(x_1)=x_{11}$, so $g([y,x_1])$ covers $L$. Since $\min f(L)\le u$, some $q\in[y,x_1]$ has $H(q)\le u$. The strict inequality $\min H(L)>u$ forces $q<u$. This is the [additional crossing](Proofs/Additional.lean) on $[q,t_0]$.

Every ordinary branch crosses $[u,v]$. Six of the eleven cross $[m,v]$, since the three dips at $t_1,t_5,t_9$ reach at most $m$. That wider target includes the extra interval.

### Counting the returns

A crossing of the narrow target yields five narrow and six wide crossings at the next step. A wide one yields six of each. Let $a_k,b_k$ count the guaranteed returns with $k$ steps remaining from a narrow or wide crossing. [TwoTargets](Proofs/TwoTargets.lean) proves the subdivision rule

$$
(a_{k+1},b_{k+1})=(5a_k+6b_k,6a_k+6b_k).
$$

1. For initial points in $[t_0,t_{11}]$, either final target covers the source. Start with $(a_0,b_0)=(1,1)$. The ordinary branches give $a_n$ returns.
2. For initial points in $[q,t_0]$, count only final crossings of the wide target. Start with $(0,1)$. The first step crosses the narrow target, giving $a_{n-1}$ returns under this second initial condition. A counted point at the right endpoint would require $t_0=v$, which is impossible since $t_0<t_{11}\le v$.

Adding the two counts gives $11+0=11$ and $127+6=133$ for the first two iterates. Both follow the same recurrence because $a_{k+2}=61a_k+66b_k=11a_{k+1}+6a_k$.

## Three crossings in each direction

The [reciprocal crossing theorem](Proofs/Reciprocal.lean#L214-L265) gives a way to reject a proposed construction before computing the whole fixed set.

Let $X=[X_0,X_3]$ and $Y=[Y_0,Y_3]$, with $X_0<X_1<X_2<X_3$ and $Y_0<Y_1<Y_2<Y_3$. A low value of $f$ is at most $Y_0$. A high value is at least $Y_3$. The four values $f(X_i)$ must alternate low and high, in either order. The same condition applies to $g(Y_i)$ relative to $X$. Neither interval has to be the whole domain. For example, the ordered values $0,1,0,1$ for $f$ and $1,0,1,0$ for $g$ give a special case with $X=Y=[0,1]$. The two interior positions for each map may differ.

### Where nine witnesses can lie

On each of the three pieces of $Y$, choose four ordered points at which $g$ attains the four $X_i$ in forward or reverse order. The intermediate value theorem allows these choices even if an endpoint value overshoots. At the four points, $H$ alternates from one side of $Y$ to the other. The displacement $H(t)-t$ has a zero in each of the three intervening intervals. A selected endpoint can be a zero only at $Y_0$ or $Y_3$. This prevents any overlap at the two internal cuts. See [the counting lemma](Proofs/Reciprocal.lean#L54-L99).

If there were fewer than thirteen fixed points, the [size gap](Proofs/MainResult.lean#L27-L38) would give exactly eleven. Three witnesses occur before $Y_1$ and six after it. Six occur before $Y_2$ and three after it. This places the cuts as follows.

$$Y_0\le x_3<Y_1<x_6<Y_2<x_9\le Y_3.$$

Commutation gives the same inequalities for $X$ by exchanging the factors.

### Two gaps suffice

Let $F_i$ be the closed interval between $f(x_i)$ and $f(x_{i+1})$. For every $t\in F_i$, some $s\in[x_i,x_{i+1}]$ satisfies $f(s)=t$, so $g(t)=H(s)$. The displacement sign in each gap gives the two [restrictions](Proofs/Reciprocal.lean#L149-L162)

$$t\in F_4\implies g(t)\ge x_4,\qquad t\in F_7\implies g(t)\le x_8.$$

**One map starts high.** Exchange factors if necessary so that $g$ starts high. Then $g(Y_1)\le x_3$ and $g(Y_2)\ge x_9$. Each of the eight rows has either $[x_3,x_6]\subseteq F_4$ or $[x_6,x_9]\subseteq F_7$. The first contradicts the restriction at $Y_1$, the second at $Y_2$.

**Both maps start low.** Now $g(Y_1)\ge x_9$ and $g(Y_2)\le x_3$. Each row, possibly after exchanging factors, satisfies one of two tests.

1. If $[x_6,x_9]\subseteq F_4$, then $Y_2\in F_4$, a contradiction.
2. Otherwise $[x_4,x_6]\subseteq F_7$ and $g(x_1)>x_3$. If $Y_0\le x_1$, continuity gives $s\in[Y_0,x_1)$ with $g(s)=X_0$. Then $H(s)=f(X_0)\le Y_0\le s$. This is impossible to the left of the first fixed point. Thus $Y_0>x_1$, forcing the first three witnesses in $Y$ to have ranks at least two, three and four. This puts $Y_1$ in $F_7$, a contradiction.

For example, the representative of A sends ranks 7 and 8 to 11 and 4, while its inverse sends rank 1 to 9. This gives the second test immediately. Lean [checks the alternatives](Proofs/Reciprocal.lean#L202-L210) for all eight rows. The [Python check](graphs.py) searches all ten gaps in each of the 32 combinations of row and starting directions.

The result gives thirteen distinct witnesses even if the whole fixed set is infinite. We have no proof that an arbitrary pair must exhibit the required crossings.

## Simultaneous preimages

Let $X=\operatorname{Fix}(H)$ and let $Y$ consist of all $t\in[0,1]$ for which $f(t),g(t)\in X$. The [counting theorem](Proofs/JointCount.lean#L92) produces thirteen distinct elements of $Y$ even if $X$ is infinite.

Commutation gives $X\subseteq Y$. For $t\in Y$, put $s=H(t)$. Then

$$
f(s)=H(f(t))=f(t),\qquad g(s)=H(g(t))=g(t),\qquad H(s)=H(t)=s.
$$

Thus every input in $Y$ has the two outputs of **one and the same** point of $X$. Conversely, any input sharing both outputs of a point in $X$ belongs to $Y$. See [decomposition](Proofs/JointConsequences.lean#L15). If the pair of outputs determines its input uniquely on $Y$, then $Y=X$, so [at least thirteen points are fixed](Proofs/JointConsequences.lean#L62).

The [size gap](Proofs/MainResult.lean#L27-L38) leaves only the case of eleven fixed points to consider. Write them as $x_1<\cdots<x_{11}$ and put $I_j=[x_j,x_{j+1}]$.

### Why the two outputs repeat together

Choose an even rank $e$ and set $d=x_e$. On $I_{e-1}$ the composition satisfies $H(s)\le s$, and on $I_e$ it satisfies $H(s)\ge s$. On either of these reference intervals $I$, the only point sent to $d$ is $d$ itself.

For a different interval $K=I_j$, choose one sign for each map $p\in\{f,g\}$.

| Sign | Range comparison | Signed difference $D_p(t)$ |
|---|---|---|
| $+$ | $\max_K p\le\max_I p$ | $p(t)-p(d)$ |
| $-$ | $\min_I p\le\min_K p$ | $p(d)-p(t)$ |

In either row, if $t\in K$ and $D_p(t)\ge0$, then $p(t)$ lies between $p(d)$ and an extreme value of $p$ on $I$. Continuity gives $p(t)\in p(I)$.

Now suppose $L(t)=\min(D_f(t),D_g(t))$ has opposite strict signs at the two ends of $K$. At an interior zero both differences are nonnegative and at least one vanishes. The vanishing difference and commutation give $H(t)=H(d)=d$.

For each map $p$, choose $s_p\in I$ with $p(s_p)=p(t)$. Applying the other map gives $H(s_p)=H(t)=d$. Uniqueness forces both $s_f$ and $s_g$ to be $d$. This proves [the simultaneous equality](Proofs/Joint.lean#L37) at a single input in the open gap.

### The interval checks

The rows use the [three representatives](#the-three-cases). The last column gives the endpoint where $L$ is positive. At the other endpoint it is negative.

| Case | Gap $j$ | Repeated rank $e$ | Reference $I$ | Sign for $f$ | Sign for $g$ | Positive at |
|---|---:|---:|---|:---:|:---:|---|
| [A](Proofs/Joint9.lean) | 4 | 6 | $I_5$ | − | − | $x_5$ |
| A | 7 | 6 | $I_6$ | + | + | $x_7$ |
| [B](Proofs/Joint17.lean) | 3 | 2 | $I_2$ | − | + | $x_3$ |
| B | 8 | 10 | $I_9$ | − | + | $x_9$ |
| [C](Proofs/Joint2.lean) | 2 | 8 | $I_7$ | + | − | $x_3$ |
| C | 4 | 6 | $I_5$ | + | + | $x_5$ |
| C | 7 | 4 | $I_4$ | + | + | $x_7$ |
| C | 9 | 2 | $I_2$ | + | − | $x_9$ |

In the first row the output ranks at $x_6$ are $(10,2)$. At $x_5$ they are $(9,1)$, so both signed differences are positive. At $x_4$ they are $(8,8)$, so the second difference is negative. The two comparisons of minima require more than the endpoint ranks. Look for `d511` and `d512` in [Joint9](Proofs/Joint9.lean).

Exchanging the maps preserves the repeated rank. Reversing the interval sends $(j,e)$ to $(11-j,12-e)$. [JointCases](Proofs/JointCases.lean#L93) checks all eight orientations. The [diagram script](joint_diagram.py) independently computes the endpoint signs from the rank orders and prints the table. Lean establishes the range comparisons.

Every row of the [diagram](figures/joint.svg) gives [two extra inputs](Proofs/JointCount.lean#L49) on opposite sides of $x_6$. All the gaps are open and contain no fixed point. If some $H^n$ with $n\ge2$ has finitely many fixed points, the earlier classification forces C. Its four disjoint gaps give [fifteen inputs in total](Proofs/JointConsequences.lean#L34). This leaves open whether any of the patterns can occur.

## Other consequences

[Shape](Proofs/Shape.lean) and [Mirror](Proofs/Mirror.lean) give the exterior two-cycle in all three cases. [Twelve](Proofs/Twelve.lean) handles twelve fixed points by observing that the complement of eleven invariant crossings would be a singleton, fixed by both maps. The short [two-cycle argument](Proofs/Transient.lean) for A and B also illustrates the mechanism behind the general proof.

See [the main file](Proofs/MainResult.lean) for the assembled statements and [the verification log](verification/lean.txt) for the axioms and kernel replay.
