# How to read the proof

Start with [the statement of the growth theorem](Proofs/MainResult.lean#L74-L92). It produces a finite set of exactly $11^n$ distinct points fixed by $H^n$. Other points can also be fixed, and the full set may be infinite.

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

## Case C

Here $H$ attains values alternately above and below a common target on twelve ordered points. The resulting eleven intervals have disjoint interiors, and each covers their union. This is the precise meaning of a horseshoe in this repository.

![Schematic of eleven covering intervals. The lines show alternating inequalities, not a constructed solution.](figures/covering.svg)

[ElevenFold](Proofs/ElevenFold.lean) assembles the inequalities. [Subdivision](Proofs/Subdivision.lean) uses the intermediate value theorem to subdivide each crossing into eleven further crossings. A shared endpoint in the interior maps to or beyond the edge of the target, so it cannot be counted as a fixed point twice. No monotonicity on the intervals is required.

## Other consequences

[Shape](Proofs/Shape.lean) and [Mirror](Proofs/Mirror.lean) give the exterior two-cycle in all three cases. [Twelve](Proofs/Twelve.lean) handles twelve fixed points by observing that the complement of eleven invariant crossings would be a singleton, fixed by both maps. The short [two-cycle argument](Proofs/Transient.lean) for A and B also illustrates the mechanism behind the general proof.

See [the main file](Proofs/MainResult.lean) for the assembled statements and [the verification log](verification/lean.txt) for the axioms and kernel replay.
