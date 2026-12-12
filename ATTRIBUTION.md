# Prior work and source record

## The mathematical question

[Jeff Norden’s MathOverflow question 200568](https://mathoverflow.net/questions/200568) asks for the lower bound of eleven and discusses whether it can be attained. These are separate questions. This project studies the second through necessary conditions.

- [W. M. Boyce, *Commuting functions with no common fixed point*, Transactions of the American Mathematical Society 137 (1969), 77–92, especially page 78](https://zengfk.com.cn/appendix_files/COMMUTING_FUNCTIONS_WITH_NO_COMMON_FIXED_POINT.pdf#page=2) lists three unresolved patterns at eleven and describes earlier investigations by Baxter and Joichi. Boyce and J. P. Huneke independently constructed counterexamples to the common fixed point conjecture.
- The [corrected enumeration](https://oeis.org/A001181/a001181.jpg) and [accompanying discussion](https://oeis.org/A001181/a001181_1.jpg) provide historical context. The 1969 paper reports 22 classes at eleven. The corrected table and the computation here give 21.
- [Boyce’s 1981 paper in the Houston Journal of Mathematics](https://oeis.org/A001181/a001181_4.pdf) treats the crossing restrictions and the seven-point obstruction.
- [Luke Hammer, *Common periodic points of commuting interval maps*](https://hexagonmath.org/2611.00739v1) studies common periodicity and regularity restrictions. The present theorem counts the fixed points of iterates of the **composition**.

The capital letters A, B and C in the guide label the three possibilities in Boyce’s order. The chosen representatives can differ from his by inversion or reflection.

## Lean sources

[Left To Solve’s registry](https://github.com/lefttosolve2/open-math-agents) distributes Lean sources under Apache 2.0. Its [notice](NOTICE) is retained. The linked upstream files remain credited to their contributors.

| Contributor | Pinned upstream source | Adaptation here |
|---|---|---|
| Sudharsan Rajendiran | [Problem statement](https://github.com/lefttosolve2/open-math-agents/blob/6e26ee7673714c2f6db80b033cc8a2b07998d2fe/statements/mo-200568.lean) | [Problem](Proofs/Problem.lean) keeps the definition of the fixed set on the unit interval. |
| @UlteriorAI | [Reduction, PR 126548](https://github.com/UlteriorAI/open-math-agents/blob/c14c9925f2ccf608f28b7756eb393e8e9da4915f/reductions/mo-200568.R1.lean) | [Reduction](Proofs/Reduction.lean) and [Eleven](Proofs/Eleven.lean) reuse the classification below eleven. The small-pattern lemmas apply without a cap on additional contacts. |
| @xor2k | [Crossing theorem, PR 178764](https://github.com/xor2k/open-math-agents/blob/a64ba619bb3ec016d26bdce98e1b7509f565f76f/proofs/mo-200568.R1.H1.lean) | [Baxter](Proofs/Baxter.lean) uses targeted imports, an explicit distance rewrite and a renamed theorem. |
| @shalunov | [Five crossings, PR 269154](https://github.com/shalunov/open-math-agents/blob/2abf3594547ac017a2545b4f7992557cef0124ab/proofs/mo-200568.R1.H2.lean) | [Five](Proofs/Five.lean) removes an unused hypothesis. [Nine](Proofs/Nine.lean) adapts the method and localises the exterior assumptions. |
| @asieke | [Earlier lower-bound submission, PR 261682](https://github.com/asieke/open-math-agents/blob/2b96f0ec44851b0ed21f9ba49961407ba3054ea2/proofs/mo-200568.lean#L1332-L1448) | [Bands](Proofs/Bands.lean) adapts the interval-image representation, witnesses, strict bounds and the commutation argument. The [same submission already proves the lower bound](https://github.com/asieke/open-math-agents/blob/2b96f0ec44851b0ed21f9ba49961407ba3054ea2/proofs/mo-200568.lean#L3792-L3794). |

The nine-crossing argument here overlaps that earlier submission. It is included to make this development self-contained with respect to the registry. The contribution under study begins with the **consequences of equality**. The classification at eleven was previously reported by Boyce.

## Three crossings in each direction

[Reciprocal.lean](Proofs/Reciprocal.lean) uses the existing classification, displacement signs and subdivision lemmas in this repository. It allows two different intervals, either starting direction, and values beyond the target endpoints. The eight rank orders come from the three cases recorded by Boyce. The extra restriction on the two maps is a hypothesis. The argument does not resolve Norden’s existence question.

[Proposal 273911](https://github.com/lefttosolve2/open-math-agents/pull/273911) requests a separate listing for that question. It contains no proof submission. Its proposal text is offered under CC BY-SA 4.0. The Lean project retains its Apache 2.0 license.

## Simultaneous preimages

[The joint argument](Proofs/Joint.lean) uses the interval representation in [Bands](Proofs/Bands.lean) and the classification above. The three certificates prove one-sided range comparisons using that representation. [JointCount](Proofs/JointCount.lean) counts inputs where both images belong to the fixed set. These inputs can include points outside the fixed set. The thirteen-input theorem has no triple-crossing hypothesis.

The [original illustrated note](Eleven-fixed-points-and-their-iterates.pdf) describes the earlier revision through reciprocal crossings. The [supplement](Simultaneous-preimages.pdf) covers simultaneous preimages. The verification log below covers the combined development.

## Agreement orbits

The [illustrated supplement](Agreement-orbits.pdf) and [proof guide](Agreement-orbits.md) explain the three-cycle test. The [entry argument](Proofs/Capture.lean) treats arbitrary fixed sets with distinct outputs at the two extreme fixed points. The [orbit alternative](Proofs/RouteResult.lean) uses Boyce’s cases and the interval comparisons from this project. The [final theorem](Proofs/ThreeCycle.lean) assumes agreement at one point of a three-cycle.

[McDowell’s survey](https://topology.nipissingu.ca/tp/reprints/v34/tp34025.pdf) discusses coincidence points. The common returns studied by Hammer allow two maps to traverse a cycle in opposite directions. The three-cycle test here requires equality of their first steps.

## Research and verification

Samir Kahvedzic ([@Zamirk](https://github.com/Zamirk)) used OpenAI Codex for literature searches, proof exploration, formalisation, software, figures and exposition. Automated searches generated sequences of interval comparisons. The proofs use ordinary Lean terms and a kernel-checked finite enumeration. No solver output is trusted as an axiom.

Searches on 12 December 2026 covered the original question, the linked literature, related work on commuting interval maps and the registry’s submissions for MO 200568. I found no earlier proof of the specific conditional growth bound in those sources. The search cannot establish historical priority. This material has not undergone independent human peer review.

The [audit](Audit.lean) checks 109 declarations. The local finite transition inequality uses propositional extensionality alone. The recurrence uses propositional extensionality and quotient soundness. The other audited results use propositional extensionality, classical choice and quotient soundness. See the [complete build and replay record](verification/lean.txt).

This repository contains no claim of an eleven-point example, a proof of impossibility or an award from Left To Solve.
