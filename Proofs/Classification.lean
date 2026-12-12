import Eleven
import Components
import Mirror
import Exclude68
import Exclude1018
import Orders
import Orbit02
import Orbit09
import Orbit11
import Orbit12
import Orbit17

/-!
# Reduction to three classes and an exterior covering pair

The list below consists of three representatives, together with the
images obtained by exchanging the two maps and reflecting the interval.
In each surviving case the range comparisons give a covering pair.
-/

namespace ElevenCrossing

open Set

def survivors : List (List ℕ) :=
  [[5, 6, 7, 8, 9, 10, 11, 4, 1, 2, 3],
   [9, 10, 11, 8, 1, 2, 3, 4, 5, 6, 7],
   [7, 6, 5, 8, 11, 10, 9, 4, 1, 2, 3],
   [9, 10, 11, 8, 3, 2, 1, 4, 7, 6, 5],
   [3, 4, 7, 8, 11, 10, 9, 6, 5, 2, 1],
   [7, 6, 5, 8, 9, 4, 3, 10, 11, 2, 1],
   [11, 10, 1, 2, 9, 8, 3, 4, 7, 6, 5],
   [11, 10, 7, 6, 3, 2, 1, 4, 5, 8, 9]]

/-- The four orientations of Boyce's third word. -/
def thirdClass : List (List ℕ) :=
  [[3, 4, 7, 8, 11, 10, 9, 6, 5, 2, 1],
   [7, 6, 5, 8, 9, 4, 3, 10, 11, 2, 1],
   [11, 10, 1, 2, 9, 8, 3, 4, 7, 6, 5],
   [11, 10, 7, 6, 3, 2, 1, 4, 5, 8, 9]]

/-- In A and B the periodic witnesses lie in distinct components of each later fixed set.
Case C forces eleven covering intervals and the stronger two-target count. -/
def Constraint (f g : ℝ → ℝ) (w : List ℕ) : Prop :=
  (w ∈ thirdClass ∧ Horseshoe (f ∘ g) 11 ∧ Growth (f ∘ g)) ∨
    (w ∉ thirdClass ∧ Abundant (f ∘ g) ∧ SeparatedReturns (f ∘ g))

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private def Check (w : List ℕ) : Prop :=
  ∀ {f g x}, Config f g x → Thin f g x → Realizes f g x w →
    w ∈ survivors ∧ Outcome f g x ∧ Constraint f g w

private theorem check_BA567894321 : Check [11, 10, 5, 6, 7, 8, 9, 4, 3, 2, 1] := by
  intro f g x c _thin r
  have d := exclude20 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_56BA7894321 : Check [5, 6, 11, 10, 7, 8, 9, 4, 3, 2, 1] := by
  intro f g x c _thin r
  have d := exclude16 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_7658BA94321 : Check [7, 6, 5, 8, 11, 10, 9, 4, 3, 2, 1] := by
  intro f g x c _thin r
  have d := exclude18 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_5678BA94321 : Check [5, 6, 7, 8, 11, 10, 9, 4, 3, 2, 1] := by
  intro f g x c thin r
  have d := exclude12 c thin
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_98567AB4321 : Check [9, 8, 5, 6, 7, 10, 11, 4, 3, 2, 1] := by
  intro f g x c _thin r
  have d := exclude16 c.swap.reflect
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_56987AB4321 : Check [5, 6, 9, 8, 7, 10, 11, 4, 3, 2, 1] := by
  intro f g x c _thin r
  have d := exclude14 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_76589AB4321 : Check [7, 6, 5, 8, 9, 10, 11, 4, 3, 2, 1] := by
  intro f g x c thin r
  have d := exclude12 c.swap.reflect ((thin.swap c).reflect c.swap)
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_56789AB4321 : Check [5, 6, 7, 8, 9, 10, 11, 4, 3, 2, 1] := by
  intro f g x c _thin r
  have d := exclude10 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_34BA7896521 : Check [3, 4, 11, 10, 7, 8, 9, 6, 5, 2, 1] := by
  intro f g x c _thin r
  have d := exclude6 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_3478BA96521 : Check [3, 4, 7, 8, 11, 10, 9, 6, 5, 2, 1] := by
  intro f g x c thin r
  have d := bridge2 c thin
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  refine ⟨by decide, d.1, ?_⟩
  exact Or.inl ⟨by decide, d.2.1, d.2.2⟩

private theorem check_34987AB6521 : Check [3, 4, 9, 8, 7, 10, 11, 6, 5, 2, 1] := by
  intro f g x c _thin r
  have d := exclude3 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_34789AB6521 : Check [3, 4, 7, 8, 9, 10, 11, 6, 5, 2, 1] := by
  intro f g x c _thin r
  have d := exclude1 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_BA983456721 : Check [11, 10, 9, 8, 3, 4, 5, 6, 7, 2, 1] := by
  intro f g x c _thin r
  have d := exclude20 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_9AB83456721 : Check [9, 10, 11, 8, 3, 4, 5, 6, 7, 2, 1] := by
  intro f g x c _thin r
  have d := exclude19 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_34BA9856721 : Check [3, 4, 11, 10, 9, 8, 5, 6, 7, 2, 1] := by
  intro f g x c _thin r
  have d := exclude8 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_349AB856721 : Check [3, 4, 9, 10, 11, 8, 5, 6, 7, 2, 1] := by
  intro f g x c _thin r
  have d := exclude5 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_9856743AB21 : Check [9, 8, 5, 6, 7, 4, 3, 10, 11, 2, 1] := by
  intro f g x c _thin r
  have d := exclude6 c.swap.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_5698743AB21 : Check [5, 6, 9, 8, 7, 4, 3, 10, 11, 2, 1] := by
  intro f g x c _thin r
  have d := exclude3 c.swap.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_7658943AB21 : Check [7, 6, 5, 8, 9, 4, 3, 10, 11, 2, 1] := by
  intro f g x c thin r
  have d := bridge2 c.swap.reflect ((thin.swap c).reflect c.swap)
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  refine ⟨by decide, (d.1.unreflect c.swap).swap c.swap, ?_⟩
  exact Or.inl ⟨by decide, d.2.1.unreflect.swap c.swap, d.2.2.unreflect.swap c.swap⟩

private theorem check_5678943AB21 : Check [5, 6, 7, 8, 9, 4, 3, 10, 11, 2, 1] := by
  intro f g x c _thin r
  have d := exclude1 c.swap.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_9876345AB21 : Check [9, 8, 7, 6, 3, 4, 5, 10, 11, 2, 1] := by
  intro f g x c _thin r
  have d := exclude8 c.swap.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_7896345AB21 : Check [7, 8, 9, 6, 3, 4, 5, 10, 11, 2, 1] := by
  intro f g x c _thin r
  have d := exclude5 c.swap.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_3456789AB21 : Check [3, 4, 5, 6, 7, 8, 9, 10, 11, 2, 1] := by
  intro f g x c _thin r
  have d := exclude0 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_BA567894123 : Check [11, 10, 5, 6, 7, 8, 9, 4, 1, 2, 3] := by
  intro f g x c _thin r
  have d := exclude19 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_56BA7894123 : Check [5, 6, 11, 10, 7, 8, 9, 4, 1, 2, 3] := by
  intro f g x c _thin r
  have d := exclude15 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_7658BA94123 : Check [7, 6, 5, 8, 11, 10, 9, 4, 1, 2, 3] := by
  intro f g x c thin r
  have d := bridge17 c thin
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  refine ⟨by decide, d.1, ?_⟩
  obtain ⟨u,v,hv,z⟩ := d.2
  have inf := z.abundant c hv
  have apart := z.separated c hv
  exact Or.inr ⟨by decide, inf.swap c.swap, apart.swap c.swap⟩

private theorem check_5678BA94123 : Check [5, 6, 7, 8, 11, 10, 9, 4, 1, 2, 3] := by
  intro f g x c thin r
  have d := exclude11 c thin
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_98567AB4123 : Check [9, 8, 5, 6, 7, 10, 11, 4, 1, 2, 3] := by
  intro f g x c _thin r
  have d := exclude15 c.swap.reflect
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_56987AB4123 : Check [5, 6, 9, 8, 7, 10, 11, 4, 1, 2, 3] := by
  intro f g x c _thin r
  have d := exclude13 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_76589AB4123 : Check [7, 6, 5, 8, 9, 10, 11, 4, 1, 2, 3] := by
  intro f g x c thin r
  have d := exclude11 c.swap.reflect ((thin.swap c).reflect c.swap)
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_56789AB4123 : Check [5, 6, 7, 8, 9, 10, 11, 4, 1, 2, 3] := by
  intro f g x c thin r
  have d := bridge9 c thin
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  refine ⟨by decide, d.1, ?_⟩
  obtain ⟨u,v,hv,z⟩ := d.2
  have inf := z.abundant c hv
  have apart := z.separated c hv
  exact Or.inr ⟨by decide, inf.swap c.swap, apart.swap c.swap⟩

private theorem check_BA127896543 : Check [11, 10, 1, 2, 7, 8, 9, 6, 5, 4, 3] := by
  intro f g x c _thin r
  have d := exclude8 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_98127AB6543 : Check [9, 8, 1, 2, 7, 10, 11, 6, 5, 4, 3] := by
  intro f g x c _thin r
  have d := exclude7 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_BA981256743 : Check [11, 10, 9, 8, 1, 2, 5, 6, 7, 4, 3] := by
  intro f g x c _thin r
  have d := exclude16 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_9AB81256743 : Check [9, 10, 11, 8, 1, 2, 5, 6, 7, 4, 3] := by
  intro f g x c _thin r
  have d := exclude15 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_BA129856743 : Check [11, 10, 1, 2, 9, 8, 5, 6, 7, 4, 3] := by
  intro f g x c _thin r
  have d := exclude6 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_9876125AB43 : Check [9, 8, 7, 6, 1, 2, 5, 10, 11, 4, 3] := by
  intro f g x c _thin r
  have d := exclude7 c.swap.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_7896125AB43 : Check [7, 8, 9, 6, 1, 2, 5, 10, 11, 4, 3] := by
  intro f g x c thin r
  have d := exclude4 c.swap.reflect ((thin.swap c).reflect c.swap)
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2) (mirrorStep (i := 2) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1)
    (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2) (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2) (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1)
    (mirrorStep (i := 8) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2) (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1)
    (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1)
    (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1)
  exact d.elim

private theorem check_BA127896345 : Check [11, 10, 1, 2, 7, 8, 9, 6, 3, 4, 5] := by
  intro f g x c _thin r
  have d := exclude5 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_98127AB6345 : Check [9, 8, 1, 2, 7, 10, 11, 6, 3, 4, 5] := by
  intro f g x c thin r
  have d := exclude4 c.swap (thin.swap c)
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_BA983214765 : Check [11, 10, 9, 8, 3, 2, 1, 4, 7, 6, 5] := by
  intro f g x c _thin r
  have d := exclude18 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_9AB83214765 : Check [9, 10, 11, 8, 3, 2, 1, 4, 7, 6, 5] := by
  intro f g x c thin r
  have d := bridge17 c.swap (thin.swap c)
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  refine ⟨by decide, d.1.swap c.swap, ?_⟩
  obtain ⟨u,v,hv,z⟩ := d.2
  have inf := z.abundant c.swap hv
  have apart := z.separated c.swap hv
  exact Or.inr ⟨by decide, inf, apart⟩

private theorem check_BA981234765 : Check [11, 10, 9, 8, 1, 2, 3, 4, 7, 6, 5] := by
  intro f g x c thin r
  have d := exclude12 c.swap (thin.swap c)
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_9AB81234765 : Check [9, 10, 11, 8, 1, 2, 3, 4, 7, 6, 5] := by
  intro f g x c thin r
  have d := exclude11 c.swap (thin.swap c)
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_BA129834765 : Check [11, 10, 1, 2, 9, 8, 3, 4, 7, 6, 5] := by
  intro f g x c thin r
  have d := bridge2 c.swap (thin.swap c)
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  refine ⟨by decide, d.1.swap c.swap, ?_⟩
  exact Or.inl ⟨by decide, d.2.1.swap c.swap, d.2.2.swap c.swap⟩

private theorem check_BA983452167 : Check [11, 10, 9, 8, 3, 4, 5, 2, 1, 6, 7] := by
  intro f g x c _thin r
  have d := exclude16 c.reflect
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_9AB83452167 : Check [9, 10, 11, 8, 3, 4, 5, 2, 1, 6, 7] := by
  intro f g x c _thin r
  have d := exclude15 c.reflect
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_34BA9852167 : Check [3, 4, 11, 10, 9, 8, 5, 2, 1, 6, 7] := by
  intro f g x c _thin r
  have d := exclude7 c
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_349AB852167 : Check [3, 4, 9, 10, 11, 8, 5, 2, 1, 6, 7] := by
  intro f g x c thin r
  have d := exclude4 c thin
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2
  exact d.elim

private theorem check_BA981254367 : Check [11, 10, 9, 8, 1, 2, 5, 4, 3, 6, 7] := by
  intro f g x c _thin r
  have d := exclude14 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_9AB81254367 : Check [9, 10, 11, 8, 1, 2, 5, 4, 3, 6, 7] := by
  intro f g x c _thin r
  have d := exclude13 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_BA129854367 : Check [11, 10, 1, 2, 9, 8, 5, 4, 3, 6, 7] := by
  intro f g x c _thin r
  have d := exclude3 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_BA983214567 : Check [11, 10, 9, 8, 3, 2, 1, 4, 5, 6, 7] := by
  intro f g x c thin r
  have d := exclude12 c.reflect (thin.reflect c)
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_9AB83214567 : Check [9, 10, 11, 8, 3, 2, 1, 4, 5, 6, 7] := by
  intro f g x c thin r
  have d := exclude11 c.reflect (thin.reflect c)
    (mirrorStep (i := 1) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_BA981234567 : Check [11, 10, 9, 8, 1, 2, 3, 4, 5, 6, 7] := by
  intro f g x c _thin r
  have d := exclude10 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_9AB81234567 : Check [9, 10, 11, 8, 1, 2, 3, 4, 5, 6, 7] := by
  intro f g x c thin r
  have d := bridge9 c.swap (thin.swap c)
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  refine ⟨by decide, d.1.swap c.swap, ?_⟩
  obtain ⟨u,v,hv,z⟩ := d.2
  have inf := z.abundant c.swap hv
  have apart := z.separated c.swap hv
  exact Or.inr ⟨by decide, inf, apart⟩

private theorem check_BA129834567 : Check [11, 10, 1, 2, 9, 8, 3, 4, 5, 6, 7] := by
  intro f g x c _thin r
  have d := exclude1 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

private theorem check_BA567432189 : Check [11, 10, 5, 6, 7, 4, 3, 2, 1, 8, 9] := by
  intro f g x c _thin r
  have d := exclude8 c.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_56BA7432189 : Check [5, 6, 11, 10, 7, 4, 3, 2, 1, 8, 9] := by
  intro f g x c _thin r
  have d := exclude7 c.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_BA763452189 : Check [11, 10, 7, 6, 3, 4, 5, 2, 1, 8, 9] := by
  intro f g x c _thin r
  have d := exclude6 c.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_BA567412389 : Check [11, 10, 5, 6, 7, 4, 1, 2, 3, 8, 9] := by
  intro f g x c _thin r
  have d := exclude5 c.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_56BA7412389 : Check [5, 6, 11, 10, 7, 4, 1, 2, 3, 8, 9] := by
  intro f g x c thin r
  have d := exclude4 c.reflect (thin.reflect c)
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_BA761254389 : Check [11, 10, 7, 6, 1, 2, 5, 4, 3, 8, 9] := by
  intro f g x c _thin r
  have d := exclude3 c.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_BA763214589 : Check [11, 10, 7, 6, 3, 2, 1, 4, 5, 8, 9] := by
  intro f g x c thin r
  have d := bridge2 c.reflect (thin.reflect c)
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  refine ⟨by decide, (d.1.unreflect c), ?_⟩
  exact Or.inl ⟨by decide, d.2.1.unreflect, d.2.2.unreflect⟩

private theorem check_BA761234589 : Check [11, 10, 7, 6, 1, 2, 3, 4, 5, 8, 9] := by
  intro f g x c _thin r
  have d := exclude1 c.reflect
    (mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1) (mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2)
    (mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1) (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2)
    (mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1) (mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1) (mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2)
    (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1) (mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1) (mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2)
    (mirrorStep (i := 7) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1) (mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2)
    (mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1) (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2)
    (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1) (mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1) (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2)
    (mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1) (mirrorStep (i := 11) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2)
  exact d.elim

private theorem check_BA123456789 : Check [11, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by
  intro f g x c _thin r
  have d := exclude0 c.swap
    (r 1 (by decide) (by decide)).2 (r 1 (by decide) (by decide)).1
    (r 2 (by decide) (by decide)).2 (r 2 (by decide) (by decide)).1
    (r 3 (by decide) (by decide)).2 (r 3 (by decide) (by decide)).1
    (r 4 (by decide) (by decide)).2 (r 4 (by decide) (by decide)).1
    (r 5 (by decide) (by decide)).2 (r 5 (by decide) (by decide)).1
    (r 6 (by decide) (by decide)).2 (r 6 (by decide) (by decide)).1
    (r 7 (by decide) (by decide)).2 (r 7 (by decide) (by decide)).1
    (r 8 (by decide) (by decide)).2 (r 8 (by decide) (by decide)).1
    (r 9 (by decide) (by decide)).2 (r 9 (by decide) (by decide)).1
    (r 10 (by decide) (by decide)).2 (r 10 (by decide) (by decide)).1
    (r 11 (by decide) (by decide)).2 (r 11 (by decide) (by decide)).1
  exact d.elim

/-- Exhaustion of the entire list, including reflected and inverse words. -/
theorem classify11 {f g x w} (c : Config f g x) (thin : Thin f g x)
    (r : Realizes f g x w) (hw : w ∈ candidates11) :
    w ∈ survivors ∧ Outcome f g x ∧ Constraint f g w := by
  simp only [candidates11, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_BA567894321 c thin r
  · exact check_56BA7894321 c thin r
  · exact check_7658BA94321 c thin r
  · exact check_5678BA94321 c thin r
  · exact check_98567AB4321 c thin r
  · exact check_56987AB4321 c thin r
  · exact check_76589AB4321 c thin r
  · exact check_56789AB4321 c thin r
  · exact check_34BA7896521 c thin r
  · exact check_3478BA96521 c thin r
  · exact check_34987AB6521 c thin r
  · exact check_34789AB6521 c thin r
  · exact check_BA983456721 c thin r
  · exact check_9AB83456721 c thin r
  · exact check_34BA9856721 c thin r
  · exact check_349AB856721 c thin r
  · exact check_9856743AB21 c thin r
  · exact check_5698743AB21 c thin r
  · exact check_7658943AB21 c thin r
  · exact check_5678943AB21 c thin r
  · exact check_9876345AB21 c thin r
  · exact check_7896345AB21 c thin r
  · exact check_3456789AB21 c thin r
  · exact check_BA567894123 c thin r
  · exact check_56BA7894123 c thin r
  · exact check_7658BA94123 c thin r
  · exact check_5678BA94123 c thin r
  · exact check_98567AB4123 c thin r
  · exact check_56987AB4123 c thin r
  · exact check_76589AB4123 c thin r
  · exact check_56789AB4123 c thin r
  · exact check_BA127896543 c thin r
  · exact check_98127AB6543 c thin r
  · exact check_BA981256743 c thin r
  · exact check_9AB81256743 c thin r
  · exact check_BA129856743 c thin r
  · exact check_9876125AB43 c thin r
  · exact check_7896125AB43 c thin r
  · exact check_BA127896345 c thin r
  · exact check_98127AB6345 c thin r
  · exact check_BA983214765 c thin r
  · exact check_9AB83214765 c thin r
  · exact check_BA981234765 c thin r
  · exact check_9AB81234765 c thin r
  · exact check_BA129834765 c thin r
  · exact check_BA983452167 c thin r
  · exact check_9AB83452167 c thin r
  · exact check_34BA9852167 c thin r
  · exact check_349AB852167 c thin r
  · exact check_BA981254367 c thin r
  · exact check_9AB81254367 c thin r
  · exact check_BA129854367 c thin r
  · exact check_BA983214567 c thin r
  · exact check_9AB83214567 c thin r
  · exact check_BA981234567 c thin r
  · exact check_9AB81234567 c thin r
  · exact check_BA129834567 c thin r
  · exact check_BA567432189 c thin r
  · exact check_56BA7432189 c thin r
  · exact check_BA763452189 c thin r
  · exact check_BA567412389 c thin r
  · exact check_56BA7412389 c thin r
  · exact check_BA761254389 c thin r
  · exact check_BA763214589 c thin r
  · exact check_BA761234589 c thin r
  · exact check_BA123456789 c thin r

end ElevenCrossing
