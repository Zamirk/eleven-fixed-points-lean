import Reciprocal

/-! Agreement points, their common orbit, and the eight possible rank orders. -/
open Set OMA.S_mo_200568
namespace ElevenCrossing.Coincidence
variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {z : ℝ} {w : List ℕ}

/-- The two maps agree at this input. -/
def meet (f g : ℝ → ℝ) : Set ℝ := {z | z ∈ J ∧ f z = g z}

/-- No coincidence among the fixed points of the composition. -/
def Apart (f g : ℝ → ℝ) : Prop :=
  ∀ z ∈ fixComp f g, f z ≠ g z

theorem next (c : Config f g x) (h : a ∈ meet f g) : f a ∈ meet f g := by
  exact ⟨c.mf h.1, (congrArg f h.2).trans (c.comm a h.1)⟩

theorem apartThird (c : Config f g x) (all : Reciprocal.Exhausts f g x)
    (r : Realizes f g x w) (h : w ∈ thirdClass) : Apart f g := by
  intro z hz eq
  obtain ⟨i,lo,hi,rfl⟩ := all _ hz.1 hz.2
  have mismatch : w.getD (i-1) 0 ≠ w.idxOf i + 1 := by
    simp only [thirdClass,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> interval_cases i <;> decide
  exact mismatch (c.xs.injective (((r _ lo hi).1.symm.trans eq).trans (r _ lo hi).2))

theorem Apart.swap (c : Config f g x) (h : Apart f g) : Apart g f := by
  intro z hz eq
  exact h z ⟨hz.1,(c.comm z hz.1).trans hz.2⟩ eq.symm

private theorem turn {z : ℝ} (hz : z ∈ J) : 1 - z ∈ J :=
  ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩

theorem Apart.reverse (h : Apart f g) : Apart (reflMap f) (reflMap g) := by
  rintro z ⟨hz,he⟩ eq
  simp only [reflMap,sub_sub_cancel] at he eq
  exact h _ ⟨turn hz, by linarith⟩ (by linarith)

theorem covers (c : Config f g x) :
    Icc (x 1) (x 11) ⊆ (f ∘ g) '' Icc (x 1) (x 11) := by
  have sub : Icc (x 1) (x 11) ⊆ J :=
    Icc_subset_Icc (c.unit 1 (by decide) (by decide)).1 (c.unit 11 (by decide) (by decide)).2
  have h := intermediate_value_Icc (c.xs (show 1 < 11 by decide)).le
    ((c.cf.comp c.cg c.mg).mono sub)
  rw [Function.comp_apply,Function.comp_apply,c.marks 1 (by decide) (by decide),
    c.marks 11 (by decide) (by decide)] at h
  exact h

theorem orbit_meet (c : Config f g x) (hz : z ∈ meet f g) (n : ℕ) :
    f^[n] z ∈ meet f g := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact next c ih

theorem iter_same (c : Config f g x) (hz : z ∈ meet f g) (n : ℕ) :
    g^[n] z = f^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact (orbit_meet c hz n).2.symm

theorem mirrored_iterate (f : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    (reflMap f)^[n] (1-z) = 1 - f^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [reflMap,sub_sub_cancel]

end ElevenCrossing.Coincidence
