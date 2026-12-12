import Base

/-!
# Interval images between successive landmarks

Write Aᵢ for the ith landmark gap. The maps f and g take each gap onto an
interval. The same product image can be obtained by applying either map
to the other map's image. The displacement sign confines the image of
a gap when the other map would return a landmark on the wrong side.
-/

namespace ElevenCrossing

open Set

abbrev Gap (x : ℕ → ℝ) (i : ℕ) := Icc (x i) (x (i+1))

abbrev ProductGap (f g : ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  (fun t => f (g t)) '' Gap x i

namespace Config

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} (c : Config f g x)
include c

theorem mono {i j : ℕ} (h : i ≤ j) : x i ≤ x j := c.xs.monotone h

theorem sub {i : ℕ} (hi : 1 ≤ i ∧ i < 11) : Gap x i ⊆ J :=
  Icc_subset_Icc (c.unit i hi.1 hi.2.le).1 (c.unit (i+1) (by omega) hi.2).2

theorem bridge (i : ℕ) {a b : ℕ} (l : f (x i) = x a) (r : f (x (i+1)) = x b)
    (hi : 1 ≤ i ∧ i < 11) :
    Icc (x (min a b)) (x (max a b)) ⊆ f '' Gap x i := by
  have iv : x i ≤ x (i+1) := c.mono (by omega)
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h,← l,← r]
    exact intermediate_value_Icc iv (c.cf.mono (c.sub hi))
  · rw [min_eq_right h,max_eq_left h,← l,← r]
    exact intermediate_value_Icc' iv (c.cf.mono (c.sub hi))

theorem fill {i : ℕ} {a b : ℝ} (hi : 1 ≤ i ∧ i < 11)
    (l : a ∈ f '' Gap x i) (r : b ∈ f '' Gap x i) :
    Icc a b ⊆ f '' Gap x i := by
  obtain ⟨p,hp,rfl⟩ := l
  obtain ⟨q,hq,rfl⟩ := r
  exact isPreconnected_Icc.intermediate_value hp hq (c.cf.mono (c.sub hi))

omit c in
theorem fg (i : ℕ) : ProductGap f g x i = f '' (g '' Gap x i) :=
  (image_image _ _ _).symm

theorem gf (i : ℕ) (hi : 1 ≤ i ∧ i < 11) :
    ProductGap f g x i = g '' (f '' Gap x i) := by
  rw [image_image]
  exact image_congr (fun t h => c.comm t (c.sub hi h))

theorem viaF {i : ℕ} {y : ℝ} (hi : 1 ≤ i ∧ i < 11) (hy : y ∈ f '' Gap x i) :
    g y ∈ ProductGap f g x i := by
  rw [c.gf i hi]
  exact mem_image_of_mem g hy

omit c in
theorem viaG {i : ℕ} {y : ℝ} (hy : y ∈ g '' Gap x i) :
    f y ∈ ProductGap f g x i := by
  rw [fg i]
  exact mem_image_of_mem f hy

theorem byF {i j : ℕ} (hi : 1 ≤ i ∧ i < 11) (hj : 1 ≤ j ∧ j < 11)
    (h : f '' Gap x i ⊆ f '' Gap x j) :
    ProductGap f g x i ⊆ ProductGap f g x j := by
  rw [c.gf i hi,c.gf j hj]
  exact image_mono h

omit c in
theorem byG {i j : ℕ} (h : g '' Gap x i ⊆ g '' Gap x j) :
    ProductGap f g x i ⊆ ProductGap f g x j := by
  rw [fg i,fg j]
  exact image_mono h

theorem lower (i : ℕ) (hi : 1 ≤ i ∧ i < 11 ∧ i % 2 = 0)
    {z : ℝ} (hz : z ∈ ProductGap f g x i) : x i ≤ z := by
  obtain ⟨t,ht,rfl⟩ := hz
  have sign := c.sg i hi.1 hi.2.1 t ht
  rw [if_pos hi.2.2] at sign
  exact ht.1.trans sign

theorem upper (i : ℕ) (hi : 1 ≤ i ∧ i < 11 ∧ i % 2 ≠ 0)
    {z : ℝ} (hz : z ∈ ProductGap f g x i) : z ≤ x (i+1) := by
  obtain ⟨t,ht,rfl⟩ := hz
  have sign := c.sg i hi.1 hi.2.1 t ht
  rw [if_neg hi.2.2] at sign
  exact sign.trans ht.2

/-- If hitting a landmark would violate the displacement sign except
possibly at one endpoint, the other endpoint determines a whole-gap bound. -/
theorem wall (i j : ℕ) (lo : Bool) {a b : ℕ}
    (start : f (x (if i % 2 = 0 then i+1 else i)) = x a)
    (ret : g (x j) = x b)
    (h : 1 ≤ i ∧ i < 11 ∧ (if i % 2 = 0 then b ≤ i else i+1 ≤ b) ∧
        (if lo then j < a else a < j)) :
    ∀ t ∈ Gap x i, if lo then x j ≤ f t else f t ≤ x j := by
  intro t ht
  obtain ⟨il,iu,back,edge⟩ := h
  have onc : ContinuousOn f (Gap x i) := c.cf.mono (c.sub ⟨il,iu⟩)
  have no (s : ℝ) (hs : s ∈ Gap x i) (he : f s = x j) :
      if i%2 = 0 then s = x i else s = x (i+1) := by
    have d := c.swap.sg i il iu s hs
    rw [he,ret] at d
    split_ifs at d back ⊢
    · exact le_antisymm (d.trans (c.mono back)) hs.1
    · exact le_antisymm hs.2 ((c.mono back).trans d)
  by_cases par : i%2 = 0
  · simp only [par,if_true] at start no
    have sub' : Icc t (x (i+1)) ⊆ Gap x i := Icc_subset_Icc ht.1 le_rfl
    by_contra! hbad
    have cross : x j ∈ f '' Icc t (x (i+1)) := by
      cases lo <;> simp only [Bool.false_eq_true,if_false,if_true] at edge hbad
      · exact intermediate_value_Icc' ht.2 (onc.mono sub')
          ⟨start.trans_le (c.mono edge.le),(lt_of_not_ge hbad).le⟩
      · exact intermediate_value_Icc ht.2 (onc.mono sub')
          ⟨(lt_of_not_ge hbad).le,(c.mono edge.le).trans_eq start.symm⟩
    obtain ⟨s,hs,eq⟩ := cross
    have ts := le_antisymm (hs.1.trans_eq (no s (sub' hs) eq)) ht.1
    have et : f t = x j := (congrArg f (ts.trans (no s (sub' hs) eq).symm)).trans eq
    simp [et] at hbad
  · simp only [par,if_false] at start no
    have sub' : Icc (x i) t ⊆ Gap x i := Icc_subset_Icc le_rfl ht.2
    by_contra! hbad
    have cross : x j ∈ f '' Icc (x i) t := by
      cases lo <;> simp only [Bool.false_eq_true,if_false,if_true] at edge hbad
      · exact intermediate_value_Icc ht.1 (onc.mono sub')
          ⟨start.trans_le (c.mono edge.le),(lt_of_not_ge hbad).le⟩
      · exact intermediate_value_Icc' ht.1 (onc.mono sub')
          ⟨(lt_of_not_ge hbad).le,(c.mono edge.le).trans_eq start.symm⟩
    obtain ⟨s,hs,eq⟩ := cross
    have ts := le_antisymm ht.2 ((no s (sub' hs) eq).symm.trans_le hs.2)
    have et : f t = x j := (congrArg f (ts.trans (no s (sub' hs) eq).symm)).trans eq
    simp [et] at hbad

end Config

end ElevenCrossing
