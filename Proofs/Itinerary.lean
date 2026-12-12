import Transient

/-!
# Periodic itineraries of every length from two onward

After the first two steps, keep the orbit in the fourth gap until
it returns. A single visit to the seventh gap ensures least period.
-/

open Set

namespace ElevenCrossing.TransientBounds

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {v : ℝ}

/-- Select an interval on which the first n iterates stay in the
original gap and the last iterate covers it. -/
private theorem stay {H : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cont : ContinuousOn H (Icc a b))
    (cover : SurjOn H (Icc a b) (Icc a b)) (n : ℕ) :
    ∃ l r, l ≤ r ∧ Icc l r ⊆ Icc a b ∧ SurjOn H^[n] (Icc l r) (Icc a b) ∧
      ∀ t ∈ Icc l r, ∀ j ≤ n, H^[j] t ∈ Icc a b := by
  induction n with
  | zero =>
    refine ⟨a,b,ab,Subset.rfl,fun y hy => ⟨y,hy,rfl⟩,?_⟩
    intro t ht j hj
    rw [show j = 0 by omega]
    exact ht
  | succ n ih =>
    obtain ⟨l,r,lr,sub,toGap,inside⟩ := ih
    obtain ⟨s,t,st,stsub,into,onto⟩ :=
      trim cont lr (SurjOn.mono (Subset.refl _) sub cover)
    refine ⟨s,t,st,stsub,?_,?_⟩
    · rw [Function.iterate_succ]
      exact toGap.comp onto
    · intro u hu j hj
      cases j with
      | zero => exact stsub hu
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact inside (H u) (into hu) j (by omega)

/-- Prescribe the first excursion, then n further steps in the fourth gap. -/
theorem itinerary_cycle (h : TransientBounds f g x v) (c : Config f g x)
    (marks : ∀ i, 1 ≤ i → i ≤ 11 → f (g (x i)) = x i) (n : ℕ) :
    ∃ t ∈ Icc (x 4) (x 5), x 11 < f t ∧ (g ∘ f) t ∈ Icc (x 7) (x 8) ∧
      f ((g ∘ f) t) ∈ Icc (x 4) (x 5) ∧ (g ∘ f)^[n+2] t = t ∧
      ∀ j ≤ n, (g ∘ f)^[j+2] t ∈ Icc (x 4) (x 5) := by
  let H := g ∘ f
  have i4 : Icc (x 4) (x 5) ⊆ J := Icc_subset_Icc
    (c.unit 4 (by decide) (by decide)).1 (c.unit 5 (by decide) (by decide)).2
  have same (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 11) : H (x i) = x i :=
    (c.comm _ (c.unit i lo hi)).symm.trans (marks i lo hi)
  have hc : ContinuousOn H J := c.cg.comp c.cf c.mf
  have hm : MapsTo H J J := c.mg.comp c.mf
  have ab := c.xs.monotone (show 4 ≤ 5 by decide)
  have self : SurjOn H (Icc (x 4) (x 5)) (Icc (x 4) (x 5)) := by
    intro t ht
    apply intermediate_value_Icc ab (hc.mono i4)
    rw [same 4 (by decide) (by decide),same 5 (by decide) (by decide)]
    exact ht
  obtain ⟨l,r,lr,sub,onto,inside⟩ := stay ab (hc.mono i4) self n
  obtain ⟨p,q,_,sub4,cover,path⟩ := h.window c
  obtain ⟨a,b,ab',sub',into,toTail⟩ := trim
    ((hc.comp hc hm).mono (sub4.trans i4)) lr (SurjOn.mono (Subset.refl _) sub cover)
  have ret : SurjOn H^[n+2] (Icc a b) (Icc a b) := by
    rw [Function.iterate_add]
    exact SurjOn.mono (Subset.refl _) (sub'.trans sub4) (onto.comp toTail)
  obtain ⟨t,ht,et⟩ := exists_mem_Icc_isFixedPt_of_surjOn
    ((hc.iterate hm (n+2)).mono ((sub'.trans sub4).trans i4)) ab' ret
  obtain ⟨ft,gt,fg⟩ := path t (sub' ht)
  have ct := sub4 (sub' ht)
  refine ⟨t,ct,?_,gt,fg,et,?_⟩
  · refine ft.1.lt_of_ne ?_
    intro eq
    have move : H (f t) = f (H t) := (c.comm _ (c.mf (i4 ct))).symm
    have e : f (H t) = x 11 :=
      move.symm.trans ((congrArg H eq.symm).trans (same 11 (by decide) le_rfl))
    exact (c.xs (show 5 < 11 by decide)).not_ge (e.symm.trans_le fg.2)
  · intro j hj
    rw [Function.iterate_add_apply]
    exact inside _ (into ht) j hj

/-- The selected point has least period n+2. -/
theorem exact_cycle (h : TransientBounds f g x v) (c : Config f g x)
    (marks : ∀ i, 1 ≤ i → i ≤ 11 → f (g (x i)) = x i) (n : ℕ) :
    ∃ t ∈ Icc (x 4) (x 5), x 11 < f t ∧ (g ∘ f) t ∈ Icc (x 7) (x 8) ∧
      f ((g ∘ f) t) ∈ Icc (x 4) (x 5) ∧ (g ∘ f)^[n+2] t = t ∧
      ∀ j, 0 < j → j < n+2 → (g ∘ f)^[j] t ≠ t := by
  obtain ⟨t,ht,ft,gt,fg,ret,tail⟩ := h.itinerary_cycle c marks n
  refine ⟨t,ht,ft,gt,fg,ret,?_⟩
  intro j hj hn early
  have late := tail (j-1) (by omega)
  rw [show j-1+2 = j.succ by omega, Function.iterate_succ_apply', early] at late
  exact (c.xs (show 5 < 7 by decide)).not_ge (gt.1.trans late.2)

theorem long_cycle (h : TransientBounds f g x v) (c : Config f g x)
    (marks : ∀ i, 1 ≤ i → i ≤ 11 → f (g (x i)) = x i) (n : ℕ) :
    ∃ t ∈ Icc (x 4) (x 5), x 11 < f t ∧ (g ∘ f) t ∈ Icc (x 7) (x 8) ∧
      f ((g ∘ f) t) ∈ Icc (x 4) (x 5) ∧ (g ∘ f)^[n+2] t = t := by
  obtain ⟨t,ht,ft,gt,fg,ret,_⟩ := h.exact_cycle c marks n
  exact ⟨t,ht,ft,gt,fg,ret⟩

end ElevenCrossing.TransientBounds
