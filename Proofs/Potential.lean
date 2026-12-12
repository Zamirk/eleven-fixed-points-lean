import Words

/-!
# A finite invariant set cannot have a strict net gain

An injective self-map of a finite set permutes it. Summing a pointwise
inequality over the set then cancels both changes of variables.
-/

open Set
namespace ElevenCrossing

private theorem sum_preserved {D : Set ℝ} (fin : D.Finite)
    {f : ℝ → ℝ} (maps : MapsTo f D D) (inj : InjOn f D) (w : ℝ → ℤ) :
    ∑ t ∈ fin.toFinset, w (f t) = ∑ t ∈ fin.toFinset, w t := by
  have hi : InjOn f (↑fin.toFinset : Set ℝ) := fin.coe_toFinset.symm ▸ inj
  have sub : fin.toFinset.image f ⊆ fin.toFinset :=
    Finset.image_subset_iff.mpr fun _ ht =>
      fin.mem_toFinset.mpr (maps (fin.mem_toFinset.mp ht))
  have same := Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injOn hi).ge
  rw [← Finset.sum_image hi, same]

theorem potential_infinite {D : Set ℝ} {H F : ℝ → ℝ} {W P : ℝ → ℤ}
    (hm : MapsTo H D D) (fm : MapsTo F D D) (inj : InjOn F D) (hinj : InjOn H D)
    (gain : ∀ t ∈ D, W t + P (H t) ≤ W (F t) + P t)
    (strict : ∃ t ∈ D, W t + P (H t) < W (F t) + P t) : D.Infinite := by
  intro fin
  obtain ⟨s,hs,lt⟩ := strict
  have total : ∑ t ∈ fin.toFinset, (W t + P (H t)) <
      ∑ t ∈ fin.toFinset, (W (F t) + P t) :=
    Finset.sum_lt_sum (fun t ht => gain t (fin.mem_toFinset.mp ht))
      ⟨s, fin.mem_toFinset.mpr hs, lt⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_preserved fin hm hinj P, sum_preserved fin fm inj W] at total
  exact lt_irrefl _ total

end ElevenCrossing
