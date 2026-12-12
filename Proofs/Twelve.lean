import Eleven

/-!
# Twelve composite fixed points are impossible

The two maps restrict to inverse permutations of the fixed set of
their composition. An invariant subset of size eleven in a set of
size twelve would leave a common fixed point.
-/

namespace ElevenCrossing

open Set OMA.R_mo_200568_R1

theorem twelve (baxter : H1) (five : H2) (nine : H3) (f g : ℝ → ℝ)
    (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (comm : ∀ t ∈ J, f (g t) = g (f t))
    (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))
    (finite : (OMA.S_mo_200568.fixComp f g).Finite)
    (card : (OMA.S_mo_200568.fixComp f g).ncard = 12) : False := by
  obtain ⟨x, _, c, _, _, sub, maps⟩ :=
    eleven_marks baxter five nine f g cf cg mf mg comm nc finite card.le
  have inj : InjOn f (OMA.S_mo_200568.fixComp f g) := by
    intro a ha b hb he
    exact (ha.2.symm.trans (comm a ha.1)).trans
      ((congrArg g he).trans ((comm b hb.1).symm.trans hb.2))
  have onto : f '' marks11 x = marks11 x :=
    Set.eq_of_subset_of_ncard_le maps.image_subset (inj.mono sub).ncard_image.ge (finite.subset sub)
  have different : marks11 x ≠ OMA.S_mo_200568.fixComp f g := by
    intro same
    have h := ncard_marks11 c.xs
    rw [same,card] at h
    contradiction
  obtain ⟨t, ht, out⟩ := Set.exists_of_ssubset (sub.ssubset_of_ne different)
  have hft : f t ∈ OMA.S_mo_200568.fixComp f g :=
    ⟨mf ht.1, congrArg f ((comm t ht.1).symm.trans ht.2)⟩
  have full : insert t (marks11 x) = OMA.S_mo_200568.fixComp f g := by
    apply Set.eq_of_subset_of_ncard_le (insert_subset ht sub) _ finite
    rw [card, Set.ncard_insert_of_notMem out (finite.subset sub), ncard_marks11 c.xs]
  rcases Set.mem_insert_iff.mp (full.ge hft) with he | hin
  · have hg := (comm t ht.1).symm.trans ht.2
    rw [he] at hg
    exact nc t ht.1 ⟨he,hg⟩
  · obtain ⟨a,ha,he⟩ := onto.ge hin
    exact out ((inj (sub ha) ht he) ▸ ha)

end ElevenCrossing
