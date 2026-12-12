import TransientBounds

/-!
# Transport of two-cycles

Take a two-cycle of H = f ∘ g using a prescribed itinerary in four
successive gaps. The map f ∘ H sends it into a forward-invariant set
of two-cycles and is injective there, with left inverse g. A finite
set would contradict the existence of the initial point outside it.
-/

open Set

namespace ElevenCrossing

namespace TransientBounds

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {v : ℝ}

section Intervals

variable {a b l r : ℝ} {p : ℝ → ℝ}

private theorem levelCompact (cp : ContinuousOn p (Icc a b)) (y : ℝ) :
    IsCompact (Icc a b ∩ p ⁻¹' {y}) :=
  isCompact_Icc.of_isClosed_subset
    (cp.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left

/-- Use the last hit of the lower level, then the first hit of the upper
level. This avoids any monotonicity requirement on a covering interval. -/
private theorem trimUp (cp : ContinuousOn p (Icc a b)) (ab : a ≤ b) (lr : l ≤ r)
    (pa : p a = l) (pb : p b = r) :
    ∃ c d : ℝ, c ≤ d ∧ Icc c d ⊆ Icc a b ∧
      MapsTo p (Icc c d) (Icc l r) ∧ SurjOn p (Icc c d) (Icc l r) := by
  obtain ⟨c,⟨hc,pc⟩,last⟩ := (levelCompact cp l).exists_isGreatest
    ⟨a,⟨le_rfl,ab⟩,pa⟩
  change p c = l at pc
  have cc := cp.mono (Icc_subset_Icc hc.1 (le_refl b))
  obtain ⟨d,⟨hd,pd⟩,first⟩ := (levelCompact cc r).exists_isLeast
    ⟨b,⟨hc.2,le_rfl⟩,pb⟩
  change p d = r at pd
  have sub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.1 hd.2
  refine ⟨c,d,hd.1,sub,?_,?_⟩
  · intro t ht
    constructor
    · by_contra! h
      obtain ⟨u,hu,pu⟩ := intermediate_value_Icc ht.2
        (cp.mono (Icc_subset_Icc (sub ht).1 hd.2))
        (show l ∈ Icc (p t) (p d) from ⟨h.le,lr.trans_eq pd.symm⟩)
      have tuc : u ≤ c := last ⟨⟨(sub ht).1.trans hu.1,hu.2.trans hd.2⟩,pu⟩
      exact h.ne ((congrArg p (hu.1.antisymm (tuc.trans ht.1))).trans pu)
    · by_contra! h
      obtain ⟨u,hu,pu⟩ := intermediate_value_Icc ht.1
        (cp.mono (Icc_subset_Icc hc.1 (sub ht).2))
        (show r ∈ Icc (p c) (p t) from ⟨pc.trans_le lr,h.le⟩)
      have dtu : d ≤ u := first ⟨⟨hu.1,hu.2.trans (sub ht).2⟩,pu⟩
      exact h.ne (pu.symm.trans (congrArg p (hu.2.antisymm (ht.2.trans dtu))))
  · intro t ht
    exact intermediate_value_Icc hd.1 (cp.mono sub)
      (show t ∈ Icc (p c) (p d) by rw [pc,pd]; exact ht)

/-- Extract a smaller closed source interval mapping exactly onto the target. -/
theorem trim (cp : ContinuousOn p (Icc a b)) (lr : l ≤ r)
    (cover : SurjOn p (Icc a b) (Icc l r)) :
    ∃ c d : ℝ, c ≤ d ∧ Icc c d ⊆ Icc a b ∧
      MapsTo p (Icc c d) (Icc l r) ∧ SurjOn p (Icc c d) (Icc l r) := by
  obtain ⟨s,hs,ps⟩ := cover (left_mem_Icc.mpr lr)
  obtain ⟨t,ht,pt⟩ := cover (right_mem_Icc.mpr lr)
  rcases le_total s t with e | e
  · have sub := Icc_subset_Icc hs.1 ht.2
    obtain ⟨c,d,cd,inc,into,onto⟩ := trimUp (cp.mono sub) e lr ps pt
    exact ⟨c,d,cd,inc.trans sub,into,onto⟩
  · have sub := Icc_subset_Icc ht.1 hs.2
    obtain ⟨c,d,cd,inc,into,onto⟩ :=
      trimUp (p := fun y => -p y) (cp.mono sub).neg e (neg_le_neg lr)
        (congrArg Neg.neg pt) (congrArg Neg.neg ps)
    refine ⟨c,d,cd,inc.trans sub,?_,?_⟩
    · intro y hy
      exact ⟨neg_le_neg_iff.mp (into hy).2,neg_le_neg_iff.mp (into hy).1⟩
    · intro y hy
      obtain ⟨z,hz,ez⟩ := onto (show -y ∈ Icc (-r) (-l) from
        ⟨neg_le_neg hy.2,neg_le_neg hy.1⟩)
      exact ⟨z,hz,neg_injective ez⟩

end Intervals

/-- An initial interval realizing the prescribed itinerary and covering
the full fourth gap after two applications of the composition. -/
theorem window (h : TransientBounds f g x v) (c : Config f g x) :
    ∃ p q, p ≤ q ∧ Icc p q ⊆ Icc (x 4) (x 5) ∧
      SurjOn ((g ∘ f) ∘ (g ∘ f)) (Icc p q) (Icc (x 4) (x 5)) ∧
      ∀ a ∈ Icc p q, f a ∈ Icc (x 11) v ∧
        g (f a) ∈ Icc (x 7) (x 8) ∧ f (g (f a)) ∈ Icc (x 4) (x 5) := by
  have i4 : Icc (x 4) (x 5) ⊆ J := Icc_subset_Icc
    (c.unit 4 (by decide) (by decide)).1 (c.unit 5 (by decide) (by decide)).2
  have i7 : Icc (x 7) (x 8) ⊆ J := Icc_subset_Icc
    (c.unit 7 (by decide) (by decide)).1 (c.unit 8 (by decide) (by decide)).2
  have iR : Icc (x 11) v ⊆ J :=
    Icc_subset_Icc (c.unit 11 (by decide) le_rfl).1 h.cap
  obtain ⟨l,r,lr,sub7,in4,to4⟩ :=
    trim (c.cf.mono i7) (c.xs.monotone (show 4 ≤ 5 by decide)) h.f74
  obtain ⟨s,t,st,subR,in7,to7⟩ :=
    trim (c.cg.mono iR) lr (SurjOn.mono (Subset.refl _) sub7 h.gR7)
  obtain ⟨p,q,pq,sub4,inR,toR⟩ :=
    trim (c.cf.mono i4) st (SurjOn.mono (Subset.refl _) subR h.f4R)
  refine ⟨p,q,pq,sub4,(h.g44.comp to4).comp (to7.comp toR),?_⟩
  intro a ha
  exact ⟨subR (inR ha),sub7 (in7 (inR ha)),in4 (in7 (inR ha))⟩

private theorem itinerary (h : TransientBounds f g x v) (c : Config f g x) :
    ∃ a ∈ Icc (x 4) (x 5), f a ∈ Icc (x 11) v ∧
      g (f a) ∈ Icc (x 7) (x 8) ∧ f (g (f a)) ∈ Icc (x 4) (x 5) ∧
      g (f (g (f a))) = a := by
  have i4 : Icc (x 4) (x 5) ⊆ J := Icc_subset_Icc
    (c.unit 4 (by decide) (by decide)).1 (c.unit 5 (by decide) (by decide)).2
  obtain ⟨p,q,pq,sub4,cover,path⟩ := h.window c
  have cont := c.cg.comp c.cf c.mf
  have twice := cont.comp cont (c.mg.comp c.mf)
  have onto := SurjOn.mono (Subset.refl _) sub4 cover
  obtain ⟨a,ha,ea⟩ :=
    exists_mem_Icc_isFixedPt_of_surjOn (twice.mono (sub4.trans i4)) pq onto
  obtain ⟨fa,ga,ta⟩ := path a ha
  exact ⟨a,sub4 ha,fa,ga,ta,ea⟩

/-- A point of a two-cycle in the central band with partner in the
right exterior stays in these bands under f ∘ H. -/
private theorem trapping (h : TransientBounds f g x v) (c : Config f g x)
    {a b : ℝ} (ha : a ∈ Icc (x 4) (x 8)) (hb : b ∈ Ioc (x 11) v)
    (ab : g (f a) = b) (ba : g (f b) = a) :
    f b ∈ Icc (x 4) (x 8) ∧ f a ∈ Ioc (x 11) v := by
  have ua : a ∈ J := Icc_subset_Icc
    (c.unit 4 (by decide) (by decide)).1 (c.unit 8 (by decide) (by decide)).2 ha
  have big : a < f (g a) := by
    rw [c.comm a ua, ab]
    exact ha.2.trans_lt ((c.xs (show 8 < 11 by decide)).trans hb.1)
  have sep : a < x 7 := by
    by_contra! h7
    have low := c.sg 7 (by decide) (by decide) a ⟨h7,ha.2⟩
    exact big.not_ge (by simpa using low)
  have fa : f a ∈ Icc (x 8) v := by
    rcases le_total a (x 5) with h5 | h5
    · exact h.f4 ⟨ha.1,h5⟩
    rcases le_total (x 6) a with h6 | h6
    · exact h.f6 ⟨h6,sep.le⟩
    have low := c.sg 5 (by decide) (by decide) a ⟨h5,h6⟩
    exact False.elim (big.not_ge (by simpa using low))
  have fb := h.fR (show b ∈ Icc (x 11) v from ⟨hb.1.le,hb.2⟩)
  refine ⟨⟨?_,fb.2⟩,⟨?_,fa.2⟩⟩
  · by_contra! e
    have ge : x 8 ≤ g (f b) := h.gLow ⟨fb.1,e.le⟩
    exact (sep.trans (c.xs (show 7 < 8 by decide))).not_ge (ge.trans_eq ba)
  · by_contra! e
    have le : g (f a) ≤ x 8 := h.gHigh ⟨fa.1,e⟩
    exact (c.xs (show 8 < 11 by decide)).not_ge
      ((hb.1.le.trans_eq ab.symm).trans le)

/-- The transient two-cycle forces infinitely many fixed points of H². -/
theorem infinite (h : TransientBounds f g x v) (c : Config f g x)
    (marks : ∀ i, 1 ≤ i → i ≤ 11 → f (g (x i)) = x i) :
    {t | t ∈ J ∧ f (g (f (g t))) = t}.Infinite := by
  let H := g ∘ f
  let T := f ∘ H
  let S := {t | t ∈ Icc (x 4) (x 8) ∧ H t ∈ Ioc (x 11) v ∧ H (H t) = t}
  have central : Icc (x 4) (x 8) ⊆ J := Icc_subset_Icc
    (c.unit 4 (by decide) (by decide)).1 (c.unit 8 (by decide) (by decide)).2
  have move (t : ℝ) (ht : t ∈ J) : H (f t) = f (H t) := (c.comm (f t) (c.mf ht)).symm
  have step {t : ℝ} (ht : t ∈ J) (e : H (H t) = t) :
      H (T t) = f t ∧ H (H (T t)) = T t := by
    have eq : H (T t) = f t := (move (H t) (c.mg (c.mf ht))).trans (congrArg f e)
    exact ⟨eq,(congrArg H eq).trans (move t ht)⟩
  have keep : MapsTo T S S := by
    intro t ht
    obtain ⟨ht,hb,e⟩ := ht
    obtain ⟨l,r⟩ := h.trapping c ht hb rfl e
    obtain ⟨u,w⟩ := step (central ht) e
    exact ⟨l,u.symm ▸ r,w⟩
  have back : LeftInvOn g T S := fun _ ht => ht.2.2
  obtain ⟨a,ha,fa,qa,ta,ea⟩ := h.itinerary c
  have ua : a ∈ J := central ⟨ha.1,ha.2.trans (c.xs.monotone (show 5 ≤ 8 by decide))⟩
  obtain ⟨moveA,moveB⟩ := step ua ea
  have enters : T a ∈ S := by
    have ext : x 11 < f a := by
      refine fa.1.lt_of_ne ?_
      intro eq
      have fix : H (x 11) = x 11 :=
        (c.comm _ (c.unit 11 (by decide) le_rfl)).symm.trans (marks 11 (by decide) le_rfl)
      have same : T a = x 11 := (move a ua).symm.trans ((congrArg H eq.symm).trans fix)
      exact (c.xs (show 5 < 11 by decide)).not_ge (same.symm.trans_le ta.2)
    refine ⟨⟨ta.1,ta.2.trans (c.xs.monotone (show 5 ≤ 8 by decide))⟩,?_,moveB⟩
    rw [moveA]
    exact ⟨ext,fa.2⟩
  have out : a ∉ S := fun haS =>
    (c.xs (show 8 < 11 by decide)).not_ge (haS.2.1.1.le.trans qa.2)
  intro fin
  have finite : S.Finite := by
    apply fin.subset
    intro t ht
    have hu := central ht.1
    refine ⟨hu,?_⟩
    rw [c.comm t hu, c.comm _ (c.mg (c.mf hu))]
    exact ht.2.2
  have onto : T '' S = S :=
    Set.eq_of_subset_of_ncard_le keep.image_subset back.injOn.ncard_image.ge finite
  obtain ⟨b,hb,eq⟩ := onto.ge enters
  have same : b = a := (back hb).symm.trans ((congrArg g eq).trans ea)
  exact out (same ▸ hb)

end TransientBounds

end ElevenCrossing
