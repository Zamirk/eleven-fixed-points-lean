import Extrema

/-!
# An extremum obstruction using two pairs of separated gaps

A is the union of gaps 1 and 3. D is the union of gaps 8 and 10.
The intervals between each pair have the opposite displacement signs.
The argument controls them through the individual factors.
-/

namespace ElevenCrossing

open Set

set_option maxHeartbeats 600000 in
theorem Config.outer {f g x} (c : Config f g x)
    {p1 p3 p5 p7 q5 q7 q9 q11 : ℕ}
    (ef1 : f (x 1) = x p1) (eg1 : g (x 1) = x 11)
    (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x p3) (eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x p5) (eg5 : g (x 5) = x q5)
    (ef7 : f (x 7) = x p7) (eg7 : g (x 7) = x q7)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 3) (eg9 : g (x 9) = x q9)
    (ef10 : f (x 10) = x 2)
    (ef11 : f (x 11) = x 1) (eg11 : g (x 11) = x q11)
    (order : 4 < p1 ∧ p1 < 8 ∧ 4 < p3 ∧ p3 < 8 ∧ 8 < p5 ∧ 8 < p7 ∧
      q5 < 4 ∧ q7 < 4 ∧ 4 < q9 ∧ q9 < 8 ∧ 4 < q11 ∧ q11 < 8)
    (f2 : MapsTo f (Gap x 2) (Icc (x 4) (x 8)))
    (g9 : MapsTo g (Gap x 9) (Icc (x 4) (x 8)))
    (f9 : MapsTo f (Gap x 9) (Icc (x 2) (x 8)))
    (g2 : MapsTo g (Gap x 2) (Icc (x 4) (x 10))) : False := by
  obtain ⟨p1l,p1h,p3l,p3h,p5l,p7l,q5h,q7h,q9l,q9h,q11l,q11h⟩ := order
  let A := Gap x 1 ∪ Gap x 3
  let D := Gap x 8 ∪ Gap x 10
  let h (z : ℝ) := f (g z)
  have sA : A ⊆ J := union_subset (c.sub (by decide)) (c.sub (by decide))
  have sD : D ⊆ J := union_subset (c.sub (by decide)) (c.sub (by decide))
  have aA : x 1 ∈ A := .inl (left_mem_Icc.mpr (c.mono (by decide)))
  have eD : x 11 ∈ D := .inr (right_mem_Icc.mpr (c.mono (by decide)))
  have ch : ContinuousOn h J := c.cf.comp c.cg c.mg
  obtain ⟨s,hs,minA⟩ := (show IsCompact A from isCompact_Icc.union isCompact_Icc).exists_isMinOn
    ⟨_,aA⟩ (ch.mono sA)
  obtain ⟨t,ht,maxD⟩ := (show IsCompact D from isCompact_Icc.union isCompact_Icc).exists_isMaxOn
    ⟨_,eD⟩ (ch.mono sD)
  let u := h s
  let v := h t
  have lu : 0 ≤ u := (c.mf (c.mg (sA hs))).1
  have vr : v ≤ 1 := (c.mf (c.mg (sD ht))).2
  have ua : u ≤ x 1 := (minA aA).trans_eq ((congrArg f eg1).trans ef11)
  have ev : x 11 ≤ v := ((c.comm _ (sD eD)).trans ((congrArg g ef11).trans eg1)).symm.trans_le
    (maxD eD)
  have ab := c.xs (by decide : 1 < 4)
  have bd := c.xs (by decide : 4 < 8)
  have de := c.xs (by decide : 8 < 11)
  have hA : h '' A ⊆ Icc u (x 4) := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨minA hy,?_⟩
    rcases hy with l | l
    · exact (c.upper 1 (by decide) ⟨y,l,rfl⟩).trans (c.mono (by decide))
    · exact c.upper 3 (by decide) ⟨y,l,rfl⟩
  have hD : h '' D ⊆ Icc (x 8) v := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨?_,maxD hy⟩
    rcases hy with l | l
    · exact c.lower 8 (by decide) ⟨y,l,rfl⟩
    · exact (c.mono (by decide)).trans (c.lower 10 (by decide) ⟨y,l,rfl⟩)
  -- Interchanging the order of composition controls the opposite images.
  have gA : MapsTo g A (Icc (x 8) v) := by
    intro y hy
    apply hD
    rcases hy with l | l
    · obtain ⟨r,hr,er⟩ := c.bridge 10 ef10 ef11 (by decide) l
      exact ⟨r,.inr hr,(c.comm _ (c.sub (by decide) hr)).trans (congrArg g er)⟩
    · obtain ⟨r,hr,er⟩ := c.bridge 8 ef8 ef9 (by decide) l
      exact ⟨r,.inl hr,(c.comm _ (c.sub (by decide) hr)).trans (congrArg g er)⟩
  have fD : MapsTo f D (Icc u (x 4)) := by
    intro y hy
    apply hA
    rcases hy with l | l
    · obtain ⟨r,hr,er⟩ := c.swap.bridge 3 eg3 eg4 (by decide) l
      exact ⟨r,.inr hr,congrArg f er⟩
    · obtain ⟨r,hr,er⟩ := c.swap.bridge 1 eg1 eg2 (by decide) l
      exact ⟨r,.inl hr,congrArg f er⟩
  have fA : MapsTo f A (Icc (x 4) (x 8)) := by
    rintro y (l | l)
    · exact ⟨c.wall 1 4 true ef1 eg4 (by simp [p1l]) _ l,
        c.wall 1 8 false ef1 eg8 (by simp [p1h]) _ l⟩
    · exact ⟨c.wall 3 4 true ef3 eg4 (by simp [p3l]) _ l,
        c.wall 3 8 false ef3 eg8 (by simp [p3h]) _ l⟩
  have gD : MapsTo g D (Icc (x 4) (x 8)) := by
    rintro y (l | l)
    · exact ⟨c.swap.wall 8 4 true eg9 ef4 (by simp [q9l]) _ l,
        c.swap.wall 8 8 false eg9 ef8 (by simp [q9h]) _ l⟩
    · exact ⟨c.swap.wall 10 4 true eg11 ef4 (by simp [q11l]) _ l,
        c.swap.wall 10 8 false eg11 ef8 (by simp [q11h]) _ l⟩
  have splitA {y : ℝ} (hy : y ∈ Icc (x 1) (x 4)) : y ∈ A ∨ y ∈ Gap x 2 := by
    rcases le_total y (x 2) with l | l
    · exact .inl (.inl ⟨hy.1,l⟩)
    rcases le_total y (x 3) with k | k
    · exact .inr ⟨l,k⟩
    · exact .inl (.inr ⟨k,hy.2⟩)
  have splitD {y : ℝ} (hy : y ∈ Icc (x 8) (x 11)) : y ∈ D ∨ y ∈ Gap x 9 := by
    rcases le_total y (x 9) with l | l
    · exact .inl (.inl ⟨hy.1,l⟩)
    rcases le_total y (x 10) with k | k
    · exact .inr ⟨l,k⟩
    · exact .inl (.inr ⟨k,hy.2⟩)
  -- F₇ covers both f-images on A. Conversely G₇ lies in the third
  -- product image. These two inclusions force an exterior preimage of u.
  have fp : u ∈ f '' Icc u (x 1) := by
    have r := fA hs
    have h7 := c.bridge 7 ef7 ef8 (by decide)
    rw [min_eq_right (by omega),max_eq_left (by omega)] at h7
    obtain ⟨z,hz,fz⟩ := h7 (show f s ∈ Icc (x 4) (x p7) from
      ⟨r.1,r.2.trans (c.mono p7l.le)⟩)
    have hu : f (g z) = u := (c.comm z (c.sub (by decide) hz)).trans
      ((congrArg g fz).trans (c.comm s (sA hs)).symm)
    have cover := c.bridge 3 ef3 ef4 (by decide)
    rw [min_eq_left p3h.le,max_eq_right p3h.le] at cover
    obtain ⟨w,hw,fw⟩ := cover (show z ∈ Icc (x p3) (x 8) from
      ⟨(c.mono (by omega)).trans hz.1,hz.2⟩)
    have gz : u ≤ g z := (minA (show w ∈ A from .inr hw)).trans_eq
      ((c.comm w (c.sub (by decide) hw)).trans (congrArg g fw))
    have top : g z ≤ x 4 := c.swap.wall 7 4 false eg7 ef4 (by simp [q7h]) _ hz
    refine ⟨g z,⟨gz,?_⟩,hu⟩
    by_contra! h
    have lo : x 4 ≤ f (g z) := by
      rcases splitA ⟨h.le,top⟩ with l | l
      · exact (fA l).1
      · exact (f2 l).1
    exact ab.not_ge ((lo.trans_eq hu).trans ua)
  -- The companion inclusions use G₄ and the eighth product image.
  have gq : v ∈ g '' Icc (x 11) v := by
    have r := gD ht
    have h4 := c.swap.bridge 4 eg4 eg5 (by decide)
    rw [min_eq_right (by omega),max_eq_left (by omega)] at h4
    obtain ⟨z,hz,gz⟩ := h4 (show g t ∈ Icc (x q5) (x 8) from
      ⟨(c.mono q5h.le).trans r.1,r.2⟩)
    have hv : g (f z) = v := (c.comm z (c.sub (by decide) hz)).symm.trans (congrArg f gz)
    have cover := c.swap.bridge 8 eg8 eg9 (by decide)
    rw [min_eq_left q9l.le,max_eq_right q9l.le] at cover
    obtain ⟨w,hw,gw⟩ := cover (show z ∈ Icc (x 4) (x q9) from
      ⟨hz.1,hz.2.trans (c.mono (by omega))⟩)
    have fz : f z ≤ v := (congrArg f gw).symm.trans_le (maxD (show w ∈ D from .inl hw))
    have bot : x 8 ≤ f z := c.wall 4 8 true ef5 eg8 (by simp [p5l]) _ hz
    refine ⟨f z,⟨?_,fz⟩,hv⟩
    by_contra! h
    have hi : g (f z) ≤ x 8 := by
      rcases splitD ⟨bot,h.le⟩ with l | l
      · exact (gD l).2
      · exact (g9 l).2
    exact de.not_ge ((ev.trans_eq hv.symm).trans hi)
  refine c.extrema lu ua ab bd de ev vr (fA aA).1 eg1.le (gD eD).2
    (fun r hr => c.left r ⟨lu.trans hr.1,hr.2⟩)
    (fun r hr => c.right r ⟨hr.1,hr.2.trans vr⟩)
    fp gq (gA hs) rfl (fD ht) (c.comm _ (sD ht)).symm ?_ ?_ ?_ ?_
  · intro y hy
    rcases splitD hy with l | l
    · exact (((fD l).2.trans bd.le).trans_lt de).trans_le ev
    · exact ((f9 l).2.trans_lt de).trans_le ev
  · intro y hy
    rcases splitA hy with l | l
    · exact (ua.trans_lt ab).trans_le (bd.le.trans (gA l).1)
    · exact (ua.trans_lt ab).trans_le (g2 l).1
  · intro l y hy
    apply hD
    rcases splitD ⟨(gA hs).1,l⟩ with (m | m) | m
    · obtain ⟨w,hw,fw⟩ := c.fill (by decide)
        (show u ∈ f '' Gap x 8 from ⟨g s,m,rfl⟩)
        ⟨x 9,right_mem_Icc.mpr (c.mono (by decide)),ef9⟩
        (show y ∈ Icc u (x 3) from ⟨hy.1,hy.2.trans (c.mono (by decide))⟩)
      exact ⟨w,.inl hw,(c.comm _ (c.sub (by decide) hw)).trans (congrArg g fw)⟩
    · obtain ⟨w,hw,fw⟩ := c.fill (by decide)
        (show u ∈ f '' Gap x 10 from ⟨g s,m,rfl⟩)
        ⟨x 11,right_mem_Icc.mpr (c.mono (by decide)),ef11⟩ hy
      exact ⟨w,.inr hw,(c.comm _ (c.sub (by decide) hw)).trans (congrArg g fw)⟩
    · exact ((c.xs (by decide : 1 < 2)).not_ge ((f9 m).1.trans ua)).elim
  · intro l y hy
    apply hA
    have hit : v ∈ g '' A := by
      rcases l with m | m
      · rcases splitA ⟨m,(fD ht).2⟩ with k | k
        · exact ⟨_,k,(c.comm _ (sD ht)).symm⟩
        · have lo : v ≤ x 10 := (c.comm _ (sD ht)).trans_le (g2 k).2
          exact ((c.xs (by decide : 10 < 11)).not_ge (ev.trans lo)).elim
      · exact ⟨s,hs,m⟩
    obtain ⟨w,hw,gw⟩ := hit
    rcases hw with m | m
    · obtain ⟨z,hz,gz⟩ := c.swap.fill (by decide)
        ⟨x 1,left_mem_Icc.mpr (c.mono (by decide)),eg1⟩
        (show v ∈ g '' Gap x 1 from ⟨w,m,gw⟩) hy
      exact ⟨z,.inl hz,congrArg f gz⟩
    · obtain ⟨z,hz,gz⟩ := c.swap.fill (by decide)
        ⟨x 3,left_mem_Icc.mpr (c.mono (by decide)),eg3⟩
        (show v ∈ g '' Gap x 3 from ⟨w,m,gw⟩)
        (show y ∈ Icc (x 9) v from ⟨(c.mono (by decide)).trans hy.1,hy.2⟩)
      exact ⟨z,.inr hz,congrArg f gz⟩

end ElevenCrossing
