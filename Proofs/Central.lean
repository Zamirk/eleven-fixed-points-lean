import Extrema

/-!
# Five central landmarks inside an eleven-crossing configuration

The argument uses the extremum method of @shalunov in PR #269154.
It only needs bounds on the images of two landmark gaps, so it remains
valid when the displacement reverses again further from the centre.
-/

namespace ElevenCrossing

open Set

/-- The order type 34521 on ranks 5 through 9 is impossible if the
outer two product images stay within ranks 4 through 10. -/
theorem Config.central {f g x} (c : Config f g x)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 9)
    (ef6 : f (x 6) = x 8) (eg6 : g (x 6) = x 8)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 6) (eg8 : g (x 8) = x 6)
    (ef9 : f (x 9) = x 5) (eg9 : g (x 9) = x 7)
    (low : ∀ y ∈ ProductGap f g x 5, x 4 ≤ y)
    (high : ∀ y ∈ ProductGap f g x 8, y ≤ x 10) : False := by
  let h (z : ℝ) := f (g z)
  have ch : ContinuousOn h J := c.cf.comp c.cg c.mg
  have ab := c.xs (by decide : 5 < 6)
  have bd := c.xs (by decide : 6 < 8)
  have de := c.xs (by decide : 8 < 9)
  have s5 : Gap x 5 ⊆ J := c.sub (by decide)
  have s8 : Gap x 8 ⊆ J := c.sub (by decide)
  obtain ⟨s,hs,min⟩ := isCompact_Icc.exists_isMinOn ⟨_,left_mem_Icc.mpr ab.le⟩ (ch.mono s5)
  obtain ⟨t,ht,max⟩ := isCompact_Icc.exists_isMaxOn ⟨_,right_mem_Icc.mpr de.le⟩ (ch.mono s8)
  let u := h s
  let v := h t
  have u4 : x 4 ≤ u := low _ ⟨s,hs,rfl⟩
  have v10 : v ≤ x 10 := high _ ⟨t,ht,rfl⟩
  have lu : 0 ≤ u := (c.mf (c.mg (s5 hs))).1
  have vr : v ≤ 1 := (c.mf (c.mg (s8 ht))).2
  have ua : u ≤ x 5 := (min (left_mem_Icc.mpr ab.le)).trans_eq ((congrArg f eg5).trans ef9)
  have ev : x 9 ≤ v := ((congrArg f eg9).trans ef7).symm.trans_le (max (right_mem_Icc.mpr de.le))
  have A : ProductGap f g x 5 ⊆ Icc u (x 6) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨min hy,c.upper 5 (by decide) ⟨y,hy,rfl⟩⟩
  have D : ProductGap f g x 8 ⊆ Icc (x 8) v := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨c.lower 8 (by decide) ⟨y,hy,rfl⟩,max hy⟩
  have fA : f '' Gap x 5 ⊆ Icc (x 6) (x 8) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨c.wall 5 6 true ef5 eg6 (by decide) y hy,c.wall 5 8 false ef5 eg8 (by decide) y hy⟩
  have gD : g '' Gap x 8 ⊆ Icc (x 6) (x 8) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨c.swap.wall 8 6 true eg9 ef6 (by decide) y hy,c.swap.wall 8 8 false eg9 ef8 (by decide) y hy⟩
  have fD : f '' Gap x 8 ⊆ Icc u (x 6) := by
    rintro _ ⟨y,hy,rfl⟩
    exact A (Config.viaG (c.swap.bridge 5 eg5 eg6 (by decide) hy))
  have gA : g '' Gap x 5 ⊆ Icc (x 8) v := by
    rintro _ ⟨y,hy,rfl⟩
    exact D (c.viaF (by decide) (c.bridge 8 ef8 ef9 (by decide) hy))
  -- The factor images of the central two gaps bring the extreme values
  -- back to the intervals immediately outside the five landmarks.
  have fp : u ∈ f '' Icc u (x 5) := by
    have r := fA (mem_image_of_mem f hs)
    obtain ⟨z,hz,fz⟩ := c.bridge 7 ef7 ef8 (by decide)
      (show f s ∈ Icc (x 6) (x 9) from ⟨r.1,r.2.trans de.le⟩)
    have hu : f (g z) = u := (c.comm z (c.sub (by decide) hz)).trans
      ((congrArg g fz).trans (c.comm s (s5 hs)).symm)
    have gz := A (c.viaF (by decide) (c.bridge 5 ef5 ef6 (by decide) hz))
    refine ⟨g z,⟨gz.1,?_⟩,hu⟩
    by_contra! h
    have lo := (fA (show f (g z) ∈ f '' Gap x 5 from ⟨_,⟨h.le,gz.2⟩,rfl⟩)).1
    exact ab.not_ge ((lo.trans_eq hu).trans ua)
  have gq : v ∈ g '' Icc (x 9) v := by
    have r := gD (mem_image_of_mem g ht)
    obtain ⟨z,hz,gz⟩ := c.swap.bridge 6 eg6 eg7 (by decide)
      (show g t ∈ Icc (x 5) (x 8) from ⟨ab.le.trans r.1,r.2⟩)
    have hv : g (f z) = v := (c.comm z (c.sub (by decide) hz)).symm.trans (congrArg f gz)
    have fz := D (Config.viaG (c.swap.bridge 8 eg8 eg9 (by decide) hz))
    refine ⟨f z,⟨?_,fz.2⟩,hv⟩
    by_contra! h
    have hi := (gD (show g (f z) ∈ g '' Gap x 8 from ⟨_,⟨fz.1,h.le⟩,rfl⟩)).2
    exact de.not_ge ((ev.trans_eq hv.symm).trans hi)
  have gs := gA (mem_image_of_mem g hs)
  have ft := fD (mem_image_of_mem f ht)
  refine c.extrema lu ua ab bd de ev vr ((c.mono (by decide)).trans_eq ef5.symm) eg5.le
    (eg9.trans_le (c.mono (by decide))) ?_ ?_ fp gq gs rfl ft
    (c.comm t (s8 ht)).symm ?_ ?_ ?_ ?_
  · exact fun y hy => c.sg 4 (by decide) (by decide) y ⟨u4.trans hy.1,hy.2⟩
  · exact fun y hy => c.sg 9 (by decide) (by decide) y ⟨hy.1,hy.2.trans v10⟩
  · exact fun y hy => ((fD (mem_image_of_mem f hy)).2.trans_lt bd).trans_le (de.le.trans ev)
  · exact fun y hy => (ua.trans_lt ab).trans_le (bd.le.trans (gA (mem_image_of_mem g hy)).1)
  · intro l y hy
    have hit : u ∈ f '' Gap x 8 := ⟨g s,⟨gs.1,l⟩,rfl⟩
    exact D (c.viaF (by decide) (c.fill (by decide) hit
      ⟨x 9,right_mem_Icc.mpr de.le,ef9⟩ hy))
  · intro k y hy
    have hit : v ∈ g '' Gap x 5 := by
      rcases k with l | l
      · exact ⟨f t,⟨l,ft.2⟩,(c.comm t (s8 ht)).symm⟩
      · exact ⟨s,hs,l⟩
    exact A (Config.viaG (c.swap.fill (by decide)
      ⟨x 5,left_mem_Icc.mpr ab.le,eg5⟩ hit hy))

end ElevenCrossing
