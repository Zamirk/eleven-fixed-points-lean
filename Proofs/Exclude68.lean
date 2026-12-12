import Central

/-!
# Two eleven-crossing patterns with central five-crossing configurations

A and B in the words denote ranks 10 and 11. In each case it suffices to
confine the images of the fifth and eighth gaps to the interval between
ranks 4 and 10. For the second word we then exchange the maps.
-/

namespace ElevenCrossing

open Set

/-- Excludes 34BA7896521 by the displayed orientation of the maps. -/
theorem exclude6 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 3) (_eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 4) (eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 11) (eg3 : g (x 3) = x 1)
    (ef4 : f (x 4) = x 10) (eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 9)
    (ef6 : f (x 6) = x 8) (eg6 : g (x 6) = x 8)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 6) (eg8 : g (x 8) = x 6)
    (ef9 : f (x 9) = x 5) (eg9 : g (x 9) = x 7)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 4)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 3) : False := by
  -- The ninth product image reaches the first landmark. Since the
  -- second product image cannot do so, G₉ must extend beyond x₁₀.
  have g9lo : ∀ t ∈ Gap x 9, x 4 ≤ g t := c.swap.wall 9 4 true eg9 ef4 (by decide)
  have g9 : Icc (x 4) (x 10) ⊆ g '' Gap x 9 := by
    have low : x 1 ∈ ProductGap f g x 9 := by
      rw [← eg3]
      exact c.viaF (by decide) (c.bridge 9 ef9 ef10 (by decide)
        (show x 3 ∈ Icc _ _ from ⟨c.mono (by decide),c.mono (by decide)⟩))
    obtain ⟨s,hs,h⟩ := low
    have l : x 10 ≤ g s := by
      by_contra! hbad
      have g2 := c.swap.bridge 2 eg2 eg3 (by decide)
        (show g s ∈ Icc (x 1) (x 10) from ⟨(c.mono (by decide)).trans (g9lo s hs),hbad.le⟩)
      exact (c.xs (by decide : 1 < 2)).not_ge
        ((c.lower 2 (by decide) (Config.viaG g2)).trans_eq h)
    exact (Icc_subset_Icc le_rfl l).trans (c.swap.fill (by decide)
      ⟨x 10,right_mem_Icc.mpr (c.mono (by decide)),eg10⟩ ⟨s,hs,rfl⟩)
  apply c.central ef5 eg5 ef6 eg6 ef7 eg7 ef8 eg8 ef9 eg9
  · have f57 : f '' Gap x 5 ⊆ f '' Gap x 7 := by
      rintro _ ⟨t,ht,rfl⟩
      have l : x 6 ≤ f t := c.wall 5 6 true ef5 eg6 (by decide) t ht
      have r : f t ≤ x 8 := c.wall 5 8 false ef5 eg8 (by decide) t ht
      exact c.bridge 7 ef7 ef8 (by decide) ⟨l,r.trans (c.mono (by decide))⟩
    have g74 : g '' Gap x 7 ⊆ g '' Gap x 4 := by
      rintro _ ⟨t,ht,rfl⟩
      have l : x 4 ≤ g t := c.swap.wall 7 4 true eg7 ef4 (by decide) t ht
      have r : g t ≤ x 6 := c.swap.wall 7 6 false eg7 ef6 (by decide) t ht
      exact c.swap.bridge 4 eg4 eg5 (by decide)
        ⟨(c.mono (by decide)).trans l,r.trans (c.mono (by decide))⟩
    exact fun _ h => c.lower 4 (by decide)
      (Config.byG g74 (c.byF (by decide) (by decide) f57 h))
  · have g89 : g '' Gap x 8 ⊆ g '' Gap x 9 := by
      rintro _ ⟨t,ht,rfl⟩
      have l : x 6 ≤ g t := c.swap.wall 8 6 true eg9 ef6 (by decide) t ht
      have r : g t ≤ x 8 := c.swap.wall 8 8 false eg9 ef8 (by decide) t ht
      exact g9 ⟨(c.mono (by decide)).trans l,r.trans (c.mono (by decide))⟩
    exact fun _ h => c.upper 9 (by decide) (Config.byG g89 h)

/-- Excludes 34BA9856721 by the displayed orientation of the maps. -/
theorem exclude8 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 3) (_eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 4) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 11) (eg3 : g (x 3) = x 1)
    (ef4 : f (x 4) = x 10) (eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 9) (eg5 : g (x 5) = x 7)
    (ef6 : f (x 6) = x 8) (eg6 : g (x 6) = x 8)
    (ef7 : f (x 7) = x 5) (eg7 : g (x 7) = x 9)
    (ef8 : f (x 8) = x 6) (eg8 : g (x 8) = x 6)
    (ef9 : f (x 9) = x 7) (eg9 : g (x 9) = x 5)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 4)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 3) : False := by
  -- The ninth product image reaches the first landmark. Since the
  -- second product image cannot do so, G₉ must extend beyond x₁₀.
  have g9lo : ∀ t ∈ Gap x 9, x 4 ≤ g t := c.swap.wall 9 4 true eg9 ef4 (by decide)
  have g9 : Icc (x 4) (x 10) ⊆ g '' Gap x 9 := by
    have low : x 1 ∈ ProductGap f g x 9 := by
      rw [← eg3]
      exact c.viaF (by decide) (c.bridge 9 ef9 ef10 (by decide)
        (show x 3 ∈ Icc _ _ from ⟨c.mono (by decide),c.mono (by decide)⟩))
    obtain ⟨s,hs,h⟩ := low
    have l : x 10 ≤ g s := by
      by_contra! hbad
      have g2 := c.swap.bridge 2 eg2 eg3 (by decide)
        (show g s ∈ Icc (x 1) (x 10) from ⟨(c.mono (by decide)).trans (g9lo s hs),hbad.le⟩)
      exact (c.xs (by decide : 1 < 2)).not_ge
        ((c.lower 2 (by decide) (Config.viaG g2)).trans_eq h)
    exact (Icc_subset_Icc le_rfl l).trans (c.swap.fill (by decide)
      ⟨x 10,right_mem_Icc.mpr (c.mono (by decide)),eg10⟩ ⟨s,hs,rfl⟩)
  have f8lo : ∀ t ∈ Gap x 8, x 6 ≤ f t := c.wall 8 6 true ef9 eg6 (by decide)
  have f8hi : ∀ t ∈ Gap x 8, f t ≤ x 8 := c.wall 8 8 false ef9 eg8 (by decide)
  have g6lo : ∀ t ∈ Gap x 6, x 8 ≤ g t := c.swap.wall 6 8 true eg7 ef8 (by decide)
  have g6hi : ∀ t ∈ Gap x 6, g t ≤ x 10 := c.swap.wall 6 10 false eg7 ef10 (by decide)
  have h86 : ProductGap f g x 8 ⊆ ProductGap f g x 6 := by
    apply c.byF (by decide) (by decide)
    rintro _ ⟨t,ht,rfl⟩
    exact c.bridge 6 ef6 ef7 (by decide)
      ⟨(c.mono (by decide)).trans (f8lo t ht),f8hi t ht⟩
  have h69 : ProductGap f g x 6 ⊆ ProductGap f g x 9 := by
    apply Config.byG
    rintro _ ⟨t,ht,rfl⟩
    exact g9 ⟨(c.mono (by decide)).trans (g6lo t ht),g6hi t ht⟩
  -- F₉ cannot reach x₁₀, for then F₉ would contain F₄, whose
  -- product image contains x₁₁.
  have f9hi : x 10 ∉ f '' Gap x 9 := by
    intro hit
    have span : Icc (x 2) (x 10) ⊆ f '' Gap x 9 := c.fill (by decide)
      ⟨x 10,right_mem_Icc.mpr (c.mono (by decide)),ef10⟩ hit
    have f49 : f '' Gap x 4 ⊆ f '' Gap x 9 := by
      rintro _ ⟨t,ht,rfl⟩
      have l : x 4 ≤ f t := c.wall 4 4 true ef5 eg4 (by decide) t ht
      have r : f t ≤ x 10 := c.wall 4 10 false ef5 eg10 (by decide) t ht
      exact span ⟨(c.mono (by decide)).trans l,r⟩
    have h4 : x 11 ∈ ProductGap f g x 4 := by
      rw [← ef3]
      exact Config.viaG (c.swap.bridge 4 eg4 eg5 (by decide)
        (show x 3 ∈ Icc (x 2) (x 7) from ⟨c.mono (by decide),c.mono (by decide)⟩))
    exact (c.xs (by decide : 10 < 11)).not_ge
      (c.upper 9 (by decide) (c.byF (by decide) (by decide) f49 h4))
  have g8lo : ∀ t ∈ Gap x 8, x 4 ≤ g t := by
    intro t ht
    by_contra! bad
    have hit : x 4 ∈ g '' Gap x 8 :=
      c.swap.fill (by decide) ⟨t,ht,rfl⟩
        ⟨x 9,right_mem_Icc.mpr (c.mono (by decide)),eg9⟩ ⟨bad.le,c.mono (by decide)⟩
    have high : x 10 ∈ ProductGap f g x 6 := h86 (ef4 ▸ Config.viaG hit)
    obtain ⟨r,hr,er⟩ := high
    rcases le_total (g r) (x 9) with l | l
    · exact (c.xs (by decide : 8 < 10)).not_ge
        (er.symm.trans_le (f8hi _ ⟨g6lo r hr,l⟩))
    · exact f9hi ⟨g r,⟨l,g6hi r hr⟩,er⟩
  have f5hi : ∀ t ∈ Gap x 5, f t ≤ x 10 := by
    intro t ht
    by_contra! bad
    have g95 : g '' Gap x 9 ⊆ ProductGap f g x 5 := by
      rintro _ ⟨r,hr,rfl⟩
      exact c.viaF (by decide) (c.fill (by decide)
        ⟨x 5,left_mem_Icc.mpr (c.mono (by decide)),ef5⟩ ⟨t,ht,rfl⟩
        (show r ∈ Icc (x 9) (f t) from ⟨hr.1,hr.2.trans bad.le⟩))
    exact (c.xs (by decide : 6 < 10)).not_ge (c.upper 5 (by decide)
      (g95 (g9 (right_mem_Icc.mpr (c.mono (by decide))))))
  apply c.swap.central eg5 ef5 eg6 ef6 eg7 ef7 eg8 ef8 eg9 ef9
  · rintro _ ⟨t,ht,rfl⟩
    have l : x 8 ≤ f t := c.wall 5 8 true ef5 eg8 (by decide) t ht
    rcases le_total (f t) (x 9) with k | k
    · exact g8lo _ ⟨l,k⟩
    · exact g9lo _ ⟨k,f5hi t ht⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact c.upper 9 (by decide) (h69 (h86
      ⟨t,ht,c.comm t (c.sub (by decide) ht)⟩))

end ElevenCrossing
