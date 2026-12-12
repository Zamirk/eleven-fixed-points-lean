import OuterBands

/-!
# Two eleven-crossing patterns excluded by separated pairs of gaps

A and B in the words denote ranks 10 and 11. For both words the missing
bounds are F₂ and G₉ lying between ranks 4 and 8. The first word forces
those bounds by a single excursion on each side. The second word has a
coupled obstruction. A violation on either side would force two opposite
excursions, whose product images violate the displacement signs.
-/

namespace ElevenCrossing

open Set

/-- Excludes 56789AB4321 by the displayed orientation of the maps. -/
theorem exclude10 {f g x} (c : Config f g x)
    (ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 7) (eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 9) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 10) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 11) (eg7 : g (x 7) = x 3)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 3) (eg9 : g (x 9) = x 5)
    (ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 6)
    (ef11 : f (x 11) = x 1) (eg11 : g (x 11) = x 7) : False := by
  have f2lo : ∀ t ∈ Gap x 2, x 6 ≤ f t := c.wall 2 6 true ef3 eg6 (by decide)
  have g9hi : ∀ t ∈ Gap x 9, g t ≤ x 6 := c.swap.wall 9 6 false eg9 ef6 (by decide)
  have f2 : MapsTo f (Gap x 2) (Icc (x 4) (x 8)) := by
    have low : x 1 ∈ ProductGap f g x 7 := by
      rw [← eg5]
      exact c.viaF (by decide) (c.bridge 7 ef7 ef8 (by decide)
        (show x 5 ∈ Icc (x 4) (x 11) from ⟨c.mono (by decide),c.mono (by decide)⟩))
    obtain ⟨s,hs,eq⟩ := low
    have gs : g s ≤ x 2 := by
      by_contra! bad
      have upper : g s ≤ x 4 := c.swap.wall 7 4 false eg7 ef4 (by decide) s hs
      rcases le_total (g s) (x 3) with k | k
      · exact (c.xs (by decide : 1 < 6)).not_ge ((f2lo _ ⟨bad.le,k⟩).trans_eq eq)
      · have lo : x 4 ≤ f (g s) := c.wall 3 4 true ef3 eg4 (by decide) _ ⟨k,upper⟩
        exact (c.xs (by decide : 1 < 4)).not_ge (lo.trans_eq eq)
    intro z hz
    have hit : z ∈ g '' Gap x 7 := c.swap.fill (by decide) ⟨s,hs,rfl⟩
      ⟨x 7,left_mem_Icc.mpr (c.mono (by decide)),eg7⟩ ⟨gs.trans hz.1,hz.2⟩
    exact ⟨(c.mono (by decide)).trans (f2lo z hz),c.upper 7 (by decide) (Config.viaG hit)⟩
  have g9 : MapsTo g (Gap x 9) (Icc (x 4) (x 8)) := by
    have high : x 11 ∈ ProductGap f g x 4 := by
      rw [← ef7]
      exact Config.viaG (c.swap.bridge 4 eg4 eg5 (by decide)
        (show x 7 ∈ Icc (x 1) (x 8) from ⟨c.mono (by decide),c.mono (by decide)⟩))
    rw [c.gf 4 (by decide)] at high
    obtain ⟨_,⟨s,hs,rfl⟩,eq⟩ := high
    have fs : x 10 ≤ f s := by
      by_contra! bad
      have lower : x 8 ≤ f s := c.wall 4 8 true ef5 eg8 (by decide) s hs
      rcases le_total (f s) (x 9) with k | k
      · have hi : g (f s) ≤ x 8 := c.swap.wall 8 8 false eg9 ef8 (by decide) _ ⟨lower,k⟩
        exact (c.xs (by decide : 8 < 11)).not_ge (eq.symm.trans_le hi)
      · exact (c.xs (by decide : 6 < 11)).not_ge (eq.symm.trans_le (g9hi _ ⟨k,bad.le⟩))
    intro z hz
    have hit : z ∈ f '' Gap x 4 := c.fill (by decide)
      ⟨x 5,right_mem_Icc.mpr (c.mono (by decide)),ef5⟩ ⟨s,hs,rfl⟩ ⟨hz.1,hz.2.trans fs⟩
    exact ⟨c.lower 4 (by decide) (c.viaF (by decide) hit),
      (g9hi z hz).trans (c.mono (by decide))⟩
  -- The second and ninth product gaps now supply the remaining
  -- bounds, since F₂ ⊆ F₇ and G₉ ⊆ G₄.
  have h27 : ProductGap f g x 2 ⊆ ProductGap f g x 7 := by
    apply c.byF (by decide) (by decide)
    rintro _ ⟨z,hz,rfl⟩
    exact c.bridge 7 ef7 ef8 (by decide)
      ⟨(f2 hz).1,(f2 hz).2.trans (c.mono (by decide))⟩
  have h94 : ProductGap f g x 9 ⊆ ProductGap f g x 4 := by
    apply Config.byG
    rintro _ ⟨z,hz,rfl⟩
    exact c.swap.bridge 4 eg4 eg5 (by decide)
      ⟨(c.mono (by decide)).trans (g9 hz).1,(g9 hz).2⟩
  refine c.outer ef1 eg1 eg2 ef3 eg3 ef4 eg4 ef5 eg5 ef7 eg7 ef8 eg8
    ef9 eg9 ef10 ef11 eg11 (by decide) f2 g9 ?_ ?_
  · intro z hz
    exact ⟨c.wall 9 2 true ef9 eg2 (by decide) _ hz,
      c.upper 7 (by decide) (h27 (Config.viaG (c.swap.bridge 2 eg2 eg3 (by decide) hz)))⟩
  · intro z hz
    exact ⟨c.lower 4 (by decide) (h94 (c.viaF (by decide) (c.bridge 9 ef9 ef10 (by decide) hz))),
      c.swap.wall 2 10 false eg3 ef10 (by decide) _ hz⟩

set_option maxHeartbeats 600000 in
/-- Excludes 7658BA94321 by the displayed orientation of the maps. -/
theorem exclude18 {f g x} (c : Config f g x)
    (ef1 : f (x 1) = x 7) (eg1 : g (x 1) = x 11)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 5) (eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 11) (eg5 : g (x 5) = x 3)
    (ef6 : f (x 6) = x 10) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 1)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 3) (eg9 : g (x 9) = x 7)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 6)
    (ef11 : f (x 11) = x 1) (eg11 : g (x 11) = x 5) : False := by
  have f2hi : ∀ t ∈ Gap x 2, f t ≤ x 6 := c.wall 2 6 false ef3 eg6 (by decide)
  have g9lo : ∀ t ∈ Gap x 9, x 6 ≤ g t := c.swap.wall 9 6 true eg9 ef6 (by decide)
  -- If F₂ dips below x₄, then F₅ escapes F₄. A value in the difference
  -- returns through G₉ and forces it above x₁₁.
  have down (z : ℝ) (hz : z ∈ Gap x 2) (small : f z < x 4) :
      ∃ s ∈ Gap x 9, x 11 < g s := by
    have escape : ∃ y ∈ f '' Gap x 5, y ∉ f '' Gap x 4 := by
      by_contra! sub
      have hit : f z ∈ ProductGap f g x 5 :=
        Config.viaG (c.swap.bridge 5 eg5 eg6 (by decide) hz)
      exact small.not_ge (c.lower 4 (by decide) (c.byF (by decide) (by decide) sub hit))
    obtain ⟨y,hy,out⟩ := escape
    have large : x 11 < y := by
      by_contra! bad
      obtain ⟨r,hr,rfl⟩ := hy
      have lo : x 10 ≤ f r := c.wall 5 10 true ef5 eg10 (by decide) r hr
      exact out (c.bridge 4 ef4 ef5 (by decide) ⟨(c.mono (by decide)).trans lo,bad⟩)
    have h4 : y ∈ ProductGap f g x 4 := by
      obtain ⟨r,hr,rfl⟩ := hy
      exact Config.viaG (c.swap.bridge 4 eg4 eg5 (by decide)
        (show r ∈ Icc (x 3) (x 8) from
          ⟨(c.mono (by decide)).trans hr.1,hr.2.trans (c.mono (by decide))⟩))
    rw [c.gf 4 (by decide)] at h4
    obtain ⟨s,hs,gs⟩ := h4
    have l : x 8 ≤ s := by
      obtain ⟨r,hr,rfl⟩ := hs
      exact c.wall 4 8 true ef5 eg8 (by decide) r hr
    have r : s ≤ y := by
      by_contra! bad
      exact out (c.fill (by decide) ⟨x 5,right_mem_Icc.mpr (c.mono (by decide)),ef5⟩
        hs ⟨large.le,bad.le⟩)
    have ls : x 9 ≤ s := by
      by_contra! bad
      have hi : g s ≤ x 8 := c.swap.wall 8 8 false eg9 ef8 (by decide) _ ⟨l,bad.le⟩
      exact large.not_ge ((gs.symm.trans_le hi).trans (c.mono (by decide)))
    have rs : s ≤ x 10 := by
      by_contra! bad
      have sh := c.fill (by decide) ⟨x 6,right_mem_Icc.mpr (c.mono (by decide)),ef6⟩ hy
        (show s ∈ Icc (x 10) y from ⟨bad.le,r⟩)
      have hi := c.upper 5 (by decide) (c.viaF (by decide) sh)
      exact large.not_ge ((gs.symm.trans_le hi).trans (c.mono (by decide)))
    exact ⟨s,⟨ls,rs⟩,large.trans_eq gs.symm⟩
  -- The complementary excursion is forced in the other direction.
  have up (z : ℝ) (hz : z ∈ Gap x 9) (large : x 8 < g z) :
      ∃ s ∈ Gap x 2, f s < x 1 := by
    have escape : ∃ y ∈ g '' Gap x 6, y ∉ g '' Gap x 7 := by
      by_contra! sub
      have hit : g z ∈ ProductGap f g x 6 :=
        c.viaF (by decide) (c.bridge 6 ef6 ef7 (by decide) hz)
      exact large.not_ge (c.upper 7 (by decide) (Config.byG sub hit))
    obtain ⟨y,hy,out⟩ := escape
    have small : y < x 1 := by
      by_contra! bad
      obtain ⟨r,hr,rfl⟩ := hy
      have hi : g r ≤ x 2 := c.swap.wall 6 2 false eg7 ef2 (by decide) r hr
      exact out (c.swap.bridge 7 eg7 eg8 (by decide) ⟨bad,hi.trans (c.mono (by decide))⟩)
    have h7 : y ∈ ProductGap f g x 7 := by
      obtain ⟨r,hr,rfl⟩ := hy
      exact c.viaF (by decide) (c.bridge 7 ef7 ef8 (by decide)
        (show r ∈ Icc (x 4) (x 9) from
          ⟨(c.mono (by decide)).trans hr.1,hr.2.trans (c.mono (by decide))⟩))
    rw [Config.fg 7] at h7
    obtain ⟨s,hs,fs⟩ := h7
    have r : s ≤ x 4 := by
      obtain ⟨w,hw,rfl⟩ := hs
      exact c.swap.wall 7 4 false eg7 ef4 (by decide) w hw
    have l : y ≤ s := by
      by_contra! bad
      exact out (c.swap.fill (by decide) hs
        ⟨x 7,left_mem_Icc.mpr (c.mono (by decide)),eg7⟩ ⟨bad.le,small.le⟩)
    have rs : s ≤ x 3 := by
      by_contra! bad
      have lo : x 4 ≤ f s := c.wall 3 4 true ef3 eg4 (by decide) _ ⟨bad.le,r⟩
      exact small.not_ge (((c.mono (by decide)).trans lo).trans_eq fs)
    have ls : x 2 ≤ s := by
      by_contra! bad
      have sh := c.swap.fill (by decide) hy ⟨x 6,left_mem_Icc.mpr (c.mono (by decide)),eg6⟩
        (show s ∈ Icc y (x 2) from ⟨l,bad.le⟩)
      have lo := c.lower 6 (by decide) (Config.viaG sh)
      exact small.not_ge (((c.mono (by decide)).trans lo).trans_eq fs)
    exact ⟨s,⟨ls,rs⟩,fs.trans_lt small⟩

  -- Together the excursions imply H₂ reaches x₁₁ and H₉ reaches x₁.
  -- Each product inclusion that would make one of these impossible
  -- forces another inclusion, ending in H₂ ⊆ H₉.
  have conflict (s : ℝ) (hs : s ∈ Gap x 2) (small : f s < x 1)
      (t : ℝ) (ht : t ∈ Gap x 9) (large : x 11 < g t) : False := by
    have low : Icc (x 1) (x 6) ⊆ f '' Gap x 2 :=
      (Icc_subset_Icc small.le le_rfl).trans (c.fill (by decide)
        ⟨s,hs,rfl⟩ ⟨x 2,left_mem_Icc.mpr (c.mono (by decide)),ef2⟩)
    have high : Icc (x 6) (x 11) ⊆ g '' Gap x 9 :=
      (Icc_subset_Icc le_rfl large.le).trans (c.swap.fill (by decide)
        ⟨x 10,right_mem_Icc.mpr (c.mono (by decide)),eg10⟩ ⟨t,ht,rfl⟩)
    have h2 : x 11 ∈ ProductGap f g x 2 := by
      rw [← eg1]
      exact c.viaF (by decide) (low (left_mem_Icc.mpr (c.mono (by decide))))
    have h9 : x 1 ∈ ProductGap f g x 9 := by
      rw [← ef11]
      exact Config.viaG (high (right_mem_Icc.mpr (c.mono (by decide))))
    have h8 : x 11 ∈ ProductGap f g x 8 := by
      rw [← ef5]
      exact Config.viaG (c.swap.bridge 8 eg8 eg9 (by decide)
        (show x 5 ∈ Icc (x 4) (x 7) from ⟨c.mono (by decide),c.mono (by decide)⟩))
    have top : ∃ y ∈ f '' Gap x 9, x 6 < y := by
      by_contra! no
      have sub : f '' Gap x 9 ⊆ f '' Gap x 2 := by
        rintro _ ⟨z,hz,rfl⟩
        have lo : x 2 ≤ f z := c.wall 9 2 true ef9 eg2 (by decide) z hz
        exact low ⟨(c.mono (by decide)).trans lo,no _ ⟨z,hz,rfl⟩⟩
      exact (c.xs (by decide : 1 < 2)).not_ge
        (c.lower 2 (by decide) (c.byF (by decide) (by decide) sub h9))
    obtain ⟨y,hy,hi⟩ := top
    have bot : ∃ w ∈ f '' Gap x 8, w < x 2 := by
      by_contra! no
      have sub : f '' Gap x 8 ⊆ f '' Gap x 9 := by
        rintro _ ⟨z,hz,rfl⟩
        have bound : f z ≤ x 4 := c.wall 8 4 false ef9 eg4 (by decide) z hz
        exact c.fill (by decide) ⟨x 10,right_mem_Icc.mpr (c.mono (by decide)),ef10⟩ hy
          ⟨no _ ⟨z,hz,rfl⟩,(bound.trans (c.mono (by decide))).trans hi.le⟩
      exact (c.xs (by decide : 10 < 11)).not_ge
        (c.upper 9 (by decide) (c.byF (by decide) (by decide) sub h8))
    obtain ⟨w,hw,lo⟩ := bot
    have sub : g '' Gap x 2 ⊆ g '' Gap x 9 := by
      rintro _ ⟨z,hz,rfl⟩
      have hit : z ∈ f '' Gap x 8 := c.fill (by decide) hw
        ⟨x 8,left_mem_Icc.mpr (c.mono (by decide)),ef8⟩
        ⟨lo.le.trans hz.1,hz.2.trans (c.mono (by decide))⟩
      have low' := c.lower 8 (by decide) (c.viaF (by decide) hit)
      have bound : g z ≤ x 10 := c.swap.wall 2 10 false eg3 ef10 (by decide) z hz
      exact high ⟨(c.mono (by decide)).trans low',bound.trans (c.mono (by decide))⟩
    exact (c.xs (by decide : 10 < 11)).not_ge
      (c.upper 9 (by decide) (Config.byG sub h2))
  have f2 : MapsTo f (Gap x 2) (Icc (x 4) (x 8)) := by
    intro z hz
    refine ⟨?_,(f2hi z hz).trans (c.mono (by decide))⟩
    by_contra! bad
    obtain ⟨t,ht,large⟩ := down z hz bad
    obtain ⟨s,hs,small⟩ := up t ht ((c.mono (by decide)).trans_lt large)
    exact conflict s hs small t ht large
  have g9 : MapsTo g (Gap x 9) (Icc (x 4) (x 8)) := by
    intro z hz
    refine ⟨(c.mono (by decide)).trans (g9lo z hz),?_⟩
    by_contra! bad
    obtain ⟨s,hs,small⟩ := up z hz bad
    obtain ⟨t,ht,large⟩ := down s hs (small.trans_le (c.mono (by decide)))
    exact conflict s hs small t ht large
  -- The second and ninth product gaps now supply the remaining
  -- bounds, since F₂ ⊆ F₇ and G₉ ⊆ G₄.
  have h27 : ProductGap f g x 2 ⊆ ProductGap f g x 7 := by
    apply c.byF (by decide) (by decide)
    rintro _ ⟨z,hz,rfl⟩
    exact c.bridge 7 ef7 ef8 (by decide)
      ⟨(f2 hz).1,(f2 hz).2.trans (c.mono (by decide))⟩
  have h94 : ProductGap f g x 9 ⊆ ProductGap f g x 4 := by
    apply Config.byG
    rintro _ ⟨z,hz,rfl⟩
    exact c.swap.bridge 4 eg4 eg5 (by decide)
      ⟨(c.mono (by decide)).trans (g9 hz).1,(g9 hz).2⟩
  refine c.outer ef1 eg1 eg2 ef3 eg3 ef4 eg4 ef5 eg5 ef7 eg7 ef8 eg8
    ef9 eg9 ef10 ef11 eg11 (by decide) f2 g9 ?_ ?_
  · intro z hz
    exact ⟨c.wall 9 2 true ef9 eg2 (by decide) _ hz,
      c.upper 7 (by decide) (h27 (Config.viaG (c.swap.bridge 2 eg2 eg3 (by decide) hz)))⟩
  · intro z hz
    exact ⟨c.lower 4 (by decide) (h94 (c.viaF (by decide) (c.bridge 9 ef9 ef10 (by decide) hz))),
      c.swap.wall 2 10 false eg3 ef10 (by decide) _ hz⟩

end ElevenCrossing
