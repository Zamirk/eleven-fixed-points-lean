import RouteRanges

/-! Case C. A coincidence in the fourth gap must lie strictly below
the entire image of the eighth gap under the first map. -/
namespace ElevenCrossing.Coincidence
open Set
variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {m v a z : ℝ}

theorem Track.from_four (b : Track f g x m v) (c : Config f g x)
    (ha : a ∈ Icc (x 4) (x 5)) (eq : a ∈ meet f g) :
    f a ∈ Ioo (x 8) (x 9) := by
  have up : f a ≤ x 10 := eq.2.trans_le (b.G4 _ ha)
  have low : x 8 < f a := (b.f4 _ ha).lt_of_ne fun e =>
    (b.seven _ ⟨(c.xs (show 7 < 8 by decide)).le.trans_eq e,e.ge⟩).ne (next c eq).2.symm
  exact ⟨low,lt_of_not_ge fun h => (b.nine _ ⟨h,up⟩).ne (next c eq).2⟩

/-- Commutation turns one high value into an impossible bound on the same interval. -/
theorem Track.separate (b : Track f g x m v) (c : Config f g x)
    (no : Apart f g) (r : Realizes f g x [3,4,7,8,11,10,9,6,5,2,1])
    (ha : a ∈ Icc (x 4) (x 5)) (eq : a ∈ meet f g)
    (hz : z ∈ Icc (x 8) (x 9)) : a < f z := by
  by_contra! low
  have up := (b.from_four c ha eq).2
  have sub : Icc a (x 5) ⊆ J :=
    Icc_subset_Icc eq.1.1 (c.unit 5 (by decide) (by decide)).2
  have f5 : f (x 5) = x 11 := (r 5 (by decide) (by decide)).1
  have g5 : g (x 5) = x 9 := (r 5 (by decide) (by decide)).2
  have g9 : g (x 9) = x 7 := (r 9 (by decide) (by decide)).2
  obtain ⟨y,hy,fy⟩ := intermediate_value_Icc ha.2 (c.cf.mono sub)
    (show x 9 ∈ Icc (f a) (f (x 5)) from
      ⟨up.le,(c.xs (show 9 < 11 by decide)).le.trans_eq f5.symm⟩)
  have high : x 7 = f (g y) := by rw [c.comm y (sub hy),fy,g9]
  have gy : z < g y := by
    by_contra! down
    obtain ⟨w,hw,gw⟩ := intermediate_value_Icc hy.2
      (c.cg.mono ((Icc_subset_Icc hy.1 le_rfl).trans sub))
      (show z ∈ Icc (g y) (g (x 5)) from ⟨down,hz.2.trans_eq g5.symm⟩)
    have h : w ≤ f (g w) :=
      c.sg 4 (by decide) (by decide) w ⟨ha.1.trans (hy.1.trans hw.1),hw.2⟩
    rw [gw] at h
    have e : a = w := le_antisymm (hy.1.trans hw.1) (h.trans low)
    have fixed : f (g a) = a := by
      rw [e,gw]
      exact le_antisymm (low.trans_eq e) h
    exact no a ⟨eq.1,fixed⟩ eq.2
  have cap : f (g y) ≤ x 6 := by
    rcases le_total (g y) (x 9) with d|d
    · exact b.F8 _ ⟨hz.1.trans gy.le,d⟩
    · exact b.F9 _ ⟨d,b.G4 _ ⟨ha.1.trans hy.1,hy.2⟩⟩
  exact (c.xs (show 6 < 7 by decide)).not_ge (high.trans_le cap)

theorem Track.from_eight (b : Track f g x m v) (c : Config f g x)
    (no : Apart f g) (r : Realizes f g x [3,4,7,8,11,10,9,6,5,2,1])
    (hz : z ∈ Icc (x 8) (x 9)) (eq : z ∈ meet f g) :
    f z ∈ Ioo (x 5) (x 6) := by
  have low : x 5 < f z := lt_of_not_ge fun d =>
    (lt_irrefl _ (b.separate c no r ⟨b.f8 _ hz,d⟩ (next c eq) hz))
  have up : f z < x 6 := (b.F8 _ hz).lt_of_ne fun e =>
    (b.six _ ⟨e.ge,e.le.trans (c.xs (show 6 < 7 by decide)).le⟩).ne (next c eq).2.symm
  exact ⟨low,up⟩

end ElevenCrossing.Coincidence
