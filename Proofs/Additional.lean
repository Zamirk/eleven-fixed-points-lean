import Bands

/-!
# An additional crossing on the left

There is a point below u whose composite image is at most u.
Its location relative to the first gap is crucial for the
two-target count.
-/

open Set

namespace ElevenCrossing

theorem Config.additional {f g x} (c : Config f g x)
    {m u l r a b d e j k t w : ℝ}
    (unit : m ∈ J) (ux : u < x 1) (gx : g (x 1) = x 11)
    (R : Band g l r a b) (ml : m ≤ l) (rx : r ≤ x 2) (au : a ≤ u)
    (G : Band g (x 1) (x 2) d e) (xd : x 1 < d)
    (F : Band f u (x 1) j k) (ju : j ≤ u)
    (H : Band (f ∘ g) u (x 1) t w) (ut : u < t) :
    ∃ q : ℝ, m ≤ q ∧ q < u ∧ (f ∘ g) q ≤ u := by
  obtain ⟨s,hs,es⟩ := R.low
  have sx : s < x 1 := by
    by_contra! h
    exact (ux.trans xd).not_ge ((G.boundL es h (hs.2.trans rx)).trans au)
  obtain ⟨p,hp,ep⟩ := F.low
  have sub : Icc s (x 1) ⊆ J := Icc_subset_Icc
    (unit.1.trans (ml.trans hs.1)) (c.unit 1 le_rfl (by decide)).2
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc sx.le (c.cg.mono sub)
    (show p ∈ Icc (g s) (g (x 1)) from
      ⟨es.trans_le (au.trans hp.1),
       hp.2.trans ((c.xs.monotone (show 1 ≤ 11 by decide)).trans_eq gx.symm)⟩)
  have low : (f ∘ g) q ≤ u := ((congrArg f eq).trans ep).trans_le ju
  refine ⟨q, (ml.trans hs.1).trans hq.1, ?_,low⟩
  exact lt_of_not_ge fun uq => ut.not_ge
    ((H.boundL (t := q) rfl uq hq.2).trans low)

end ElevenCrossing
