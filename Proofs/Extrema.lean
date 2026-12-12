import Gaps

/-!
# An obstruction from two extreme values

SPDX-License-Identifier: Apache-2.0
This generalizes the extremum argument of @shalunov for five crossings,
https://github.com/lefttosolve2/open-math-agents/pull/269154.
The points attaining the two extreme values may now come from disconnected
unions of gaps. Only the two indicated intervals of return values matter.
-/

namespace ElevenCrossing

open Set

/-- Two attained extrema u,v have preimages on the opposite sides as
well as on their own sides. If the opposite preimages land in the inner
bands, the other factor must carry the whole corresponding exterior arc
into the opposite band. These conditions force a common fixed point. -/
theorem Config.extrema {f g x} (c : Config f g x)
    {u a b d e v α β : ℝ} (lu : 0 ≤ u) (ua : u ≤ a) (ab : a < b)
    (bd : b < d) (de : d < e) (ev : e ≤ v) (vr : v ≤ 1)
    (fa : b ≤ f a) (ga : g a ≤ e) (ge : g e ≤ d)
    (pos : ∀ t ∈ Icc u a, t ≤ f (g t)) (neg : ∀ t ∈ Icc e v, f (g t) ≤ t)
    (fp : u ∈ f '' Icc u a) (gq : v ∈ g '' Icc e v)
    (ha : α ∈ Icc d v) (fα : f α = u) (hb : β ∈ Icc u b) (gβ : g β = v)
    (small : ∀ t ∈ Icc d e, f t < v) (large : ∀ t ∈ Icc a b, u < g t)
    (go : α ≤ e → MapsTo g (Icc u a) (Icc d v))
    (back : β ≥ a ∨ α = v → MapsTo f (Icc e v) (Icc u b)) : False := by
  have ae := ab.trans (bd.trans de)
  have P : Icc u a ⊆ J := Icc_subset_Icc lu (ae.le.trans (ev.trans vr))
  have Q : Icc e v ⊆ J := Icc_subset_Icc ((lu.trans ua).trans ae.le) vr
  obtain ⟨p,hp,ep⟩ := fp
  obtain ⟨q,hq,eq⟩ := gq
  have up : Icc p a ⊆ Icc u a := Icc_subset_Icc hp.1 le_rfl
  have dn : Icc e q ⊆ Icc e v := Icc_subset_Icc le_rfl hq.2
  -- If both maps attain the same extremum on its side, the two
  -- preimages collapse to the extremum itself.
  have lower (y : ℝ) (hy : y ∈ Icc u a) (gy : g y = u) : False := by
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc hp.2 (c.cf.mono (up.trans P))
      (show y ∈ Icc (f p) (f a) from ⟨ep.trans_le hy.1,hy.2.trans (ab.le.trans fa)⟩)
    have ru := ((pos r (up hr)).trans_eq (c.comm r (P (up hr)))).trans_eq
      ((congrArg g er).trans gy)
    have pu := le_antisymm (hr.1.trans ru) hp.1
    have pr := le_antisymm hr.1 (ru.trans hp.1)
    have yu := er.symm.trans ((congrArg f pr.symm).trans ep)
    exact c.apart u ⟨lu,ua.trans (ae.le.trans (ev.trans vr))⟩
      ⟨(congrArg f pu.symm).trans ep,(congrArg g yu.symm).trans gy⟩
  have upper (y : ℝ) (hy : y ∈ Icc e v) (fy : f y = v) : False := by
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc hq.1 (c.cg.mono (dn.trans Q))
      (show y ∈ Icc (g e) (g q) from ⟨ge.trans (de.le.trans hy.1),hy.2.trans_eq eq.symm⟩)
    have vr' := ((congrArg f er).trans fy).symm.trans_le (neg r (dn hr))
    have qv := le_antisymm hq.2 (vr'.trans hr.2)
    have rq := le_antisymm hr.2 (hq.2.trans vr')
    have yv := er.symm.trans ((congrArg g rq).trans eq)
    exact c.apart v ⟨(lu.trans ua).trans (ae.le.trans ev),vr⟩
      ⟨(congrArg f yv.symm).trans fy,(congrArg g qv.symm).trans eq⟩
  by_cases h : α ≤ e
  · obtain ⟨r,hr,er⟩ := intermediate_value_Icc hp.2 (c.cf.mono (up.trans P))
      (show β ∈ Icc (f p) (f a) from ⟨ep.trans_le hb.1,hb.2.trans fa⟩)
    have hi := (c.comm r (P (up hr))).trans ((congrArg g er).trans gβ)
    have gr := go h (up hr)
    have big : e ≤ g r := by
      by_contra! bad
      exact (small _ ⟨gr.1,bad.le⟩).ne hi
    exact upper _ ⟨big,gr.2⟩ hi
  by_cases k : β ≥ a ∨ α = v
  · obtain ⟨r,hr,er⟩ := intermediate_value_Icc hq.1 (c.cg.mono (dn.trans Q))
      (show α ∈ Icc (g e) (g q) from ⟨ge.trans ha.1,ha.2.trans_eq eq.symm⟩)
    have lo := (c.comm r (Q (dn hr))).symm.trans ((congrArg f er).trans fα)
    have fr := back k (dn hr)
    have little : f r ≤ a := by
      by_contra! bad
      exact (large _ ⟨bad.le,fr.2⟩).ne lo.symm
    exact lower _ ⟨fr.1,little⟩ lo
  -- The only alternative would make the composite attain u too far
  -- to the right on [β,a].
  have ba : β ≤ a := (lt_of_not_ge (fun z => k (.inl z))).le
  have sub : Icc β a ⊆ Icc u a := Icc_subset_Icc hb.1 le_rfl
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' ba (c.cg.mono (sub.trans P))
    (show α ∈ Icc (g a) (g β) from ⟨ga.trans (lt_of_not_ge h).le,ha.2.trans_eq gβ.symm⟩)
  have ru := (pos r (sub hr)).trans_eq ((congrArg f er).trans fα)
  have rb := le_antisymm (ru.trans hb.1) hr.1
  exact k (.inr (er.symm.trans ((congrArg g rb).trans gβ)))

end ElevenCrossing
