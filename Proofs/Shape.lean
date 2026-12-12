import Mirror

/-!
# Five adjacent intervals, each covering their union

The six test points are found successively on the left exterior
interval, gaps 3, 4, 7 and 8, and the right exterior interval.
No monotonicity on any of these intervals is assumed.
-/

open Set

namespace ElevenCrossing

/-- Alternating high and low values on six ordered points. -/
def FiveFold (h : ℝ → ℝ) : Prop :=
  ∃ a b c d e z : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < z ∧ z ≤ 1 ∧
    z ≤ h a ∧ h b ≤ a ∧ z ≤ h c ∧ h d ≤ a ∧ z ≤ h e ∧ h z ≤ a

structure Outcome (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop where
  bridge : Bridge f g x
  fold : FiveFold (f ∘ g)

theorem Outcome.swap {f g x} (o : Outcome f g x) (pair : Config f g x) :
    Outcome g f x := by
  refine ⟨o.bridge.swap pair, ?_⟩
  obtain ⟨a,b,c,d,e,z,la,ab,bc,cd,de,ez,rz,p,q,r,s,t,u⟩ := o.fold
  refine ⟨a,b,c,d,e,z,la,ab,bc,cd,de,ez,rz,?_⟩
  have eq (w : ℝ) (l : 0 ≤ w) (h : w ≤ 1) : (g ∘ f) w = (f ∘ g) w :=
    (pair.comm w ⟨l,h⟩).symm
  rw [eq a la (by linarith), eq b (by linarith) (by linarith),
    eq c (by linarith) (by linarith), eq d (by linarith) (by linarith),
    eq e (by linarith) (by linarith), eq z (by linarith) rz]
  exact ⟨p,q,r,s,t,u⟩

theorem Outcome.unreflect {f g x}
    (o : Outcome (reflMap f) (reflMap g) (reflPts x)) (pair : Config f g x) :
    Outcome f g x := by
  refine ⟨o.bridge.unreflect pair, ?_⟩
  obtain ⟨a,b,c,d,e,z,la,ab,bc,cd,de,ez,rz,p,q,r,s,t,u⟩ := o.fold
  simp only [Function.comp_apply, reflMap, sub_sub_cancel] at p q r s t u
  refine ⟨1-z, 1-e, 1-d, 1-c, 1-b, 1-a, ?_⟩
  simp only [Function.comp_apply]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- It suffices to attain the two outer levels on six specified intervals. -/
theorem Config.outcome {f g x} (c : Config f g x) {u v : ℝ}
    (hu : u ∈ Icc 0 (x 1)) (hv : v ∈ Icc (x 11) 1)
    (pa : ∃ t ∈ Icc u (x 1), v ≤ (f ∘ g) t)
    (pb : ∃ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ u)
    (pc : v ∈ (f ∘ g) '' Icc (x 4) (x 5))
    (pd : u ∈ (f ∘ g) '' Icc (x 7) (x 8))
    (pe : ∃ t ∈ Icc (x 8) (x 9), v ≤ (f ∘ g) t)
    (pz : ∃ t ∈ Icc (x 11) v, (f ∘ g) t ≤ u) :
    Outcome f g x := by
  refine ⟨⟨u,v,hu,hv,pa,pz⟩, ?_⟩
  obtain ⟨a,ha,ea⟩ := pa
  obtain ⟨b,hb,eb⟩ := pb
  obtain ⟨m,hm,em⟩ := pc
  obtain ⟨d,hd,ed⟩ := pd
  obtain ⟨e,he,ee⟩ := pe
  obtain ⟨z,hz,ez⟩ := pz
  have uv := hu.2.trans_lt ((c.xs (show 1 < 11 by decide)).trans_le hv.1)
  have bm : b < m := (hb.2.trans hm.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (em.symm.trans_le eb))
  have de : d < e := (hd.2.trans he.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (ee.trans_eq ed))
  exact ⟨a,b,m,d,e,z,hu.1.trans ha.1,
    ha.2.trans_lt ((c.xs (show 1 < 3 by decide)).trans_le hb.1),bm,
    hm.2.trans_lt ((c.xs (show 5 < 7 by decide)).trans_le hd.1),de,
    he.2.trans_lt ((c.xs (show 9 < 11 by decide)).trans_le hz.1),hz.2.trans hv.2,
    hz.2.trans ea,eb.trans ha.1,hz.2.trans_eq em.symm,ed.trans_le ha.1,
    hz.2.trans ee,ez.trans ha.1⟩

end ElevenCrossing
