import Words
import Mathlib.Topology.Order.Lattice

/-!
# Reflection of the eleven landmarks and an exterior two-cycle

Reflection reverses both the order of the gaps and the sign of the
displacement. A pair of exterior covering intervals yields an actual
two-cycle by applying the intermediate value theorem to a clipped iterate.
-/

open Set
namespace ElevenCrossing

def reflMap (f : ℝ → ℝ) (t : ℝ) := 1 - f (1 - t)

/-- The last summand continues the reflected list strictly increasingly
after index 12. Only indices 1 through 11 are used as landmarks. -/
def reflPts (x : ℕ → ℝ) (i : ℕ) := 1 - x (12-i) + ((i-12 : ℕ) : ℝ)

theorem reflPts_eq {x : ℕ → ℝ} {i : ℕ} (_l : 1 ≤ i) (r : i ≤ 11) :
    reflPts x i = 1 - x (12-i) := by
  simp [reflPts, Nat.sub_eq_zero_of_le (show i ≤ 12 by omega)]

private theorem reflMono {x : ℕ → ℝ} (h : StrictMono x) : StrictMono (reflPts x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hi : i < 12
  · simp only [reflPts, Nat.sub_eq_zero_of_le hi.le,
      Nat.sub_eq_zero_of_le (show i + 1 ≤ 12 by omega), Nat.cast_zero, add_zero]
    exact sub_lt_sub_left (h (show 12 - (i+1) < 12 - i by omega)) 1
  · simp only [reflPts, Nat.sub_eq_zero_of_le (show 12 ≤ i by omega),
      Nat.sub_eq_zero_of_le (show 12 ≤ i + 1 by omega)]
    rw [show i+1-12 = (i-12).succ by omega, Nat.cast_succ]
    linarith

private theorem reflJ : MapsTo (fun t => 1 - t) J J := by
  intro t ht
  exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem reflCont : ContinuousOn (fun t => 1 - t) J :=
  continuousOn_const.sub continuousOn_id

private theorem reflComp (f g : ℝ → ℝ) (t : ℝ) :
    reflMap f (reflMap g t) = 1 - f (g (1 - t)) := by
  simp only [reflMap, sub_sub_cancel]

theorem Config.reflect {f g x} (c : Config f g x) :
    Config (reflMap f) (reflMap g) (reflPts x) := by
  refine ⟨reflCont.comp (c.cf.comp reflCont reflJ) (c.mf.comp reflJ),
    reflCont.comp (c.cg.comp reflCont reflJ) (c.mg.comp reflJ),
    reflJ.comp (c.mf.comp reflJ), reflJ.comp (c.mg.comp reflJ),
    ?_, ?_, reflMono c.xs, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [reflComp, reflComp, c.comm _ (reflJ ht)]
  · rintro t ht ⟨hf,hg⟩
    unfold reflMap at hf hg
    exact c.apart _ (reflJ ht) ⟨by change f (1-t) = 1-t; linarith,
      by change g (1-t) = 1-t; linarith⟩
  · intro i hi hu
    rw [reflPts_eq hi hu]
    exact reflJ (c.unit (12-i) (by omega) (by omega))
  · intro i hi hu t ht
    rw [reflPts_eq hi hu.le, reflPts_eq (by omega) hu] at ht
    obtain ⟨hl,hr⟩ := ht
    have hg := c.sg (11-i) (by omega) (by omega) (1-t)
      (by rw [show 11-i+1 = 12-i by omega, show 11-i = 12-(i+1) by omega]
          exact ⟨by linarith, by linarith⟩)
    rw [reflComp]
    split_ifs at hg ⊢ <;> first | omega | linarith
  · intro t ht
    rw [reflPts_eq le_rfl (by decide), show 12-1 = 11 by rfl] at ht
    rw [reflComp]
    obtain ⟨hl,hr⟩ := ht
    have hr' := c.right (1-t) ⟨by linarith, by linarith⟩
    linarith
  · intro t ht
    rw [reflPts_eq (by decide) le_rfl, show 12-11 = 1 by rfl] at ht
    rw [reflComp]
    obtain ⟨hl,hr⟩ := ht
    have hl' := c.left (1-t) ⟨by linarith, by linarith⟩
    linarith

theorem Thin.swap {f g x} (h : Thin f g x) (c : Config f g x) : Thin g f x := by
  intro t ht hx
  rw [← c.comm _ ht]
  exact h _ ht hx

theorem Thin.reflect {f g x} (h : Thin f g x) (_c : Config f g x) :
    Thin (reflMap f) (reflMap g) (reflPts x) := by
  intro t ht hx he
  rw [reflPts_eq le_rfl (by decide), reflPts_eq (by decide) le_rfl,
    show 12-1 = 11 by rfl, show 12-11 = 1 by rfl] at hx
  rw [reflComp] at he
  apply h (1-t) (reflJ ht) _ (by linarith)
  rcases hx with hx | hx
  · right; linarith
  · left; linarith

theorem Bridge.swap {f g x} (h : Bridge f g x) (c : Config f g x) : Bridge g f x := by
  obtain ⟨u,v,hu,hv,⟨t,ht,he⟩,s,hs,hd⟩ := h
  refine ⟨u,v,hu,hv,⟨t,ht,?_⟩,s,hs,?_⟩
  · rw [← c.comm t ⟨hu.1.trans ht.1,ht.2.trans (c.unit 1 le_rfl (by decide)).2⟩]
    exact he
  · rw [← c.comm s ⟨(c.unit 11 (by decide) le_rfl).1.trans hs.1,hs.2.trans hv.2⟩]
    exact hd

theorem Bridge.unreflect {f g x} (h : Bridge (reflMap f) (reflMap g) (reflPts x))
    (_c : Config f g x) : Bridge f g x := by
  unfold Bridge at h
  rw [reflPts_eq le_rfl (by decide), reflPts_eq (by decide) le_rfl,
    show 12-1 = 11 by rfl, show 12-11 = 1 by rfl] at h
  obtain ⟨u,v,⟨hu,hu'⟩,⟨hv,hv'⟩,⟨t,⟨ht,ht'⟩,he⟩,s,⟨hs,hs'⟩,hd⟩ := h
  rw [reflComp] at he hd
  refine ⟨1-v,1-u,⟨?_,?_⟩,⟨?_,?_⟩,⟨1-s,⟨?_,?_⟩,?_⟩,1-t,⟨?_,?_⟩,?_⟩ <;> linarith

/-- Write H for the composition. On a left interval covering a right
witness z, take p with H(p) = z. Clipping H below at the right landmark
makes the second iterate equal to that landmark at the other endpoint.
Any zero of the clipped displacement necessarily avoids the clipped part. -/
theorem Bridge.cycle {f g x} (h : Bridge f g x) (c : Config f g x)
    (l : f (g (x 1)) = x 1) (r : f (g (x 11)) = x 11) : OuterCycle f g x := by
  obtain ⟨u,v,hu,hv,⟨t,ht,he⟩,z,hz,hd⟩ := h
  let H := fun s => f (g s)
  have ch : ContinuousOn H J := c.cf.comp c.cg c.mg
  have mh : MapsTo H J J := c.mf.comp c.mg
  have a := c.unit 1 le_rfl (by decide)
  have b := c.unit 11 (by decide) le_rfl
  have ab := c.xs (show 1 < 11 by decide)
  have sub : Icc t (x 1) ⊆ J := Icc_subset_Icc (hu.1.trans ht.1) a.2
  obtain ⟨p,hp,ep⟩ := intermediate_value_Icc' ht.2 (ch.mono sub)
    (show z ∈ Icc (H (x 1)) (H t) from
      ⟨l.trans_le (ab.le.trans hz.1), hz.2.trans he⟩)
  let k := fun s => max (x 11) (H s)
  have ck : ContinuousOn k J := continuousOn_const.sup ch
  have mk : MapsTo k J J := fun _ hs =>
    ⟨b.1.trans (le_max_left _ _), max_le b.2 (mh hs).2⟩
  have sub' : Icc p (x 1) ⊆ J := Icc_subset_Icc (sub hp).1 a.2
  have cd : ContinuousOn (fun s => H (k s) - s) (Icc p (x 1)) :=
    ((ch.comp ck mk).sub continuousOn_id).mono sub'
  have kp : k p = z := by simp only [k, ep, max_eq_right hz.1]
  have kx : k (x 1) = x 11 := by
    change max _ (f (g (x 1))) = _
    rw [l, max_eq_left ab.le]
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hp.2 cd
    (show (0 : ℝ) ∈ Icc (H (k p) - p) (H (k (x 1)) - x 1) by
      rw [kp, kx]
      exact ⟨sub_nonpos.mpr (hd.trans (ht.1.trans hp.1)),sub_nonneg.mpr (r.ge.trans' ab.le)⟩)
  have fix : H (k s) = s := sub_eq_zero.mp eq
  have high : x 11 < H s := by
    by_contra! hlow
    have ks : k s = x 11 := max_eq_left hlow
    rw [ks] at fix
    exact ab.not_ge ((r.symm.trans fix).trans_le hs.2)
  have low : s < x 1 := lt_of_le_of_ne hs.2 (by
    rintro rfl
    exact ab.asymm (high.trans_eq l))
  have ks : k s = H s := max_eq_right high.le
  rw [ks] at fix
  exact ⟨s,sub' hs,H s,mh (sub' hs),low,high,rfl,fix⟩

end ElevenCrossing
