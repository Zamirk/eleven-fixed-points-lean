import RouteRanges

/-! In the third case the common orbit must cross the whole fixed set
in a single step, with bounded gaps between such steps. -/
open Set OMA.S_mo_200568
namespace ElevenCrossing.Coincidence

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {m v z : ℝ}

/-- The input and output lie on opposite exterior sides. -/
def Jump (f : ℝ → ℝ) (l r z : ℝ) : Prop :=
  (r < z ∧ f z < l) ∨ (z < l ∧ r < f z)

/-- The bound may depend on the pair of maps. It is independent of
the initial coincidence and the time from which we start looking. -/
def Recurs (f g : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ B : ℕ, ∀ z ∈ meet f g ∩ (f ∘ g) '' Icc l r, ∀ n : ℕ,
    ∃ k : ℕ, n ≤ k ∧ k ≤ n+B ∧ Jump f l r (f^[k] z)

theorem Trap.from_right (h : Trap f g x m v) (c : Config f g x)
    (hz : z ∈ meet f g) (lo : x 11 < z) (up : z ≤ v) :
    Jump f (x 1) (x 11) z := by
  refine Or.inl ⟨lo,lt_of_not_ge ?_⟩
  intro low
  exact (h.one _ ⟨low,h.far z ⟨lo.le,up⟩⟩).ne (next c hz).2

theorem Trap.fall (h : Trap f g x m v) (c : Config f g x)
    (hz : z ∈ meet f g) (mem : z ∈ Icc m v) (lt : f (g z) < z) :
    Jump f (x 1) (x 11) z ∨ Jump f (x 1) (x 11) (f z) := by
  have up (i : ℕ) (lo : 1 ≤ i) (hi : i < 11) (even : i % 2 = 0)
      (inGap : z ∈ Icc (x i) (x (i+1))) : False := by
    have q := c.sg i lo hi z inGap
    rw [if_pos even] at q
    exact lt.not_ge q
  rcases le_total z (x 1) with a|a
  · exact (lt.not_ge (c.left _ ⟨hz.1.1,a⟩)).elim
  rcases le_total z (x 2) with b|b
  · exact ((h.one z ⟨a,b⟩).ne hz.2).elim
  rcases le_total z (x 3) with d|d
  · exact (up 2 (by decide) (by decide) (by decide) ⟨b,d⟩).elim
  rcases le_total z (x 4) with e|e
  · exact ((h.three z ⟨d,e⟩).ne hz.2.symm).elim
  rcases le_total z (x 5) with p|p
  · exact (up 4 (by decide) (by decide) (by decide) ⟨e,p⟩).elim
  rcases le_total z (x 6) with q|q
  · have jump : x 11 < f z := by
      exact lt_of_not_ge fun r => (h.ten _ ⟨h.middle z ⟨p,q⟩,r⟩).ne (next c hz).2
    exact Or.inr (h.from_right c (next c hz) jump (h.stay mem).2)
  rcases le_total z (x 7) with r|r
  · exact (up 6 (by decide) (by decide) (by decide) ⟨q,r⟩).elim
  rcases le_total z (x 8) with s|s
  · exact ((h.seven z ⟨r,s⟩).ne hz.2.symm).elim
  rcases le_total z (x 9) with t|t
  · exact (up 8 (by decide) (by decide) (by decide) ⟨s,t⟩).elim
  rcases le_total z (x 10) with u|u
  · exact ((h.nine z ⟨t,u⟩).ne hz.2).elim
  rcases lt_or_ge (x 11) z with w|w
  · exact Or.inl (h.from_right c hz w mem.2)
  · exact ((h.ten z ⟨u,w⟩).ne hz.2).elim

theorem displacement (c : Config f g x) (no : Apart f g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ meet f g, ε ≤ |f (g z) - z| := by
  by_cases ne : (meet f g).Nonempty
  · have comp : IsCompact {p : J | f p = g p} :=
      (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp c.cf)
        (continuousOn_iff_continuous_domRestrict.mp c.cg)).isCompact
    obtain ⟨z,hz⟩ := ne
    have cont : Continuous (fun p : J => |f (g p) - p.val|) :=
      ((continuousOn_iff_continuous_domRestrict.mp (c.cf.comp c.cg c.mg)).sub
        continuous_subtype_val).abs
    obtain ⟨y,hy,least⟩ := comp.exists_isMinOn
      ⟨⟨z,hz.1⟩,hz.2⟩ cont.continuousOn
    have pos : 0 < |f (g y) - y.val| :=
      abs_pos.mpr (sub_ne_zero.mpr fun eq => no _ ⟨y.property,eq⟩ hy)
    exact ⟨_,pos,fun z hz => least (a := ⟨z,hz.1⟩) hz.2⟩
  · exact ⟨1,one_pos,fun z hz => (ne ⟨z,hz⟩).elim⟩

theorem Trap.recurrence (h : Trap f g x m v) (c : Config f g x)
    (no : Apart f g) : Recurs f g (x 1) (x 11) := by
  obtain ⟨ε,pos,lower⟩ := displacement c no
  obtain ⟨N,hn⟩ := exists_nat_gt (1/ε)
  have bound : 1 < (N : ℝ) * ε := (div_lt_iff₀ pos).mp hn
  refine ⟨2*N,?_⟩
  rintro z ⟨hz,i,hi,rfl⟩ n
  let a := fun k : ℕ => f^[k] ((f ∘ g) i)
  have mem (k : ℕ) : a k ∈ meet f g := orbit_meet c hz k
  have held (k : ℕ) : a k ∈ Icc m v := h.stay.iterate k (h.start hi)
  have step (k : ℕ) : a (k+1) = f (a k) := Function.iterate_succ_apply' f k _
  by_contra fail
  have avoid (j : ℕ) (lo : n ≤ j) (up : j ≤ n+2*N) : ¬ Jump f (x 1) (x 11) (a j) :=
    fun ok => fail ⟨j,lo,up,ok⟩
  have growth (k : ℕ) (hk : k ≤ N) : (k : ℝ)*ε ≤ a (n+2*k) := by
    induction k with
    | zero =>
      simpa using (mem n).1.1
    | succ k ih =>
      let j := n+2*k
      have jlo : n ≤ j := by unfold j; omega
      have jhi : j+1 ≤ n+2*N := by unfold j; omega
      have nonneg : 0 ≤ f (g (a j)) - a j := by
        apply sub_nonneg.mpr
        apply le_of_not_gt
        intro down
        rcases h.fall c (mem j) (held j) down with bad|bad
        · exact avoid j jlo (by omega) bad
        · exact avoid (j+1) (by omega) jhi ((step j).symm ▸ bad)
      have inc := lower _ (mem j)
      rw [abs_of_nonneg nonneg,←(mem j).2,←step j,←step (j+1)] at inc
      have prev : (k : ℝ)*ε ≤ a j := ih (by omega)
      rw [show n+2*(k+1) = j+1+1 by unfold j; omega,Nat.cast_succ,add_mul,one_mul]
      linarith
  exact bound.not_ge ((growth N le_rfl).trans (mem _).1.2)

end ElevenCrossing.Coincidence
