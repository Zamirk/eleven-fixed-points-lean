import MainResult

/-!
# Simultaneous returns in a second interval

The two coordinates of the path (f(t),g(t)) cannot cross a marked
corner one at a time if their one-sided ranges are covered by a
gap on which the composite attains the marked level only once.
-/
open Set OMA.S_mo_200568
namespace ElevenCrossing.Joint

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {a b d l r m n : ℝ}

def side (up : Bool) (z v : ℝ) : ℝ := if up then v - z else z - v

def Gate (p : ℝ → ℝ) (up : Bool) (a b d l r : ℝ) : Prop :=
  ∀ t ∈ Icc l r, 0 ≤ side up (p d) (p t) → p t ∈ p '' Icc a b

theorem upper (A : Band f a b m n) {u v} (B : Band f l r u v)
    (e : d ∈ Icc a b) (hi : v ≤ n) : Gate f true a b d l r := by
  intro t ht pos
  rw [A.image]
  exact ⟨le_trans (A.boundL (t := d) rfl e.1 e.2) (sub_nonneg.mp pos),
    le_trans (B.boundR rfl ht.1 ht.2) hi⟩

theorem lower (A : Band f a b m n) {u v} (B : Band f l r u v)
    (e : d ∈ Icc a b) (lo : m ≤ u) : Gate f false a b d l r := by
  intro t ht pos
  rw [A.image]
  exact ⟨le_trans lo (B.boundL rfl ht.1 ht.2),
    le_trans (sub_nonneg.mp pos) (A.boundR rfl e.1 e.2)⟩

def level (f g : ℝ → ℝ) (i j : Bool) (d t : ℝ) :=
  min (side i (f d) (f t)) (side j (g d) (g t))

theorem joint (c : Config f g x)
    (U : Icc a b ⊆ J) (V : Icc l r ⊆ J) (ord : l ≤ r)
    (ed : d ∈ Icc a b)
    (unique : ∀ s ∈ Icc a b, f (g s) = f (g d) → s = d)
    {i j : Bool} (one : Gate f i a b d l r) (two : Gate g j a b d l r)
    (change : (level f g i j d l < 0 ∧ 0 < level f g i j d r) ∨
              (level f g i j d r < 0 ∧ 0 < level f g i j d l)) :
    ∃ t ∈ Ioo l r, f t = f d ∧ g t = g d := by
  have ci : ContinuousOn (fun t => side i (f d) (f t)) (Icc l r) := by
    cases i
    · exact continuousOn_const.sub (c.cf.mono V)
    · exact (c.cf.mono V).sub continuousOn_const
  have cj : ContinuousOn (fun t => side j (g d) (g t)) (Icc l r) := by
    cases j
    · exact continuousOn_const.sub (c.cg.mono V)
    · exact (c.cg.mono V).sub continuousOn_const
  have cont : ContinuousOn (level f g i j d) (Icc l r) := ci.inf cj
  have zero : ∃ t ∈ Ioo l r, level f g i j d t = 0 := by
    rcases change with ch|ch
    · obtain ⟨t,ht,eq⟩ := intermediate_value_Icc ord cont ⟨ch.1.le,ch.2.le⟩
      exact ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; exact ch.1.ne eq),
        ht.2.lt_of_ne (by rintro rfl; exact ch.2.ne' eq)⟩,eq⟩
    · obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' ord cont ⟨ch.1.le,ch.2.le⟩
      exact ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; exact ch.2.ne' eq),
        ht.2.lt_of_ne (by rintro rfl; exact ch.1.ne eq)⟩,eq⟩
  obtain ⟨t,ht,eq⟩ := zero
  have h := Ioo_subset_Icc_self ht
  have both := le_min_iff.mp (show 0 ≤ min (side i (f d) (f t)) (side j (g d) (g t)) from eq.ge)
  have he : f (g t) = f (g d) := by
    unfold level at eq
    rcases le_total (side i (f d) (f t)) (side j (g d) (g t)) with hx|hx
    · rw [min_eq_left hx] at eq
      have et : f t = f d := by
        cases i <;> simp [side] at eq <;> first | exact sub_eq_zero.mp eq | exact (sub_eq_zero.mp eq).symm
      rw [c.comm t (V h), et, ← c.comm d (U ed)]
    · rw [min_eq_right hx] at eq
      have et : g t = g d := by
        cases j <;> simp [side] at eq <;> first | exact sub_eq_zero.mp eq | exact (sub_eq_zero.mp eq).symm
      rw [et]
  obtain ⟨s,hs,es⟩ := one t h both.1
  obtain ⟨u,hu,eu⟩ := two t h both.2
  have hs' : s = d := unique s hs (by rw [c.comm s (U hs),es,← c.comm t (V h),he])
  have hu' : u = d := unique u hu (by rw [eu,he])
  exact ⟨t,ht,es.symm.trans (congrArg f hs'),eu.symm.trans (congrArg g hu')⟩

def Repeat (f g : ℝ → ℝ) (x : ℕ → ℝ) (target gap : ℕ) : Prop :=
  ∃ t ∈ Ioo (x gap) (x (gap+1)), f t = f (x target) ∧ g t = g (x target)

end ElevenCrossing.Joint
