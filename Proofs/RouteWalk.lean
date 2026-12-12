import Capture
import CrossingOrbit
import RouteOrder

/-! Allowed transitions between agreement points in the representative of C. -/
namespace ElevenCrossing.Coincidence
open Set
variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {m v z : ℝ}

abbrev inside (x : ℕ → ℝ) (i : ℕ) := Ioo (x i) (x (i+1))

theorem Track.from_left (b : Track f g x m v) (c : Config f g x)
    (hz : z ∈ Icc m (x 1)) (eq : z ∈ meet f g) :
    f z < x 1 ∨ f z ∈ inside x 2 := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have low := lt_of_not_ge fun w => (b.one _ ⟨le_of_not_gt h,w⟩).ne (next c eq).2
  exact ⟨low,lt_of_not_ge fun u => (b.three _
    ⟨u,b.leftCap _ hz⟩).ne (next c eq).2.symm⟩

theorem Track.from_two (b : Track f g x m v) (c : Config f g x)
    (no : Apart f g) (hz : z ∈ inside x 2) (eq : z ∈ meet f g) :
    f z ∈ inside x 4 ∨ f z ∈ inside x 5 := by
  have sub : z ∈ Icc (x 2) (x 3) := ⟨hz.1.le,hz.2.le⟩
  have h := next c eq
  have low : x 4 < f z := (b.f2 _ sub).lt_of_ne fun e =>
    (b.three _ ⟨(c.xs (show 3 < 4 by decide)).le.trans_eq e,e.ge⟩).ne h.2.symm
  have up : f z < x 6 := by
    refine lt_of_not_ge fun u => ?_
    rcases le_total (f z) (x 7) with d|d
    · exact (b.six _ ⟨u,d⟩).ne h.2.symm
    · exact (b.seven _ ⟨d,(b.F2 _ sub).le⟩).ne h.2.symm
  rcases lt_trichotomy (f z) (x 5) with a|a|a
  · exact Or.inl ⟨low,a⟩
  · rw [a] at h
    exact (no _ ⟨h.1,c.marks 5 (by decide) (by decide)⟩ h.2).elim
  · exact Or.inr ⟨a,up⟩

theorem Track.from_five (b : Track f g x m v) (c : Config f g x)
    (hz : z ∈ inside x 5) (eq : z ∈ meet f g) : x 11 < f z :=
  lt_of_not_ge fun h => (b.ten _ ⟨b.middle z ⟨hz.1.le,hz.2.le⟩,h⟩).ne (next c eq).2

theorem Track.drop (b : Track f g x m v) (c : Config f g x)
    (eq : z ∈ meet f g) (mem : z ∈ Icc m v) (jump : Jump f (x 1) (x 11) z) :
    x 11 < z ∧ f z < x 1 := by
  rcases jump with j|⟨a,d⟩
  · exact j
  · rcases b.from_left c ⟨mem.1,a.le⟩ eq with u|u
    · exact ((c.xs (show 1 < 11 by decide)).not_ge (d.le.trans u.le)).elim
    · exact ((c.xs (show 3 < 11 by decide)).not_ge (d.le.trans u.2.le)).elim

/-- Two possible segments, beginning in gap two, ending in the left exterior. -/
def Segment (x : ℕ → ℝ) (a b d e p q : ℝ) : Prop :=
  a ∈ inside x 2 ∧
  ((b ∈ inside x 5 ∧ x 11 < d ∧ e < x 1) ∨
   (b ∈ inside x 4 ∧ d ∈ inside x 8 ∧ e ∈ inside x 5 ∧ x 11 < p ∧ q < x 1))

theorem Segment.distinct_ends {a b d e p q : ℝ} (xs : StrictMono x)
    (h : Segment x a b d e p q) : e ≠ a := by
  rcases h with ⟨ha,⟨_,_,u⟩|⟨_,_,u,_⟩⟩
  · exact (u.trans ((xs (show 1 < 2 by decide)).trans ha.1)).ne
  · exact (ha.2.trans ((xs (show 3 < 5 by decide)).trans u.1)).ne.symm

def Repeated (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ B : ℕ, ∀ z ∈ meet f g, ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ k ≤ n+B ∧
    Segment x (f^[k] z) (f^[k+1] z) (f^[k+2] z) (f^[k+3] z) (f^[k+4] z) (f^[k+5] z)

theorem Track.segment (b : Track f g x m v) (c : Config f g x)
    (no : Apart f g) (r : Realizes f g x [3,4,7,8,11,10,9,6,5,2,1])
    (a : ℕ → ℝ) (meetAt : ∀ i, a i ∈ meet f g)
    (step : ∀ i, a (i+1) = f (a i))
    {k : ℕ} (start : a k ∈ inside x 2) (mem : a k ∈ Icc m v) :
    Segment x (a k) (a (k+1)) (a (k+2)) (a (k+3)) (a (k+4)) (a (k+5)) := by
  have held (i : ℕ) : a (k+i) ∈ Icc m v := by
    induction i with
    | zero => exact mem
    | succ i ih =>
      rw [← Nat.add_assoc,step]
      exact b.stay ih
  have last (i : ℕ) (u : a (k+i) ∈ inside x 5) :
      x 11 < a (k+i+1) ∧ a (k+i+1+1) < x 1 := by
    have high := b.from_five c u (meetAt _)
    rw [←step] at high
    have jump := b.toTrap.from_right c (meetAt _) high (held (i+1)).2
    have low := (b.drop c (meetAt _) (held (i+1)) jump).2
    rw [←step] at low
    exact ⟨high,low⟩
  refine ⟨start,?_⟩
  have options := b.from_two c no start (meetAt k)
  rw [←step] at options
  rcases options with first|first
  · have second := b.from_four c ⟨first.1.le,first.2.le⟩ (meetAt (k+1))
    rw [←step] at second
    have third := b.from_eight c no r ⟨second.1.le,second.2.le⟩ (meetAt (k+2))
    rw [←step] at third
    exact Or.inr ⟨first,second,third,last 3 third⟩
  · exact Or.inl ⟨first,last 1 first⟩

theorem Track.repeated (b : Track f g x m v) (c : Config f g x)
    (no : Apart f g) (r : Realizes f g x [3,4,7,8,11,10,9,6,5,2,1])
    (entry : Enters f g (x 1) (x 11)) : Repeated f g x := by
  obtain ⟨N,ent⟩ := entry
  obtain ⟨B,h⟩ := b.toTrap.recurrence c no
  refine ⟨N+2*B+1,?_⟩
  intro z hz n
  let a := fun i : ℕ => f^[i] z
  have step (i : ℕ) : a (i+1) = f (a i) := Function.iterate_succ_apply' _ _ _
  have meets (i : ℕ) : a i ∈ meet f g := orbit_meet c hz i
  obtain ⟨s,hs,us⟩ := ent z hz
  have base : a s ∈ Icc m v := by
    rw [←b.core]
    exact covers c ⟨us.1.le,us.2.le⟩
  have held (i : ℕ) (hi : s ≤ i) : a i ∈ Icc m v := by
    induction i,hi using Nat.le_induction with
    | base => exact base
    | succ i _ ih => rw [step]; exact b.stay ih
  have fall (j : ℕ) : ∃ k, s+j ≤ k ∧ k ≤ s+j+B ∧ x 11 < a k ∧ a (k+1) < x 1 := by
    obtain ⟨u,lo,hi,jump⟩ := h _ ⟨meets s,by rw [b.core]; exact base⟩ j
    rw [show f^[u] (a s) = a (u+s) from (Function.iterate_add_apply f u s z).symm] at jump
    refine ⟨u+s,by omega,by omega,?_⟩
    rw [step]
    exact b.drop c (meets _) (held _ (by omega)) jump
  obtain ⟨i,li,ui,_,small⟩ := fall n
  obtain ⟨j,lj,uj,big,_⟩ := fall (n+B+1)
  have hits : ∃ k, i+1 ≤ k ∧ k ≤ j ∧ a k ∈ inside x 2 := by
    by_contra fail
    have stays (k : ℕ) (lo : i+1 ≤ k) (up : k ≤ j) : a k < x 1 := by
      induction k,lo using Nat.le_induction with
      | base => exact small
      | succ k hlow ih =>
        rw [step]
        exact (b.from_left c ⟨(held k (by omega)).1,(ih (by omega)).le⟩
          (meets k)).resolve_right fun u => fail ⟨k+1,by omega,up,by rw [step];exact u⟩
    exact (c.xs (show 1 < 11 by decide)).not_ge (big.le.trans (stays j (by omega) le_rfl).le)
  obtain ⟨k,lo,hi,u⟩ := hits
  exact ⟨k,by omega,by omega,b.segment c no r a meets step u (held k (by omega))⟩

end ElevenCrossing.Coincidence
