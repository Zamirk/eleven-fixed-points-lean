import Baxter
import Five
import Nine
import Twelve
import Classification
import Subdivision

/-!
# Small fixed sets of the composition of commuting interval maps

This file assembles the lower bound and the eleven-point analysis.
It neither asserts nor rules out the existence of an eleven-point example.
-/

namespace ElevenCrossing

open Set OMA.S_mo_200568

variable {f g : ℝ → ℝ}
  (cf : ContinuousOn f J) (cg : ContinuousOn g J)
  (mf : MapsTo f J J) (mg : MapsTo g J J)
  (comm : ∀ t ∈ J, f (g t) = g (f t))
  (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))

include cf cg mf mg comm nc

/-- If the composition has a finite fixed set of size below thirteen,
its size must be eleven. In particular twelve is impossible. -/
theorem size_gap (finite : (fixComp f g).Finite) :
    (fixComp f g).ncard = 11 ∨ 13 ≤ (fixComp f g).ncard := by
  by_cases small : (fixComp f g).ncard ≤ 12
  · have ne : (fixComp f g).ncard ≠ 12 :=
      twelve baxter five nine f g cf cg mf mg comm nc finite
    obtain ⟨x, _, c, _, _, sub, _⟩ :=
      eleven_marks baxter five nine f g cf cg mf mg comm nc finite small
    have le := Set.ncard_le_ncard sub finite
    rw [ncard_marks11 c.xs] at le
    omega
  · omega

/-- The order data of any eleven-point example lie in three symmetry classes.
The two exterior gaps contain a pair of mutually covering intervals. -/
theorem eleven_classification (card : (fixComp f g).ncard = 11) :
    ∃ x w, Config f g x ∧ Thin f g x ∧ Realizes f g x w ∧
      w ∈ survivors ∧ Outcome f g x ∧ Constraint f g w ∧ OuterCycle f g x := by
  have fin : (fixComp f g).Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨x, w, c, thin, r, hw⟩ :=
    eleven baxter five nine f g cf cg mf mg comm nc fin card
  obtain ⟨mem, outcome, condition⟩ := classify11 c thin r hw
  exact ⟨x, w, c, thin, r, mem, outcome, condition,
    outcome.bridge.cycle c (c.marks 1 le_rfl (by decide)) (c.marks 11 (by decide) le_rfl)⟩

/-- Five intervals of positive length with pairwise disjoint interiors.
Each image contains the union of the five intervals. -/
theorem five_branches (card : (fixComp f g).ncard = 11) : FiveFold (f ∘ g) := by
  obtain ⟨_, _, _, _, _, _, o, _⟩ := eleven_classification cf cg mf mg comm nc card
  exact o.fold

/-- Finiteness of any one later fixed set leaves at most the third class,
which forces eleven adjacent covering intervals. -/
theorem finite_iterate_rigidity (card : (fixComp f g).ncard = 11)
    {n : ℕ} (hn : 2 ≤ n) (finite : {t | t ∈ J ∧ (f ∘ g)^[n] t = t}.Finite) :
    Horseshoe (f ∘ g) 11 ∧ ∃ x w, Config f g x ∧ Realizes f g x w ∧ w ∈ thirdClass := by
  obtain ⟨x, w, c, _, r, _, _, con, _⟩ := eleven_classification cf cg mf mg comm nc card
  rcases con with ⟨hw,hs,_⟩ | ⟨_,inf,_⟩
  · exact ⟨hs,x,w,c,r,hw⟩
  · exact (inf n hn (finite.subset fun _ ht => ⟨ht.1,ht.2.1⟩)).elim

/-- The order-independent alternative. The two properties can coexist. -/
theorem period_alternative (card : (fixComp f g).ncard = 11) :
    Horseshoe (f ∘ g) 11 ∨ Abundant (f ∘ g) := by
  obtain ⟨_, _, _, _, _, _, _, con, _⟩ := eleven_classification cf cg mf mg comm nc card
  exact con.imp (fun e => e.2.1) (fun e => e.2.1)

/-- If H has exactly eleven fixed points, H^n has at least 11^n for
every positive n. No finiteness hypothesis on later iterates is needed. -/
theorem iterate_bound (card : (fixComp f g).ncard = 11) (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset ℝ, S.card = 11^n ∧
      ∀ t ∈ S, t ∈ J ∧ (f ∘ g)^[n] t = t := by
  rcases period_alternative cf cg mf mg comm nc card with hs | inf
  · exact hs.count (cf.comp cg mg) (mf.comp mg) _
  by_cases he : n = 1
  · subst n
    have fin : (fixComp f g).Finite := Set.finite_of_ncard_ne_zero (by omega)
    rw [Set.ncard_eq_toFinset_card _ fin] at card
    refine ⟨fin.toFinset, by simpa using card, ?_⟩
    exact fun _ ht => fin.mem_toFinset.mp ht
  obtain ⟨S,sub,sz⟩ := (inf n (by omega)).exists_subset_card_eq (11^n)
  refine ⟨S,sz,?_⟩
  intro t ht
  have ht' := sub (show t ∈ (S : Set ℝ) from ht)
  exact ⟨ht'.1, ht'.2.1⟩

/-- The extra crossing sharpens the count to a two-term recurrence.
The base values are 11 and 133. The result also holds for infinite later fixed sets. -/
theorem strengthened_bound (card : (fixComp f g).ncard = 11) (n : ℕ) (hn : 0 < n) :
    ∃ S : Finset ℝ, S.card = guarantee n ∧
      ∀ t ∈ S, t ∈ J ∧ (f ∘ g)^[n] t = t := by
  obtain ⟨_, _, _, _, _, _, _, con, _⟩ := eleven_classification cf cg mf mg comm nc card
  rcases con with ⟨_, _, count⟩ | ⟨_, inf, _⟩
  · exact count n
  by_cases he : n = 1
  · subst n
    exact iterate_bound cf cg mf mg comm nc card 1 (by decide)
  obtain ⟨S,sub,sz⟩ := (inf n (by omega)).exists_subset_card_eq (guarantee n)
  refine ⟨S,sz,?_⟩
  intro t ht
  have ht' := sub (show t ∈ (S : Set ℝ) from ht)
  exact ⟨ht'.1, ht'.2.1⟩

/-- An explicit finite witness set for the square of the composition. -/
theorem square_bound (card : (fixComp f g).ncard = 11) :
    ∃ S : Finset ℝ, S.card = 133 ∧ ∀ t ∈ S, t ∈ J ∧ f (g (f (g t))) = t :=
  strengthened_bound cf cg mf mg comm nc card 2 (by decide)

/-- An explicit finite witness set for the third iterate. -/
theorem cube_bound (card : (fixComp f g).ncard = 11) :
    ∃ S : Finset ℝ, S.card = 1529 ∧ ∀ t ∈ S, t ∈ J ∧ (f ∘ g)^[3] t = t :=
  strengthened_bound cf cg mf mg comm nc card 3 (by decide)

/-- The composition must interchange two points straddling its entire fixed set.
The points in the two-cycle may be endpoints of the unit interval. -/
theorem exterior_cycle (card : (fixComp f g).ncard = 11) :
    ∃ a ∈ J, ∃ b ∈ J, a < b ∧ f (g a) = b ∧ f (g b) = a ∧
      ∀ t ∈ J, f (g t) = t → a < t ∧ t < b := by
  obtain ⟨x, _, c, thin, _, _, _, _, a, ha, b, hb, al, rb, ea, eb⟩ :=
    eleven_classification cf cg mf mg comm nc card
  refine ⟨a, ha, b, hb, al.trans ((c.xs (show 1 < 11 by decide)).trans rb), ea, eb, ?_⟩
  intro t ht e
  have left : x 1 ≤ t := le_of_not_gt fun h => thin _ ht (Or.inl h) e
  have right : t ≤ x 11 := le_of_not_gt fun h => thin _ ht (Or.inr h) e
  exact ⟨al.trans_le left, right.trans_lt rb⟩

/-- A fixed endpoint rules out all finite sizes below thirteen. -/
theorem endpoint_bound (finite : (fixComp f g).Finite)
    (edge : f (g 0) = 0 ∨ f (g 1) = 1) : 13 ≤ (fixComp f g).ncard := by
  rcases size_gap cf cg mf mg comm nc finite with h | h
  · obtain ⟨a, ha, b, hb, _, _, _, outer⟩ := exterior_cycle cf cg mf mg comm nc h
    rcases edge with l | r
    · exact ((outer 0 ⟨le_rfl, zero_le_one⟩ l).1.not_ge ha.1).elim
    · exact ((outer 1 ⟨zero_le_one, le_rfl⟩ r).2.not_ge hb.2).elim
  · exact h

/-- If any later fixed set has only finitely many components, the order
must come from the third class. The second alternative explicitly separates
the witnesses by points that do not return on the given iterate. -/
theorem component_alternative (card : (fixComp f g).ncard = 11) :
    (Horseshoe (f ∘ g) 11 ∧ ∃ x w, Config f g x ∧ Realizes f g x w ∧ w ∈ thirdClass) ∨
    SeparatedReturns (f ∘ g) := by
  obtain ⟨x, w, c, _, r, _, _, con, _⟩ := eleven_classification cf cg mf mg comm nc card
  rcases con with ⟨hw,hs,_⟩ | ⟨_,_,apart⟩
  · exact Or.inl ⟨hs,x,w,c,r,hw⟩
  · exact Or.inr apart

end ElevenCrossing
