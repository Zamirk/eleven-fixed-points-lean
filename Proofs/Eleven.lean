import Reduction
import Words

/-!
# Eleven crossings determine a word on eleven ranks

The small-case argument follows the reduction by @UlteriorAI in
https://github.com/lefttosolve2/open-math-agents/pull/126548 (Apache 2.0).
We apply its interval obstructions without a bound on the number of
touching fixed points. For eleven ranks we grow the word backwards and
test Baxter and Joichi's rule after each extension.
-/

namespace ElevenCrossing

open Set OMA.R_mo_200568_R1

/-- All 66 possible words before reflection or interchange of the maps. -/
def candidates11 : List (List ℕ) :=
  [[11, 10, 5, 6, 7, 8, 9, 4, 3, 2, 1],
    [5, 6, 11, 10, 7, 8, 9, 4, 3, 2, 1],
    [7, 6, 5, 8, 11, 10, 9, 4, 3, 2, 1],
    [5, 6, 7, 8, 11, 10, 9, 4, 3, 2, 1],
    [9, 8, 5, 6, 7, 10, 11, 4, 3, 2, 1],
    [5, 6, 9, 8, 7, 10, 11, 4, 3, 2, 1],
    [7, 6, 5, 8, 9, 10, 11, 4, 3, 2, 1],
    [5, 6, 7, 8, 9, 10, 11, 4, 3, 2, 1],
    [3, 4, 11, 10, 7, 8, 9, 6, 5, 2, 1],
    [3, 4, 7, 8, 11, 10, 9, 6, 5, 2, 1],
    [3, 4, 9, 8, 7, 10, 11, 6, 5, 2, 1],
    [3, 4, 7, 8, 9, 10, 11, 6, 5, 2, 1],
    [11, 10, 9, 8, 3, 4, 5, 6, 7, 2, 1],
    [9, 10, 11, 8, 3, 4, 5, 6, 7, 2, 1],
    [3, 4, 11, 10, 9, 8, 5, 6, 7, 2, 1],
    [3, 4, 9, 10, 11, 8, 5, 6, 7, 2, 1],
    [9, 8, 5, 6, 7, 4, 3, 10, 11, 2, 1],
    [5, 6, 9, 8, 7, 4, 3, 10, 11, 2, 1],
    [7, 6, 5, 8, 9, 4, 3, 10, 11, 2, 1],
    [5, 6, 7, 8, 9, 4, 3, 10, 11, 2, 1],
    [9, 8, 7, 6, 3, 4, 5, 10, 11, 2, 1],
    [7, 8, 9, 6, 3, 4, 5, 10, 11, 2, 1],
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 2, 1],
    [11, 10, 5, 6, 7, 8, 9, 4, 1, 2, 3],
    [5, 6, 11, 10, 7, 8, 9, 4, 1, 2, 3],
    [7, 6, 5, 8, 11, 10, 9, 4, 1, 2, 3],
    [5, 6, 7, 8, 11, 10, 9, 4, 1, 2, 3],
    [9, 8, 5, 6, 7, 10, 11, 4, 1, 2, 3],
    [5, 6, 9, 8, 7, 10, 11, 4, 1, 2, 3],
    [7, 6, 5, 8, 9, 10, 11, 4, 1, 2, 3],
    [5, 6, 7, 8, 9, 10, 11, 4, 1, 2, 3],
    [11, 10, 1, 2, 7, 8, 9, 6, 5, 4, 3],
    [9, 8, 1, 2, 7, 10, 11, 6, 5, 4, 3],
    [11, 10, 9, 8, 1, 2, 5, 6, 7, 4, 3],
    [9, 10, 11, 8, 1, 2, 5, 6, 7, 4, 3],
    [11, 10, 1, 2, 9, 8, 5, 6, 7, 4, 3],
    [9, 8, 7, 6, 1, 2, 5, 10, 11, 4, 3],
    [7, 8, 9, 6, 1, 2, 5, 10, 11, 4, 3],
    [11, 10, 1, 2, 7, 8, 9, 6, 3, 4, 5],
    [9, 8, 1, 2, 7, 10, 11, 6, 3, 4, 5],
    [11, 10, 9, 8, 3, 2, 1, 4, 7, 6, 5],
    [9, 10, 11, 8, 3, 2, 1, 4, 7, 6, 5],
    [11, 10, 9, 8, 1, 2, 3, 4, 7, 6, 5],
    [9, 10, 11, 8, 1, 2, 3, 4, 7, 6, 5],
    [11, 10, 1, 2, 9, 8, 3, 4, 7, 6, 5],
    [11, 10, 9, 8, 3, 4, 5, 2, 1, 6, 7],
    [9, 10, 11, 8, 3, 4, 5, 2, 1, 6, 7],
    [3, 4, 11, 10, 9, 8, 5, 2, 1, 6, 7],
    [3, 4, 9, 10, 11, 8, 5, 2, 1, 6, 7],
    [11, 10, 9, 8, 1, 2, 5, 4, 3, 6, 7],
    [9, 10, 11, 8, 1, 2, 5, 4, 3, 6, 7],
    [11, 10, 1, 2, 9, 8, 5, 4, 3, 6, 7],
    [11, 10, 9, 8, 3, 2, 1, 4, 5, 6, 7],
    [9, 10, 11, 8, 3, 2, 1, 4, 5, 6, 7],
    [11, 10, 9, 8, 1, 2, 3, 4, 5, 6, 7],
    [9, 10, 11, 8, 1, 2, 3, 4, 5, 6, 7],
    [11, 10, 1, 2, 9, 8, 3, 4, 5, 6, 7],
    [11, 10, 5, 6, 7, 4, 3, 2, 1, 8, 9],
    [5, 6, 11, 10, 7, 4, 3, 2, 1, 8, 9],
    [11, 10, 7, 6, 3, 4, 5, 2, 1, 8, 9],
    [11, 10, 5, 6, 7, 4, 1, 2, 3, 8, 9],
    [5, 6, 11, 10, 7, 4, 1, 2, 3, 8, 9],
    [11, 10, 7, 6, 1, 2, 5, 4, 3, 8, 9],
    [11, 10, 7, 6, 3, 2, 1, 4, 5, 8, 9],
    [11, 10, 7, 6, 1, 2, 3, 4, 5, 8, 9],
    [11, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9]]

/-- At each step every rank strictly between adjacent values must already
appear in the suffix if the left index is even. For an odd index, no such
rank can occur there. -/
private def adjacent (i k : ℕ) (tail : List ℕ) : Bool :=
  match tail with
  | [] => true
  | a :: _ =>
    (List.range' (min k a + 1) (max k a - (min k a + 1))).all fun j =>
      decide (if i % 2 = 0 then j ∈ tail else j ∉ tail)

/-- Append ranks on the left, processing position 11 first. -/
private def suffixes : ℕ → List (List ℕ)
  | 0 => [[]]
  | r+1 =>
    let i := 11-r
    (suffixes r).flatMap fun tail =>
      (((List.range' 1 11).filter fun k =>
        decide (k%2 = i%2 ∧ k ≠ i ∧ k ∉ tail) && adjacent i k tail).map
          fun k => k :: tail)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
private theorem generated : suffixes 11 = candidates11 := by decide +kernel

private theorem in_segment {a j n : ℕ} : j ∈ List.range' a n ↔ a ≤ j ∧ j < a+n := by
  simp only [List.mem_range', one_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨j-a, by omega, by omega⟩

private theorem in_ranks {n j : ℕ} : j ∈ List.range' 1 n ↔ 1 ≤ j ∧ j ≤ n := by
  rw [in_segment]
  omega

private theorem adjacent_ok (p : ℕ → ℕ)
    (bounds : ∀ i ∈ List.range' 1 11, p i ∈ List.range' 1 11 ∧ p i % 2 = i % 2 ∧ p i ≠ i)
    (surj : SurjOn p (Icc 1 11) (Icc 1 11))
    (between : ∀ i j, 1 ≤ i → i < 11 → 1 ≤ j → j ≤ 11 →
      min (p i) (p (i+1)) < p j → p j < max (p i) (p (i+1)) →
      if i % 2 = 0 then i+1 < j else j < i)
    (i r : ℕ) (lo : 1 ≤ i) (eq : i+r = 11) :
    adjacent i (p i) ((List.range' (i+1) r).map p) = true := by
  generalize he : (List.range' (i+1) r).map p = tail
  cases tail with
  | nil => rfl
  | cons a rest =>
    have ae : a = p (i+1) ∧ i < 11 := by
      cases r with
      | zero => simp at he
      | succ r =>
        rw [List.range'_succ,List.map_cons,List.cons.injEq] at he
        exact ⟨he.1.symm, by omega⟩
    obtain ⟨rfl, lt⟩ := ae
    simp only [adjacent, List.all_eq_true, decide_eq_true_eq]
    rw [← he]
    intro k hk
    have h₁ := in_ranks.mp (bounds i (in_ranks.mpr ⟨lo,lt.le⟩)).1
    have h₂ := in_ranks.mp (bounds (i+1) (in_ranks.mpr ⟨by omega, lt⟩)).1
    have hk' := in_segment.mp hk
    have low : min (p i) (p (i+1)) < k := by omega
    have high : k < max (p i) (p (i+1)) := by omega
    split
    · rename_i even
      obtain ⟨j, ⟨a,b⟩, rfl⟩ := surj (show k ∈ Icc 1 11 from ⟨by omega,by omega⟩)
      have h := between i j lo lt a b low high
      rw [if_pos even] at h
      exact List.mem_map.mpr ⟨j, in_segment.mpr ⟨by omega,by omega⟩, rfl⟩
    · rename_i odd
      intro hk
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
      have h' := in_segment.mp hj
      have h := between i j lo lt (by omega) (by omega) low high
      rw [if_neg odd] at h
      omega

private theorem in_suffixes (p : ℕ → ℕ)
    (bounds : ∀ i ∈ List.range' 1 11, p i ∈ List.range' 1 11 ∧ p i % 2 = i % 2 ∧ p i ≠ i)
    (inj : InjOn p (Icc 1 11))
    (between : ∀ i j, 1 ≤ i → i < 11 → 1 ≤ j → j ≤ 11 →
      min (p i) (p (i+1)) < p j → p j < max (p i) (p (i+1)) →
      if i % 2 = 0 then i+1 < j else j < i)
    (i r : ℕ) (lo : 1 ≤ i) (eq : i+r = 12) :
    ((List.range' i r).map p) ∈ suffixes r := by
  have sub : p '' Icc 1 11 ⊆ Icc 1 11 := by
    rintro _ ⟨j,hj,rfl⟩
    exact in_ranks.mp (bounds j (in_ranks.mpr hj)).1
  have surj : SurjOn p (Icc 1 11) (Icc 1 11) :=
    (Set.eq_of_subset_of_ncard_le sub inj.ncard_image.ge (Set.finite_Icc _ _)).ge
  induction r generalizing i with
  | zero => simp [suffixes]
  | succ r ih =>
    rw [List.range'_succ, List.map_cons, suffixes, show 11-r = i by omega]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨hp, par, ne⟩ := bounds i (in_ranks.mpr ⟨lo,by omega⟩)
    refine ⟨(List.range' (i+1) r).map p, ih (i+1) (by omega) (by omega),
      p i, ⟨hp, ⟨par,ne,?_⟩, adjacent_ok p bounds surj between i r lo (by omega)⟩, rfl⟩
    intro hy
    obtain ⟨j, hj, hj'⟩ := List.mem_map.mp hy
    have hh := in_segment.mp hj
    have := inj (show j ∈ Icc 1 11 from ⟨by omega,by omega⟩)
      (show i ∈ Icc 1 11 from ⟨lo,by omega⟩) hj'
    omega

/-- The first eleven positive ranks, viewed as a subset of the interval. -/
def marks11 (x : ℕ → ℝ) : Set ℝ := Set.range (fun j : Fin 11 => x (j.val+1))

theorem ncard_marks11 {x : ℕ → ℝ} (xs : StrictMono x) : (marks11 x).ncard = 11 := by
  have yi : Function.Injective (fun j : Fin 11 => x (j.val+1)) := by
    intro a b he
    have h : a.val+1 = b.val+1 := xs.injective he
    exact Fin.ext (by omega)
  rw [marks11, Set.ncard_range_of_injective yi, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- At most twelve fixed points force exactly eleven marked crossings.
Their set is invariant under the first map. -/
theorem eleven_marks (baxter : H1) (five : H2) (nine : H3) (f g : ℝ → ℝ)
    (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (comm : ∀ t ∈ J, f (g t) = g (f t))
    (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))
    (finite : (OMA.S_mo_200568.fixComp f g).Finite)
    (card : (OMA.S_mo_200568.fixComp f g).ncard ≤ 12) :
    ∃ x w, Config f g x ∧ Realizes f g x w ∧ w ∈ candidates11 ∧
      marks11 x ⊆ OMA.S_mo_200568.fixComp f g ∧ MapsTo f (marks11 x) (marks11 x) := by
  obtain ⟨m, x, p, xs, cap, inj, data, signs, left, right, between⟩ :=
    baxter f g cf cg mf mg comm finite
  generalize hn : 2*m+1 = n at cap inj data signs right between
  let w := (List.range' 1 n).map p
  have bounds : ∀ i ∈ List.range' 1 n, p i ∈ List.range' 1 n ∧ p i % 2 = i % 2 ∧ p i ≠ i := by
    intro i hi
    obtain ⟨h1,h2⟩ := in_ranks.mp hi
    obtain ⟨hu,lo,up,par,fe,_,he⟩ := data i h1 h2
    refine ⟨in_ranks.mpr ⟨lo,up⟩, par, ?_⟩
    intro e
    rw [e] at fe
    rw [comm _ hu, fe] at he
    exact nc _ hu ⟨fe,he⟩
  have nd : w.Nodup := List.Nodup.map_on (fun _ hi _ hj eq =>
    inj (in_ranks.mp hi) (in_ranks.mp hj) eq) (List.nodup_range' _)
  have unit (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) := (data j h1 h2).1
  have words (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
      x j ∈ Icc (0:ℝ) 1 ∧ f (x j) = x (w.getD (j-1) 0) ∧ g (x j) = x (w.idxOf j + 1) := by
    obtain ⟨hu, _, _, _, hf, hg, _⟩ := data j h1 h2
    exact ⟨hu, by simpa only [w, word_at p j h1 h2] using hf, hg⟩
  by_cases hn11 : n = 11
  · subst hn11
    refine ⟨x, w, ⟨cf,cg,mf,mg,comm,nc,xs,unit,signs,left,right⟩, ?_, ?_, ?_, ?_⟩
    · exact fun i hi hu => (words i hi hu).2
    · rw [← generated]
      exact in_suffixes p bounds inj between 1 11 (by decide) (by decide)
    · rintro _ ⟨j,rfl⟩
      obtain ⟨hu, _, _, _, _, _, he⟩ := data (j.val+1) (by omega) (by omega)
      exact ⟨hu,he⟩
    · rintro _ ⟨j,rfl⟩
      obtain ⟨_, lo, hi, _, hf, _, _⟩ := data (j.val+1) (by omega) (by omega)
      refine ⟨⟨p (j.val+1)-1, by omega⟩, ?_⟩
      change x (p (j.val+1)-1+1) = f (x (j.val+1))
      rw [hf, Nat.sub_add_cancel lo]
  exfalso
  have hn' : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 := by omega
  have witnessed (P Q : List ℕ) (hw : w = P)
      (inverse : ∀ j, 1 ≤ j → j ≤ n → P.idxOf j + 1 = Q.getD (j-1) 0) :
      (∀ j, 1 ≤ j → j ≤ n → f (x j) = x (P.getD (j-1) 0)) ∧
      (∀ j, 1 ≤ j → j ≤ n → g (x j) = x (Q.getD (j-1) 0)) := by
    constructor
    · intro j h1 h2
      simpa only [hw] using (words j h1 h2).2.1
    · intro j h1 h2
      simpa only [hw, inverse j h1 h2] using (words j h1 h2).2.2
  have comm' : ∀ t ∈ Icc (0:ℝ) 1, g (f t) = f (g t) := fun t ht => (comm t ht).symm
  have signs' (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) (t : ℝ) (ht : t ∈ Icc (x i) (x (i+1))) :
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    have hu : t ∈ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (unit i h1 h2.le).1 (unit (i+1) (by omega) (by omega)).2 ht
    rw [← comm t hu]
    exact signs i h1 h2 t ht
  have never : ¬ ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
    rintro ⟨t,ht,h⟩
    exact nc t ht h
  rcases classify p hn' bounds nd between with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · exact never (five f g cf cg mf mg comm finite w hw x xs words signs left right)
  · change w ∈ ([[7, 6, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 2, 1]] : List (List ℕ)) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw
    · obtain ⟨fa,ga⟩ := witnessed [7, 6, 1, 2, 3, 4, 5] [3, 4, 5, 6, 7, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact seven_crossing_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [3, 4, 5, 6, 7, 2, 1] [7, 6, 1, 2, 3, 4, 5] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact seven_crossing_obstruction g f x xs unit cg cf comm' ga fa signs'
  · change w ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1], [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1], [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1], [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3], [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1], [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3], [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1]] : List (List ℕ)) ++ [[3, 4, 5, 6, 7, 8, 9, 2, 1], [9, 8, 1, 2, 3, 4, 5, 6, 7], [7, 8, 9, 6, 3, 4, 5, 2, 1], [9, 8, 5, 6, 7, 4, 1, 2, 3]] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact never (nine f g cf cg mf mg comm finite w hw x xs words signs left right)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw
    · obtain ⟨fa,ga⟩ := witnessed [3, 4, 5, 6, 7, 8, 9, 2, 1] [9, 8, 1, 2, 3, 4, 5, 6, 7] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_shift_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [9, 8, 1, 2, 3, 4, 5, 6, 7] [3, 4, 5, 6, 7, 8, 9, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_shift_obstruction g f x xs unit cg cf comm' ga fa signs'
    · obtain ⟨fa,ga⟩ := witnessed [7, 8, 9, 6, 3, 4, 5, 2, 1] [9, 8, 5, 6, 7, 4, 1, 2, 3] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_middle_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [9, 8, 5, 6, 7, 4, 1, 2, 3] [7, 8, 9, 6, 3, 4, 5, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_middle_obstruction g f x xs unit cg cf comm' ga fa signs'

/-- With eleven composite fixed points, each must be a crossing, and the
permutation of their ranks occurs in the explicit list above. -/
theorem eleven (baxter : H1) (five : H2) (nine : H3) (f g : ℝ → ℝ)
    (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (comm : ∀ t ∈ J, f (g t) = g (f t))
    (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))
    (finite : (OMA.S_mo_200568.fixComp f g).Finite)
    (card : (OMA.S_mo_200568.fixComp f g).ncard = 11) :
    ∃ x w, Config f g x ∧ Thin f g x ∧ Realizes f g x w ∧ w ∈ candidates11 := by
  obtain ⟨x,w,c,hw,hm,sub,_⟩ := eleven_marks baxter five nine f g cf cg mf mg comm nc finite
    (by omega)
  refine ⟨x,w,c,?_,hw,hm⟩
  have same : marks11 x = OMA.S_mo_200568.fixComp f g := by
    apply Set.eq_of_subset_of_ncard_le sub _ finite
    rw [card, ncard_marks11 c.xs]
  intro t ht hout he
  obtain ⟨j, rfl⟩ := same.ge (show t ∈ OMA.S_mo_200568.fixComp f g from ⟨ht,he⟩)
  change x (j.val+1) < x 1 ∨ x 11 < x (j.val+1) at hout
  exact hout.elim (not_lt_of_ge (c.xs.monotone (by omega)))
    (not_lt_of_ge (c.xs.monotone (by omega)))

end ElevenCrossing
