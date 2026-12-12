import Reduction

/-!
# Fourteen nine-crossing patterns for commuting interval maps

SPDX-License-Identifier: Apache-2.0
Credit: @Zamirk, assisted by OpenAI Codex.
Boyce's conjecture, MathOverflow 200568, https://mathoverflow.net/questions/200568

The reduction by @UlteriorAI in PR #126548 supplies the fourteen words.
Exchange the maps or reverse the interval to reduce them to five cases.
Two cases violate an interior displacement sign (blocked). Three force a
common fixed point by transporting extrema of the composition along gaps.
The latter build on the five-crossing argument by @shalunov in PR #269154.
In particular, the lemmas cover through finish_ranges are adapted from
https://github.com/lefttosolve2/open-math-agents/pull/269154
(proofs/mo-200568.R1.H2.lean). The change in finish_ranges localizes its
exterior signs to the actual extreme images. No bound on the cardinality
of the fixed point set is needed in this step.
-/

namespace NineCrossing

open Set

/-- Each map on a gap covers the interval between its endpoint values.
The displacement sign gives a barrier at any landmark with a forbidden return. -/
private theorem images (f g : ℝ → ℝ) (x : ℕ → ℝ) (p q : List ℕ)
    (inc : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → x i < x j)
    (cf : ContinuousOn f (Icc (x 1) (x 9)))
    (_cg : ContinuousOn g (Icc (x 1) (x 9)))
    (comm : ∀ t ∈ Icc (x 1) (x 9), f (g t) = g (f t))
    (act : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → f (x i) = x ((p.getD (i-1) 0)) ∧ g (x i) = x ((q.getD (i-1) 0)))
    (disp : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)), if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t)
    :
    (∀ {i : ℕ} (_hi : 1 ≤ i ∧ i < 9)
        {l r : ℝ} (_hl : l ∈ f '' Icc (x i) (x (i+1))) (_hr : r ∈ f '' Icc (x i) (x (i+1))),
        Icc l r ⊆ f '' Icc (x i) (x (i+1))) ∧
    (∀ (i j k : ℕ)
        (_h : 1 ≤ i ∧ i < 9 ∧
          (((p.getD (i-1) 0) = j ∧ (p.getD ((i+1)-1) 0) = k) ∨ ((p.getD (i-1) 0) = k ∧ (p.getD ((i+1)-1) 0) = j))),
        Icc (x j) (x k) ⊆ f '' Icc (x i) (x (i+1))) ∧
    (∀ (i j : ℕ) (lo : Bool)
        (_h : 1 ≤ i ∧ i < 9 ∧ 1 ≤ j ∧ j ≤ 9 ∧ 1 ≤ (q.getD (j-1) 0) ∧ (q.getD (j-1) 0) ≤ 9 ∧
          (if i % 2 = 0 then (q.getD (j-1) 0) ≤ i else i+1 ≤ (q.getD (j-1) 0)) ∧
          (if lo then j < (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) ∧
              (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) ≤ 9 else
            1 ≤ (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) ∧
              (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) < j)),
        ∀ t ∈ Icc (x i) (x (i+1)), if lo then x j ≤ f t else f t ≤ x j) := by
  have mono {i j : ℕ} (h : 1 ≤ i ∧ i ≤ j ∧ j ≤ 9) :
      x i ≤ x j := by
    rcases h.2.1.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (inc _ _ h.1 lt h.2.2).le

  have sub {i : ℕ} (hi : 1 ≤ i ∧ i < 9) :
      Icc (x i) (x (i+1)) ⊆ Icc (x 1) (x 9) :=
    Icc_subset_Icc (mono (by omega)) (mono (by omega))

  have disp' : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    intro i a b t ht
    rw [← comm t (sub ⟨a,b⟩ ht)]
    exact disp i a b t ht
  have fill {i : ℕ} (hi : 1 ≤ i ∧ i < 9)
      {l r : ℝ} (hl : l ∈ f '' Icc (x i) (x (i+1))) (hr : r ∈ f '' Icc (x i) (x (i+1))) :
      Icc l r ⊆ f '' Icc (x i) (x (i+1)) := by
    obtain ⟨s,hs,rfl⟩ := hl
    obtain ⟨t,ht,rfl⟩ := hr
    exact isPreconnected_Icc.intermediate_value hs ht (cf.mono (sub hi))

  have across (i j k : ℕ)
      (h : 1 ≤ i ∧ i < 9 ∧
        (((p.getD (i-1) 0) = j ∧ (p.getD ((i+1)-1) 0) = k) ∨ ((p.getD (i-1) 0) = k ∧ (p.getD ((i+1)-1) 0) = j))) :
      Icc (x j) (x k) ⊆ f '' Icc (x i) (x (i+1)) := by
    have iv : x i ≤ x (i+1) := mono (by omega)
    have a : x ((p.getD (i-1) 0)) ∈ f '' Icc (x i) (x (i+1)) :=
      ⟨x i, left_mem_Icc.mpr iv, (act i h.1 (by omega)).1⟩
    have b : x ((p.getD ((i+1)-1) 0)) ∈ f '' Icc (x i) (x (i+1)) :=
      ⟨x (i+1), right_mem_Icc.mpr iv, (act (i+1) (by omega) (by omega)).1⟩
    rcases h.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fill ⟨h.1,h.2.1⟩ a b
    · exact fill ⟨h.1,h.2.1⟩ b a

  /- A forbidden return forces both endpoints and the entire gap onto one side. -/
  have wall (i j : ℕ) (lo : Bool)
      (h : 1 ≤ i ∧ i < 9 ∧ 1 ≤ j ∧ j ≤ 9 ∧ 1 ≤ (q.getD (j-1) 0) ∧ (q.getD (j-1) 0) ≤ 9 ∧
        (if i % 2 = 0 then (q.getD (j-1) 0) ≤ i else i+1 ≤ (q.getD (j-1) 0)) ∧
        (if lo then j < (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) ∧
            (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) ≤ 9 else
          1 ≤ (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) ∧
            (p.getD ((if i%2 = 0 then i+1 else i)-1) 0) < j)) :
      ∀ t ∈ Icc (x i) (x (i+1)), if lo then x j ≤ f t else f t ≤ x j := by
    intro t ht
    obtain ⟨il,iu,jl,ju,ql,qu,ret,edge⟩ := h
    have iv : x i ≤ x (i+1) := mono (by omega)
    have onc : ContinuousOn f (Icc (x i) (x (i+1))) := cf.mono (sub ⟨il,iu⟩)
    have no (s : ℝ) (hs : s ∈ Icc (x i) (x (i+1))) (he : f s = x j) :
        if i%2 = 0 then s = x i else s = x (i+1) := by
      have d := disp' i il iu s hs
      rw [he, (act j jl ju).2] at d
      split_ifs at d ret ⊢
      · exact le_antisymm (d.trans (mono (by omega))) hs.1
      · exact le_antisymm hs.2 ((mono (by omega)).trans d)
    by_cases par : i%2 = 0
    · simp only [par,if_true] at edge no
      have right := (act (i+1) (by omega) (by omega)).1
      have sub' : Icc t (x (i+1)) ⊆ Icc (x i) (x (i+1)) := Icc_subset_Icc ht.1 le_rfl
      by_contra! hbad
      have cross : x j ∈ f '' Icc t (x (i+1)) := by
        cases lo <;> simp only [Bool.false_eq_true,if_false,if_true] at edge hbad
        · exact intermediate_value_Icc' ht.2 (onc.mono sub') ⟨right.trans_le (mono (by omega)),(lt_of_not_ge hbad).le⟩
        · exact intermediate_value_Icc ht.2 (onc.mono sub') ⟨(lt_of_not_ge hbad).le,(mono (by omega)).trans_eq right.symm⟩
      obtain ⟨s,hs,eq⟩ := cross
      have ts := le_antisymm (hs.1.trans_eq (no s (sub' hs) eq)) ht.1
      have et : f t = x j := (congrArg f (ts.trans (no s (sub' hs) eq).symm)).trans eq
      simp [et] at hbad
    · simp only [par,if_false] at edge no
      have left := (act i il (by omega)).1
      have sub' : Icc (x i) t ⊆ Icc (x i) (x (i+1)) := Icc_subset_Icc le_rfl ht.2
      by_contra! hbad
      have cross : x j ∈ f '' Icc (x i) t := by
        cases lo <;> simp only [Bool.false_eq_true,if_false,if_true] at edge hbad
        · exact intermediate_value_Icc ht.1 (onc.mono sub') ⟨left.trans_le (mono (by omega)),(lt_of_not_ge hbad).le⟩
        · exact intermediate_value_Icc' ht.1 (onc.mono sub') ⟨(lt_of_not_ge hbad).le,(mono (by omega)).trans_eq left.symm⟩
      obtain ⟨s,hs,eq⟩ := cross
      have ts := le_antisymm ht.2 ((no s (sub' hs) eq).symm.trans_le hs.2)
      have et : f t = x j := (congrArg f (ts.trans (no s (sub' hs) eq).symm)).trans eq
      simp [et] at hbad
  exact ⟨@fill,across,wall⟩

set_option maxHeartbeats 600000 in
private theorem blocked (f g : ℝ → ℝ) (x : ℕ → ℝ) (p q : List ℕ)
    (pat : ((p = [5,6,9,8,7,4,1,2,3] ∧ q = [7,8,9,6,1,2,5,4,3]) ∨
      (p = [5,6,9,8,7,4,3,2,1] ∧ q = [9,8,7,6,1,2,5,4,3])))
    (inc : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → x i < x j)
    (cf : ContinuousOn f (Icc (x 1) (x 9)))
    (cg : ContinuousOn g (Icc (x 1) (x 9)))
    (comm : ∀ t ∈ Icc (x 1) (x 9), f (g t) = g (f t))
    (act : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → f (x i) = x ((p.getD (i-1) 0)) ∧ g (x i) = x ((q.getD (i-1) 0)))
    (disp : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)), if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t)
    : False := by
  have mono {i j : ℕ} (h : 1 ≤ i ∧ i ≤ j ∧ j ≤ 9) :
      x i ≤ x j := by
    rcases h.2.1.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (inc _ _ h.1 lt h.2.2).le

  have sub {i : ℕ} (hi : 1 ≤ i ∧ i < 9) :
      Icc (x i) (x (i+1)) ⊆ Icc (x 1) (x 9) :=
    Icc_subset_Icc (mono (by omega)) (mono (by omega))

  have disp' : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    intro i a b t ht
    rw [← comm t (sub ⟨a,b⟩ ht)]
    exact disp i a b t ht
  obtain ⟨fill,across,wall⟩ := images f g x p q inc cf cg comm act disp
  obtain ⟨fill',across',wall'⟩ := images g f x q p inc cg cf (fun t h => (comm t h).symm)
    (fun i a b => (act i a b).symm) disp'
  have transport {i j : ℕ} (hi : 1 ≤ i ∧ i < 9) (hj : 1 ≤ j ∧ j < 9)
      (h : f '' Icc (x i) (x (i+1)) ⊆ f '' Icc (x j) (x (j+1))) :
      (fun t => f (g t)) '' Icc (x i) (x (i+1)) ⊆ (fun t => f (g t)) '' Icc (x j) (x (j+1)) := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨s,hs,e⟩ := h (mem_image_of_mem f ht)
    exact ⟨s,hs,(comm s (sub hj hs)).trans
      ((congrArg g e).trans (comm t (sub hi ht)).symm)⟩

  /- The fourth product image reaches the ninth landmark. Every value that
  high in it must come via the seventh gap. -/
  have corner
      (pat : (q.getD (4-1) 0) = 6 ∧ (q.getD (5-1) 0) = 1 ∧ (p.getD (3-1) 0) = 9 ∧
        (p.getD (2-1) 0) = 6 ∧ (p.getD (4-1) 0) = 8 ∧ (p.getD (5-1) 0) = 7 ∧ (p.getD (6-1) 0) = 4 ∧
        (q.getD (8-1) 0) = 4 ∧ 4 < (q.getD (7-1) 0) ∧ (q.getD (7-1) 0) < 6 ∧ (q.getD (6-1) 0) = 2) :
      x 9 ∈ (fun t => f (g t)) '' Icc (x 2) (x (2+1)) ∧ x 9 ∈ (fun t => f (g t)) '' Icc (x 4) (x (4+1)) ∧
        (∀ y ∈ (fun t => f (g t)) '' Icc (x 4) (x (4+1)), x 8 ≤ y → y ∈ g '' Icc (x 7) (x (7+1))) ∧
        Icc (x 4) (x 9) ⊆ g '' Icc (x 7) (x (7+1)) := by
    obtain ⟨g4,g5,f3,f2,f4,f5,f6,g8,g7l,g7u,g6⟩ := pat
    simp at g4 g5 f3 f2 f4 f5 f6 g8 g7l g7u g6
    have gcov : Icc (x 1) (x 6) ⊆ g '' Icc (x 4) (x (4+1)) := across' 4 1 6 (by simp [g4,g5])
    have in4 : x 9 ∈ (fun t => f (g t)) '' Icc (x 4) (x (4+1)) := by
      obtain ⟨s,hs,h⟩ := gcov (show x 3 ∈ Icc (x 1) (x 6) from
        ⟨mono (by decide),mono (by decide)⟩)
      exact ⟨s,hs,(congrArg f h).trans (((act 3 (by decide) (by decide)).1).trans (congrArg x f3))⟩
    have f4_min : ∀ t ∈ Icc (x 4) (x (4+1)), x 6 ≤ f t :=
      wall 4 6 true (by simp [g6,f5])
    have f4_max : ∀ t ∈ Icc (x 4) (x (4+1)), f t ≤ x 8 :=
      wall 4 8 false (by simp [g8,f5])
    have ext (y : ℝ) (hy : y ∈ (fun t => f (g t)) '' Icc (x 4) (x (4+1))) (high : x 8 ≤ y) :
        y ∈ g '' Icc (x 7) (x (7+1)) := by
      obtain ⟨s,hs,rfl⟩ := hy
      have eq := comm s (sub (by decide) hs)
      have h7 : x 7 ≤ f s := by
        by_contra! h
        have g6_max : ∀ t ∈ Icc (x 6) (x (6+1)), g t ≤ x 6 :=
          wall' 6 6 false (by simp [f6]; omega)
        exact (inc 6 8 (by decide) (by decide) (by decide)).not_ge
          ((high.trans_eq eq).trans (g6_max _ ⟨f4_min s hs,h.le⟩))
      exact ⟨f s,⟨h7,f4_max s hs⟩,eq.symm⟩
    refine ⟨transport (i := 4) (j := 2) (by decide) (by decide) ?_ in4, in4, ext, ?_⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact across 2 6 9 (by simp [f2,f3]) ⟨f4_min s hs,(f4_max s hs).trans (mono (by decide))⟩
    · have g4' : x 4 ∈ g '' Icc (x 7) (x (7+1)) := by
        exact ⟨x 8,right_mem_Icc.mpr (mono (by decide)),
          ((act 8 (by decide) (by decide)).2).trans (congrArg x g8)⟩
      exact fill' (by decide) g4' (ext _ in4 (mono (by decide)))

  have no_cover (i : ℕ)
      (reach : x 9 ∈ (fun t => f (g t)) '' Icc (x i) (x (i+1))) : ¬ g '' Icc (x i) (x (i+1)) ⊆ g '' Icc (x 7) (x (7+1)) := by
    rintro h
    obtain ⟨s,hs,eq⟩ := reach
    obtain ⟨t,ht,et⟩ := h (mem_image_of_mem g hs)
    have he : f (g t) = x 9 := (congrArg f et).trans eq
    have sign : f (g t) ≤ t := disp 7 (by decide) (by decide) t ht
    exact (inc 8 9 (by decide) (by decide) (by decide)).not_ge
      ((he.symm.trans_le sign).trans ht.2)

  obtain ⟨in2,_,ext,seg⟩ := corner (by rcases pat with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide)
  rcases pat with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply no_cover 2 in2
    rintro _ ⟨s,hs,rfl⟩
    have low : x 8 ≤ g s := wall' 2 8 true (by decide) s hs
    refine ext _ ?_ low
    obtain ⟨w,hw,fr⟩ := across 6 1 4 (by decide) (show s ∈ Icc (x 1) (x 4) from
      ⟨(mono (by decide)).trans hs.1, hs.2.trans (mono (by decide))⟩)
    have gwlo : x 2 ≤ g w := wall' 6 2 true (by decide) w hw
    have gwhi : g w ≤ x 6 := wall' 6 6 false (by decide) w hw
    obtain ⟨u,hu,gu⟩ := across' 4 1 6 (by decide)
      (show g w ∈ Icc (x 1) (x 6) from ⟨(mono (by decide)).trans gwlo,gwhi⟩)
    exact ⟨u,hu,(congrArg f gu).trans
      ((comm w (sub (by decide) hw)).trans (congrArg g fr))⟩


  · have dip : ∃ t ∈ Icc (x 2) (x (2+1)), g t < x 4 := by
      by_contra! h
      apply no_cover 2 in2
      rintro _ ⟨s,hs,rfl⟩
      have top : g s ≤ x 8 := wall' 2 8 false (by decide) s hs
      exact seg ⟨h s hs,top.trans (mono (by decide))⟩
    obtain ⟨w,hw,gw⟩ := dip
    have f6lo (y : ℝ) (hy : y ∈ Icc (x 6) (x (6+1))) : x 2 ≤ f y := by
      by_contra! low
      have hi : x 4 ∈ f '' Icc (x 6) (x (6+1)) := ⟨x 6,left_mem_Icc.mpr (mono (by decide)),
        (act 6 (by decide) (by decide)).1⟩
      obtain ⟨s,hs,e⟩ := fill (i:=6) (by decide) (mem_image_of_mem f hy) hi
        (show w ∈ Icc (f y) (x 4) from
          ⟨low.le.trans hw.1,hw.2.trans (mono (by decide))⟩)
      have sign : s ≤ g (f s) := disp' 6 (by decide) (by decide) s hs
      rw [e] at sign
      exact gw.not_ge (((mono (by decide)).trans hs.1).trans sign)
    have f7hi (y : ℝ) (hy : y ∈ Icc (x 7) (x (7+1))) : f y ≤ x 4 := by
      by_contra! high
      have lo : x 2 ∈ f '' Icc (x 7) (x (7+1)) := ⟨x 8,right_mem_Icc.mpr (mono (by decide)),
        (act 8 (by decide) (by decide)).1⟩
      have sub : f '' Icc (x 6) (x (6+1)) ⊆ f '' Icc (x 7) (x (7+1)) := by
        rintro _ ⟨s,hs,rfl⟩
        have top : f s ≤ x 4 := wall 6 4 false (by decide) s hs
        exact fill (by decide) lo (mem_image_of_mem f hy) ⟨f6lo s hs,top.trans high.le⟩
      obtain ⟨s,hs,eq⟩ := across' 6 2 5 (by decide) (show x 3 ∈ Icc (x 2) (x 5) from
        ⟨mono (by decide),mono (by decide)⟩)
      have km : x 9 ∈ (fun t => f (g t)) '' Icc (x 6) (x (6+1)) :=
        ⟨s,hs,(congrArg f eq).trans (act 3 (by decide) (by decide)).1⟩
      obtain ⟨u,hu,eu⟩ := transport (by decide) (by decide) sub km
      have sign : f (g u) ≤ u := disp 7 (by decide) (by decide) u hu
      exact (inc 8 9 (by decide) (by decide) (by decide)).not_ge
        ((eu.symm.trans_le sign).trans hu.2)
    have g17 : g '' Icc (x 1) (x (1+1)) ⊆ g '' Icc (x 7) (x (7+1)) := by
      rintro _ ⟨s,hs,rfl⟩
      have hi : x 8 ≤ g s := wall' 1 8 true (by decide) s hs
      refine ext _ ?_ hi
      obtain ⟨y,hy,fy⟩ := across 8 1 2 (by decide) hs
      have low : x 2 ≤ g y := wall' 8 2 true (by decide) y hy
      have high : g y ≤ x 4 := wall' 8 4 false (by decide) y hy
      obtain ⟨z,hz,gz⟩ := across' 4 1 6 (by decide)
        (show g y ∈ Icc (x 1) (x 6) from
          ⟨(mono (by decide)).trans low,high.trans (mono (by decide))⟩)
      exact ⟨z,hz,(congrArg f gz).trans ((comm y (sub (by decide) hy)).trans (congrArg g fy))⟩
    obtain ⟨u,hu,fu⟩ := across 5 4 7 (by decide) (show x 5 ∈ Icc (x 4) (x 7) from
      ⟨mono (by decide),mono (by decide)⟩)
    have hu1 : f (g u) = x 1 :=
      (comm u (sub (by decide) hu)).trans
        ((congrArg g fu).trans (act 5 (by decide) (by decide)).2)
    obtain ⟨s,hs,fs⟩ := across 1 5 6 (by decide) hu
    obtain ⟨t,ht,gt⟩ := g17 (mem_image_of_mem g hs)
    have et : g (f t) = g u :=
      (comm t (sub (by decide) ht)).symm.trans
        ((congrArg f gt).trans ((comm s (sub (by decide) hs)).trans (congrArg g fs)))
    have tu : f t ≤ x 3 := by
      by_contra! lt
      have large : x 6 ≤ g (f t) := wall' 3 6 true (by decide) _ ⟨lt.le,f7hi t ht⟩
      have small : g u ≤ x 2 := wall' 5 2 false (by decide) _ hu
      exact (inc 2 6 (by decide) (by decide) (by decide)).not_ge ((large.trans_eq et).trans small)
    have low : x 2 ≤ f t := wall 7 2 true (by decide) t ht
    have bad : f t ≤ f (g (f t)) := disp 2 (by decide) (by decide) _ ⟨low,tu⟩
    rw [et,hu1] at bad
    exact (inc 1 2 (by decide) (by decide) (by decide)).not_ge (low.trans bad)



/-- Reversing the interval interchanges the two gap parities. -/
private theorem reflected (f g : ℝ → ℝ) (x : ℕ → ℝ) (p q : List ℕ)
    (pat : ((p = [5,6,9,8,7,4,1,2,3] ∧ q = [7,8,9,6,1,2,5,4,3]) ∨
      (p = [5,6,9,8,7,4,3,2,1] ∧ q = [9,8,7,6,1,2,5,4,3])))
    (inc : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → x i < x j)
    (cf : ContinuousOn f (Icc (x 1) (x 9)))
    (cg : ContinuousOn g (Icc (x 1) (x 9)))
    (comm : ∀ t ∈ Icc (x 1) (x 9), f (g t) = g (f t))
    (act : ∀ i : ℕ, 1 ≤ i → i ≤ 9 → f (x (10-i)) = x (10-p.getD (i-1) 0) ∧
      g (x (10-i)) = x (10-q.getD (i-1) 0))
    (disp : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)), if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t)
    : False := by
  let y (i : ℕ) := -x (10-i)
  have inv : MapsTo (fun t : ℝ => -t) (Icc (y 1) (y 9)) (Icc (x 1) (x 9)) := by
    rintro t ⟨hl,hu⟩
    change -x 9 ≤ t at hl
    change t ≤ -x 1 at hu
    exact ⟨le_neg.mpr hu,neg_le.mp hl⟩
  refine blocked (fun t => -f (-t)) (fun t => -g (-t)) y p q pat ?_
    (cf.comp continuous_neg.continuousOn inv).neg (cg.comp continuous_neg.continuousOn inv).neg
    ?_ ?_ ?_
  · intro i j hi hij hj
    exact neg_lt_neg (inc (10-j) (10-i) (by omega) (by omega) (by omega))
  · intro t ht
    simpa using congrArg Neg.neg (comm _ (inv ht))
  · intro i hi hu
    obtain ⟨a,b⟩ := act i hi hu
    simp only [y,neg_neg,a,b,and_self]
  · intro i hi hu t ht
    have H : -t ∈ Icc (x (9-i)) (x (9-i+1)) := by
      obtain ⟨l,r⟩ := ht
      simp only [y,show 10-(i+1)=9-i by omega, show 10-i=9-i+1 by omega] at l r
      exact ⟨le_neg.mpr r,neg_le.mp l⟩
    have h := disp (9-i) (by omega) (by omega) _ H
    simp only [neg_neg]
    split_ifs at h ⊢
    · omega
    · exact le_neg.mp h
    · exact neg_le.mpr h
    · omega


/- The order type 567894123 forces either a high image on gap 2 or a
low image on gap 7. Both maps then attain the same extremum within
the short interval between the extremum and the nearest landmark.
The exterior argument uses the extremum idea from @shalunov, PR #269154. -/
set_option maxHeartbeats 1000000 in
private theorem outer (f g : ℝ → ℝ)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (mf : MapsTo f (Icc 0 1) (Icc 0 1)) (mg : MapsTo g (Icc 0 1) (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) (x : ℕ → ℝ) (xs : StrictMono x)
    (unit : Icc (x 1) (x 9) ⊆ Icc (0:ℝ) 1)
    (act : ∀ i : ℕ, 1 ≤ i → i ≤ 9 →
      f (x i) = x ([5,6,7,8,9,4,1,2,3].getD (i-1) 0) ∧
      g (x i) = x ([7,8,9,6,1,2,3,4,5].getD (i-1) 0))
    (disp : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t)
    (pos : ∀ t ∈ Icc 0 (x 1), t ≤ f (g t))
    (neg : ∀ t ∈ Icc (x 9) 1, f (g t) ≤ t) :
    ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
  by_contra hno
  let A (i : ℕ) := Icc (x i) (x (i+1))
  let F (i : ℕ) := f '' A i
  let G (i : ℕ) := g '' A i
  let H (i : ℕ) := (fun t => f (g t)) '' A i
  have sub {i : ℕ} (hi : 1 ≤ i ∧ i < 9) : A i ⊆ Icc (0:ℝ) 1 :=
    (Icc_subset_Icc (xs.monotone hi.1) (xs.monotone hi.2)).trans unit
  have mono {i j : ℕ} (ij : i ≤ j) := xs.monotone ij
  have inc : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → x i < x j := fun _ _ _ l _ => xs l
  have disp' : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ A i,
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    intro i a b t ht
    rw [← comm t (sub ⟨a,b⟩ ht)]
    exact disp i a b t ht
  obtain ⟨fill,across,wall⟩ := images f g x [5,6,7,8,9,4,1,2,3] [7,8,9,6,1,2,3,4,5] inc
    (cf.mono unit) (cg.mono unit) (fun t h => comm t (unit h)) act disp
  obtain ⟨fill',across',wall'⟩ := images g f x [7,8,9,6,1,2,3,4,5] [5,6,7,8,9,4,1,2,3] inc
    (cg.mono unit) (cf.mono unit) (fun t h => (comm t (unit h)).symm)
    (fun i a b => (act i a b).symm) disp'
  have fg {i : ℕ} : H i = f '' G i := (image_image _ _ _).symm
  have gf {i : ℕ} (hi : 1 ≤ i ∧ i < 9) : H i = g '' F i := by
    unfold F
    rw [image_image]
    exact image_congr (fun t ht => comm t (sub hi ht))
  have g6min : ∀ t ∈ A 6, x 2 ≤ g t := wall' 6 2 true (by decide)
  have f3max : ∀ t ∈ A 3, f t ≤ x 8 := wall 3 8 false (by decide)
  have g7max : ∀ t ∈ A 7, g t ≤ x 4 := by
    intro t ht
    obtain ⟨s,hs,e⟩ := across 3 7 8 (by decide) ht
    have d : g (f s) ≤ s := disp' 3 (by decide) (by decide) s hs
    exact (congrArg g e).symm.trans_le (d.trans hs.2)
  have f8max : ∀ t ∈ A 8, f t ≤ x 4 := wall 8 4 false (by decide)
  have g8max : ∀ t ∈ A 8, g t ≤ x 6 := wall' 8 6 false (by decide)
  have f8min : ∀ t ∈ A 8, x 2 ≤ f t := wall 8 2 true (by decide)
  have f2min : ∀ t ∈ A 2, x 6 ≤ f t := wall 2 6 true (by decide)
  have g1min : ∀ t ∈ A 1, x 6 ≤ g t := wall' 1 6 true (by decide)
  have f1min : ∀ t ∈ A 1, x 4 ≤ f t := wall 1 4 true (by decide)
  have f7max : ∀ t ∈ A 7, f t ≤ x 2 := wall 7 2 false (by decide)
  have f3min : ∀ t ∈ A 3, x 6 ≤ f t := by
    intro t ht
    by_contra! h
    have g6max : ∀ r ∈ A 6, g r ≤ x 4 := by
      intro r hr
      have u : x 7 ∈ F 3 := across 3 7 8 (by decide) (left_mem_Icc.mpr (mono (by decide)))
      obtain ⟨s,hs,e⟩ := fill (by decide : 1 ≤ 3 ∧ 3 < 9) (mem_image_of_mem f ht) u
        (show r ∈ Icc (f t) (x 7) from ⟨h.le.trans hr.1,hr.2⟩)
      have d : g (f s) ≤ s := disp' 3 (by decide) (by decide) s hs
      exact (congrArg g e).symm.trans_le (d.trans hs.2)
    have cut : ∀ y ∈ H 6, x 8 ≤ y → y ∈ F 2 := by
      rintro _ ⟨s,hs,rfl⟩ high
      rcases le_total (g s) (x 3) with l | l
      · exact ⟨_,⟨g6min s hs,l⟩,rfl⟩
      have eq := le_antisymm (f3max _ ⟨l,g6max s hs⟩) high
      have h9 : x 9 ∈ H 6 := by
        rw [gf (by decide)]
        exact ⟨x 3,across 6 1 4 (by decide) ⟨mono (by decide),mono (by decide)⟩,
          (act 3 (by decide) (by decide)).2⟩
      obtain ⟨z,hz,ez⟩ := h9
      have gz : g z ≤ x 3 := by
        by_contra! bad
        exact (xs (by decide : 8 < 9)).not_ge
          (ez.symm.trans_le (f3max _ ⟨bad.le,g6max z hz⟩))
      exact fill (by decide : 1 ≤ 2 ∧ 2 < 9)
        (across 2 6 7 (by decide) (left_mem_Icc.mpr (mono (by decide))))
        (mem_image_of_mem f (show g z ∈ A 2 from ⟨g6min z hz,gz⟩))
        ⟨(mono (by decide)).trans_eq eq.symm,
          eq.trans_le ((mono (by decide : 8 ≤ 9)).trans_eq ez.symm)⟩
    have gf4 : F 4 ⊆ F 2 := by
      rintro _ ⟨s,hs,rfl⟩
      apply cut _ _ (wall 4 8 true (by decide) s hs)
      have h8 : f s ∈ H 8 := by
        rw [fg]
        exact mem_image_of_mem f (across' 8 4 5 (by decide) hs)
      rw [gf (by decide)] at h8 ⊢
      obtain ⟨_,⟨r,hr,rfl⟩,e⟩ := h8
      exact ⟨f r,across 6 1 4 (by decide) ⟨(mono (by decide)).trans (f8min r hr),f8max r hr⟩,e⟩
    have gf2 : G 2 ⊆ F 2 := by
      rintro _ ⟨s,hs,rfl⟩
      apply cut _ _ (wall' 2 8 true (by decide) s hs)
      rw [gf (by decide)]
      exact mem_image_of_mem g (across 6 1 4 (by decide)
        ⟨(mono (by decide)).trans hs.1,hs.2.trans (mono (by decide))⟩)


    obtain ⟨z,hz,max⟩ := isCompact_Icc.exists_isMaxOn
      (show (A 2).Nonempty from ⟨_,left_mem_Icc.mpr (mono (by decide))⟩)
      (cf.mono (sub (by decide : 1 ≤ 2 ∧ 2 < 9)))
    have upper : ∀ y ∈ F 2, y ≤ f z := by
      rintro _ ⟨s,hs,rfl⟩
      exact max hs
    have high : x 9 ≤ f z := upper _ (gf4 (across 4 8 9 (by decide)
      (right_mem_Icc.mpr (mono (by decide)))))
    have hz4 : f z ∈ H 4 := by
      rw [fg]
      exact mem_image_of_mem f (across' 4 1 6 (by decide)
        ⟨(mono (by decide)).trans hz.1,hz.2.trans (mono (by decide))⟩)
    rw [gf (by decide)] at hz4
    obtain ⟨a,ha,ga⟩ := hz4
    have hz2 : f z ∈ H 2 := by
      rw [gf (by decide)]
      exact ⟨a,gf4 ha,ga⟩
    rw [fg] at hz2
    obtain ⟨b,hb,fb⟩ := hz2
    have a9 : x 9 ≤ a := by
      by_contra! h
      obtain ⟨r,hr,rfl⟩ := ha
      have l : x 8 ≤ f r := wall 4 8 true (by decide) r hr
      exact (xs (by decide : 6 < 9)).not_ge
        ((high.trans_eq ga.symm).trans (g8max _ ⟨l,h.le⟩))
    have b9 : x 9 ≤ b := by
      by_contra! h
      obtain ⟨r,hr,rfl⟩ := hb
      have l : x 8 ≤ g r := wall' 2 8 true (by decide) r hr
      exact (xs (by decide : 4 < 9)).not_ge
        ((high.trans_eq fb.symm).trans (f8max _ ⟨l,h.le⟩))
    have f9 : f (x 9) ≤ a := (show f (x 9) = x 3 from (act 9 (by decide) (by decide)).1).trans_le
      ((mono (by decide)).trans a9)
    have bmax := upper b (gf2 hb)
    have amax := upper a (gf4 ha)
    have dom : Icc (x 9) b ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (unit (right_mem_Icc.mpr (mono (by decide)))).1 (bmax.trans (mf (sub (by decide) hz)).2)
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc b9 (cf.mono dom)
      (show a ∈ Icc (f (x 9)) (f b) from ⟨f9,amax.trans_eq fb.symm⟩)
    have ez := le_antisymm (hr.2.trans bmax)
      (((congrArg g er).trans ga).symm.trans_le ((comm r (dom hr)).symm.trans_le
        (neg r ⟨hr.1,(dom hr).2⟩)))
    have eb := le_antisymm bmax (ez.symm.trans_le hr.2)
    have p : f (f z) = f z := (congrArg f eb.symm).trans fb
    exact hno ⟨f z,mf (sub (by decide) hz),p,by rw [← p]; exact (congrArg g ((congrArg f ez.symm).trans er)).trans (ga.trans p.symm)⟩


  /- If the third gap cannot sweep through the sixth gap, the entire
  third product image lies in G₆ ∪ G₇. Its low values must belong to G₇. -/
  have h31 : H 1 ⊆ H 3 := by
    rw [fg,fg]
    apply image_mono
    rintro _ ⟨s,hs,rfl⟩
    exact across' 3 6 9 (by decide)
      ⟨g1min s hs,(show g s ≤ x 8 from wall' 1 8 false (by decide) s hs).trans (mono (by decide))⟩
  have h53 : H 3 ⊆ H 5 := by
    rw [gf (by decide), gf (by decide)]
    apply image_mono
    rintro _ ⟨s,hs,rfl⟩
    exact across 5 4 9 (by decide)
      ⟨(mono (by decide)).trans (f3min s hs),(f3max s hs).trans (mono (by decide))⟩
  have hit : ∃ t ∈ A 5, g t < x 1 := by
    by_contra! h
    have low : x 3 ∈ H 3 := by
      rw [gf (by decide)]
      exact ⟨x 7,across 3 7 8 (by decide) (left_mem_Icc.mpr (mono (by decide))),
        (act 7 (by decide) (by decide)).2⟩
    obtain ⟨s,hs,e⟩ := h53 low
    exact (xs (by decide : 3 < 4)).not_ge
      ((f1min _ ⟨h s hs,wall' 5 2 false (by decide) s hs⟩).trans_eq e)
  obtain ⟨s,hs,ls⟩ := hit
  have below : g s ∈ H 3 := by
    apply h31
    rw [gf (by decide)]
    exact mem_image_of_mem g (across 1 5 6 (by decide) hs)
  have gs7 : g s ∈ G 7 := by
    rw [gf (by decide)] at below
    obtain ⟨_,⟨t,ht,rfl⟩,e⟩ := below
    have l : x 7 ≤ f t := by
      by_contra! bad
      exact ls.not_ge (((mono (by decide : 1 ≤ 2)).trans (g6min _ ⟨f3min t ht,bad.le⟩)).trans_eq e)
    exact ⟨f t,⟨l,f3max t ht⟩,e⟩
  have g57 : G 5 ⊆ G 7 := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : x 2 ≤ g z
    · have eq := le_antisymm (show g z ≤ x 2 from wall' 5 2 false (by decide) z hz) h
      exact fill' (by decide : 1 ≤ 7 ∧ 7 < 9) gs7
        (across' 7 3 4 (by decide) (left_mem_Icc.mpr (mono (by decide))))
        ⟨ls.le.trans ((mono (by decide : 1 ≤ 2)).trans h),eq.trans_le (mono (by decide))⟩
    have bz : g z ∈ H 3 := by
      apply h31
      rw [gf (by decide)]
      exact mem_image_of_mem g (across 1 5 6 (by decide) hz)
    rw [gf (by decide)] at bz
    obtain ⟨_,⟨t,ht,rfl⟩,e⟩ := bz
    have l : x 7 ≤ f t := by
      by_contra! bad
      exact h ((g6min _ ⟨f3min t ht,bad.le⟩).trans_eq e)
    exact ⟨f t,⟨l,f3max t ht⟩,e⟩
  have h73 : H 3 ⊆ H 7 := by
    apply h53.trans
    rw [fg,fg]
    exact image_mono g57
  have gh : G 7 ⊆ H 7 := by
    apply Subset.trans _ h73
    rw [gf (by decide)]
    exact image_mono (across 3 7 8 (by decide))
  have fh : F 7 ⊆ H 7 := by
    apply Subset.trans _ (h31.trans h73)
    rw [fg]
    exact image_mono (across' 1 7 8 (by decide))
  obtain ⟨z,hz,min⟩ := isCompact_Icc.exists_isMinOn
    (show (A 7).Nonempty from ⟨_,left_mem_Icc.mpr (mono (by decide))⟩)
    ((cf.comp cg mg).mono (sub (by decide : 1 ≤ 7 ∧ 7 < 9)))
  let u := f (g z)
  have low : ∀ y ∈ H 7, u ≤ y := by
    rintro _ ⟨r,hr,rfl⟩
    exact min hr
  have lu : u < x 1 := (low _ (gh gs7)).trans_lt ls
  have lo : u ≤ f z := low _ (fh (mem_image_of_mem f hz))
  have lo' : u ≤ g z := low _ (gh (mem_image_of_mem g hz))
  have fa : g (f z) = u := (comm z (sub (by decide) hz)).symm
  have fz : f z ≤ x 1 := by
    by_contra! bad
    exact lu.not_ge (((mono (by decide : 1 ≤ 6)).trans (g1min _ ⟨bad.le,f7max z hz⟩)).trans_eq fa)
  have gz : g z ≤ x 1 := by
    by_contra! bad
    apply lu.not_ge
    rcases le_total (g z) (x 2) with l | l
    · exact (mono (by decide : 1 ≤ 4)).trans (f1min _ ⟨bad.le,l⟩)
    rcases le_total (g z) (x 3) with k | k
    · exact (mono (by decide : 1 ≤ 6)).trans (f2min _ ⟨l,k⟩)
    exact (mono (by decide : 1 ≤ 6)).trans (f3min _ ⟨k,g7max z hz⟩)
  have f1 : f z ≤ f (x 1) := (fz.trans (mono (by decide : 1 ≤ 5))).trans_eq
    (show f (x 1) = x 5 from (act 1 (by decide) (by decide)).1).symm
  have dom : Icc (g z) (x 1) ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (mg (sub (by decide) hz)).1 (unit (left_mem_Icc.mpr (mono (by decide)))).2
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc gz (cf.mono dom)
    (show f z ∈ Icc (f (g z)) (f (x 1)) from ⟨lo,f1⟩)
  have ru := le_antisymm (((pos r ⟨(dom hr).1,hr.2⟩).trans_eq (comm r (dom hr))).trans_eq
    ((congrArg g er).trans fa)) (lo'.trans hr.1)
  have zu := le_antisymm (hr.1.trans_eq ru) lo'
  have p : f u = u := (congrArg f zu.symm)
  exact hno ⟨u,mf (mg (sub (by decide) hz)),p,by
    calc g u = g (f u) := congrArg g p.symm
         _ = g (f r) := congrArg (fun t => g (f t)) ru.symm
         _ = u := (congrArg g er).trans fa⟩


private theorem cover {f : ℝ → ℝ} {a b y z : ℝ} (cf : ContinuousOn f (Icc a b))
    (hy : y ∈ f '' Icc a b) (hz : z ∈ f '' Icc a b) : Icc y z ⊆ f '' Icc a b := by
  obtain ⟨i, hi, rfl⟩ := hy
  obtain ⟨j, hj, rfl⟩ := hz
  exact isPreconnected_Icc.intermediate_value hi hj cf

/-- The sign of the product on the two outside landmark gaps confines
the corresponding factor images to the middle two gaps. -/
private theorem barriers {a b c d e : ℝ} {f g : ℝ → ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc d e))
    (fa : f a = c) (fb : f b = d) (fd : f d = b)
    (gb : g b = d) (gd : g d = b) (ge : g e = c)
    (left : ∀ t ∈ Icc a b, g (f t) ≤ t) (right : ∀ t ∈ Icc d e, t ≤ f (g t)) :
    f '' Icc a b ⊆ Icc b d ∧ g '' Icc d e ⊆ Icc b d := by
  have bd := bc.trans cd
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    constructor
    · by_contra! lt
      obtain ⟨t,ht,eq⟩ := isPreconnected_Icc.intermediate_value hx (left_mem_Icc.mpr ab.le) cf
        (show b ∈ Icc (f x) (f a) by rw [fa]; exact ⟨lt.le,bc.le⟩)
      have h := left t ht
      rw [eq,gb] at h
      exact bd.not_ge (h.trans ht.2)
    · by_contra! lt
      have xb : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; exact lt.ne fb.symm)
      have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hx.1 (cf.mono sub)
        (show d ∈ Icc (f a) (f x) by rw [fa]; exact ⟨cd.le,lt.le⟩)
      have h := left t (sub ht)
      rw [eq,gd] at h
      exact xb.not_ge (h.trans ht.2)
  · rintro _ ⟨x,hx,rfl⟩
    constructor
    · by_contra! lt
      have dx : d < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact lt.ne gd)
      have sub : Icc x e ⊆ Icc d e := Icc_subset_Icc hx.1 le_rfl
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hx.2 (cg.mono sub)
        (show b ∈ Icc (g x) (g e) by rw [ge]; exact ⟨lt.le,bc.le⟩)
      have h := right t (sub ht)
      rw [eq,fb] at h
      exact dx.not_ge (ht.1.trans h)
    · by_contra! lt
      obtain ⟨t,ht,eq⟩ := isPreconnected_Icc.intermediate_value (right_mem_Icc.mpr de.le) hx cg
        (show d ∈ Icc (g e) (g x) by rw [ge]; exact ⟨cd.le,lt.le⟩)
      have h := right t ht
      rw [eq,fd] at h
      exact bd.not_ge (ht.1.trans h)

/-- Extremize the product on the two outer gaps. Transporting the
whole images through the two factorizations forces long exterior ranges. -/
private theorem ranges {l r a b c d e : ℝ} {f g : ℝ → ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (la : l ≤ a) (er : e ≤ r)
    (cf : ContinuousOn f (Icc l r)) (cg : ContinuousOn g (Icc l r))
    (mf : MapsTo f (Icc l r) (Icc l r)) (mg : MapsTo g (Icc l r) (Icc l r))
    (comm : ∀ t ∈ Icc l r, f (g t) = g (f t))
    (fa : f a = c) (fb : f b = d) (fc : f c = e) (fd : f d = b) (fe : f e = a)
    (ga : g a = e) (gb : g b = d) (gc : g c = a) (gd : g d = b) (ge : g e = c)
    (left : ∀ t ∈ Icc a b, f (g t) ≤ t) (right : ∀ t ∈ Icc d e, t ≤ f (g t)) :
    ∃ u v, l ≤ u ∧ u ≤ a ∧ e ≤ v ∧ v ≤ r ∧
      (fun t => f (g t)) '' Icc a b = Icc u b ∧
      (fun t => f (g t)) '' Icc d e = Icc d v ∧
      f '' Icc d e ⊆ Icc u b ∧ g '' Icc a b ⊆ Icc d v ∧
      Icc u c ⊆ f '' Icc u a ∧ Icc c v ⊆ g '' Icc e v := by
  have bd := bc.trans cd
  have lb := la.trans ab.le
  have lc := lb.trans bc.le
  have ld := lc.trans cd.le
  have dr := de.le.trans er
  have cr := cd.le.trans dr
  have br := bc.le.trans cr
  have A : Icc a b ⊆ Icc l r := Icc_subset_Icc la br
  have B : Icc b c ⊆ Icc l r := Icc_subset_Icc lb cr
  have C : Icc c d ⊆ Icc l r := Icc_subset_Icc lc dr
  have D : Icc d e ⊆ Icc l r := Icc_subset_Icc ld er
  have aA := left_mem_Icc.mpr ab.le
  have bA := right_mem_Icc.mpr ab.le
  have dD := left_mem_Icc.mpr de.le
  have eD := right_mem_Icc.mpr de.le
  obtain ⟨fA,gD⟩ := barriers ab bc cd de (cf.mono A) (cg.mono D) fa fb fd gb gd ge
    (fun t ht => (comm t (A ht)).symm.trans_le (left t ht)) right
  let h := fun t => f (g t)
  have ch : ContinuousOn h (Icc l r) := cf.comp cg mg
  have alt (x : ℝ) (hx : x ∈ Icc l r) : h x = g (f x) := comm x hx
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,aA⟩ (ch.mono A)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨e,eD⟩ (ch.mono D)
  let u := h s
  let v := h t
  have lu : l ≤ u := (mf (mg (A hs))).1
  have vr : v ≤ r := (mf (mg (D ht))).2
  have ua : u ≤ a := (hmin aA).trans (left a aA)
  have ev : e ≤ v := (right e eD).trans (hmax eD)
  have hA : h '' Icc a b = Icc u b := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨hmin hx,(left x hx).trans hx.2⟩
    · exact cover (ch.mono A) ⟨s,hs,rfl⟩ ⟨b,bA,by simp only [h,gb,fd]⟩
  have hD : h '' Icc d e = Icc d v := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨hx.1.trans (right x hx),hmax hx⟩
    · exact cover (ch.mono D) ⟨d,dD,by simp only [h,gd,fb]⟩ ⟨t,ht,rfl⟩
  have gC : g '' Icc c d ⊆ Icc u b := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cf.mono A) ⟨a,aA,fa⟩ ⟨b,bA,fb⟩ hy
    rw [← hA]
    exact ⟨x,hx,alt x (A hx)⟩
  have fB : f '' Icc b c ⊆ Icc d v := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cg.mono D) ⟨d,dD,gd⟩ ⟨e,eD,ge⟩ hy
    rw [← hD]
    exact ⟨x,hx,rfl⟩
  refine ⟨u,v,lu,ua,ev,vr,hA,hD,?_,?_,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cg.mono A) ⟨b,bA,gb⟩ ⟨a,aA,ga⟩ hy
    rw [← hA]
    exact ⟨x,hx,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := cover (cf.mono D) ⟨e,eD,fe⟩ ⟨d,dD,fd⟩ hy
    rw [← hD]
    exact ⟨x,hx,alt x (D hx)⟩
  · have hfs := fA (mem_image_of_mem f hs)
    obtain ⟨z,hz,heq⟩ := cover (cf.mono C) ⟨d,right_mem_Icc.mpr cd.le,fd⟩
      ⟨c,left_mem_Icc.mpr cd.le,fc⟩ (show f s ∈ Icc b e from ⟨hfs.1,hfs.2.trans de.le⟩)
    have hu : f (g z) = u := (comm z (C hz)).trans ((congrArg g heq).trans (alt s (A hs)).symm)
    have gz := gC (mem_image_of_mem g hz)
    have low : g z ≤ a := by
      by_contra! high
      have hle := (fA (mem_image_of_mem f (show g z ∈ Icc a b from ⟨high.le,gz.2⟩))).1
      exact ab.not_ge (hle.trans (hu.trans_le ua))
    exact cover (cf.mono (Icc_subset_Icc lu (ab.le.trans br)))
      ⟨g z,⟨gz.1,low⟩,hu⟩ ⟨a,right_mem_Icc.mpr ua,fa⟩
  · have hgt := gD (mem_image_of_mem g ht)
    obtain ⟨z,hz,heq⟩ := cover (cg.mono B) ⟨c,right_mem_Icc.mpr bc.le,gc⟩
      ⟨b,left_mem_Icc.mpr bc.le,gb⟩ (show g t ∈ Icc a d from ⟨ab.le.trans hgt.1,hgt.2⟩)
    have hv : g (f z) = v := (comm z (B hz)).symm.trans (congrArg f heq)
    have fz := fB (mem_image_of_mem f hz)
    have high : e ≤ f z := by
      by_contra! low
      have hle := (gD (mem_image_of_mem g (show f z ∈ Icc d e from ⟨fz.1,low.le⟩))).2
      exact de.not_ge (ev.trans (hv.symm.trans_le hle))
    exact cover (cg.mono (Icc_subset_Icc (ld.trans de.le) vr))
      ⟨e,left_mem_Icc.mpr ev,ge⟩ ⟨f z,⟨high,fz.2⟩,hv⟩

private theorem finish_ranges {l r a b c d e u v : ℝ} {f g : ℝ → ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (lu : l ≤ u) (ua : u ≤ a) (ev : e ≤ v) (vr : v ≤ r)
    (cf : ContinuousOn f (Icc l r)) (cg : ContinuousOn g (Icc l r))
    (comm : ∀ t ∈ Icc l r, f (g t) = g (f t))
    (fa : f a = c) (ga : g a = e)
    (fe : f e = a) (ge : g e = c)
    (pos : ∀ t ∈ Icc u a, t ≤ f (g t)) (neg : ∀ t ∈ Icc e v, f (g t) ≤ t)
    (hA : (fun t => f (g t)) '' Icc a b = Icc u b)
    (hD : (fun t => f (g t)) '' Icc d e = Icc d v)
    (fD : f '' Icc d e ⊆ Icc u b) (gA : g '' Icc a b ⊆ Icc d v)
    (fP : Icc u c ⊆ f '' Icc u a) (gQ : Icc c v ⊆ g '' Icc e v) :
    ∃ t ∈ Icc l r, f t = t ∧ g t = t := by
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ce := cd.trans de
  have ad := ac.trans cd
  have be := bd.trans de
  have ae := ad.trans de
  have er := ev.trans vr
  have la := lu.trans ua
  have ar := ae.le.trans er
  have ub := ua.trans_lt ab
  have dv := de.trans_le ev
  have ud := ua.trans_lt ad
  have bv := be.trans_le ev
  have subA : Icc a b ⊆ Icc l r := Icc_subset_Icc la (be.le.trans er)
  have subD : Icc d e ⊆ Icc l r := Icc_subset_Icc (la.trans ad.le) er
  have subP : Icc u a ⊆ Icc l r := Icc_subset_Icc lu ar
  have subQ : Icc e v ⊆ Icc l r := Icc_subset_Icc (la.trans ae.le) vr
  -- If g also reaches the lower extremum on the left, the sign there
  -- forces the whole transition from f = u to f = y to occur at u.
  have left (y : ℝ) (hy : y ∈ Icc u a) (gy : g y = u) :
      ∃ t ∈ Icc l r, f t = t ∧ g t = t := by
    obtain ⟨p,hp,fp⟩ := fP (show u ∈ Icc u c from ⟨le_rfl,ua.trans ac.le⟩)
    have sub : Icc p a ⊆ Icc u a := Icc_subset_Icc hp.1 le_rfl
    obtain ⟨t,ht,ft⟩ := intermediate_value_Icc hp.2 (cf.mono (sub.trans subP))
      (show y ∈ Icc (f p) (f a) by rw [fp,fa]; exact ⟨hy.1,hy.2.trans ac.le⟩)
    have tu := pos t (sub ht)
    rw [comm t (subP (sub ht)),ft,gy] at tu
    have pt := le_antisymm ht.1 (tu.trans hp.1)
    have yu : y = u := ft.symm.trans ((congrArg f pt.symm).trans fp)
    have pu := le_antisymm (ht.1.trans tu) hp.1
    exact ⟨u,⟨lu,ua.trans ar⟩,(congrArg f pu.symm).trans fp,(congrArg g yu.symm).trans gy⟩
  have right (y : ℝ) (hy : y ∈ Icc e v) (fy : f y = v) :
      ∃ t ∈ Icc l r, f t = t ∧ g t = t := by
    obtain ⟨q,hq,gq⟩ := gQ (show v ∈ Icc c v from ⟨ce.le.trans ev,le_rfl⟩)
    have sub : Icc e q ⊆ Icc e v := Icc_subset_Icc le_rfl hq.2
    obtain ⟨t,ht,gt⟩ := intermediate_value_Icc hq.1 (cg.mono (sub.trans subQ))
      (show y ∈ Icc (g e) (g q) by rw [ge,gq]; exact ⟨ce.le.trans hy.1,hy.2⟩)
    have vt := neg t (sub ht)
    rw [gt,fy] at vt
    have tq := le_antisymm ht.2 (hq.2.trans vt)
    have yv : y = v := gt.symm.trans ((congrArg g tq).trans gq)
    have qv := le_antisymm hq.2 (vt.trans ht.2)
    exact ⟨v,⟨(la.trans ae.le).trans ev,vr⟩,(congrArg f yv.symm).trans fy,
      (congrArg g qv.symm).trans gq⟩
  obtain ⟨s,hs,hsu⟩ := hA.symm ▸ (show u ∈ Icc u b from ⟨le_rfl,ub.le⟩)
  obtain ⟨t,ht,htv⟩ := hD.symm ▸ (show v ∈ Icc d v from ⟨dv.le,le_rfl⟩)
  change f (g s) = u at hsu
  change f (g t) = v at htv
  rw [comm t (subD ht)] at htv
  have gs := gA (mem_image_of_mem g hs)
  have ft := fD (mem_image_of_mem f ht)
  -- The whole left exterior lies in f(D) in this case. Its image under
  -- g stays in h(D), yet its image under the composite must reach v.
  by_cases h : u ∈ f '' Icc d e
  · obtain ⟨p,hp,fp⟩ := fP (show f t ∈ Icc u c from ⟨ft.1,ft.2.trans bc.le⟩)
    have high : f (g p) = v := by rw [comm p (subP hp),fp,htv]
    have ha : a ∈ f '' Icc d e := ⟨e,⟨de.le,le_rfl⟩,fe⟩
    obtain ⟨w,hw,fw⟩ := cover (cf.mono subD) h ha hp
    have gp : g p ∈ Icc d v := by
      rw [← hD]
      exact ⟨w,hw,(comm w (subD hw)).trans (congrArg g fw)⟩
    have ep : e ≤ g p := by
      by_contra! low
      have wrong := (fD (mem_image_of_mem f (show g p ∈ Icc d e from ⟨gp.1,low.le⟩))).2
      rw [high] at wrong
      exact bv.not_ge wrong
    exact right (g p) ⟨ep,gp.2⟩ high
  by_cases k : v ∈ g '' Icc a b
  · obtain ⟨q,hq,gq⟩ := gQ (show g s ∈ Icc c v from ⟨cd.le.trans gs.1,gs.2⟩)
    have low : g (f q) = u := by rw [← comm q (subQ hq),gq,hsu]
    have he : e ∈ g '' Icc a b := ⟨a,⟨le_rfl,ab.le⟩,ga⟩
    obtain ⟨w,hw,gw⟩ := cover (cg.mono subA) he k hq
    have fq : f q ∈ Icc u b := by
      rw [← hA]
      exact ⟨w,hw,congrArg f gw⟩
    have qa : f q ≤ a := by
      by_contra! high
      have wrong := (gA (mem_image_of_mem g (show f q ∈ Icc a b from ⟨high.le,fq.2⟩))).1
      rw [low] at wrong
      exact ud.not_ge wrong
    exact left (f q) ⟨fq.1,qa⟩ low
  -- Otherwise g traverses g(s) strictly after f(t), taking h to u too late.
  have es : e < g s := by
    by_contra! bad
    exact h ⟨g s,⟨gs.1,bad⟩,hsu⟩
  have sv : g s < v := lt_of_le_of_ne gs.2 (fun eq => k ⟨s,hs,eq⟩)
  have ta : f t < a := by
    by_contra! bad
    exact k ⟨f t,⟨bad,ft.2⟩,htv⟩
  have sub : Icc (f t) a ⊆ Icc u a := Icc_subset_Icc ft.1 le_rfl
  obtain ⟨w,hw,gw⟩ := intermediate_value_Icc' ta.le (cg.mono (sub.trans subP))
    (show g s ∈ Icc (g a) (g (f t)) by rw [ga,htv]; exact ⟨es.le,sv.le⟩)
  have wu := pos w (sub hw)
  rw [gw,hsu] at wu
  have wt := le_antisymm (wu.trans ft.1) hw.1
  exact (sv.ne (gw.symm.trans ((congrArg g wt).trans htv))).elim



/-- For 985674321, the five central landmarks exhibit the five-crossing
pattern. The exterior signs needed for this smaller configuration hold on
the adjacent gaps. Two forced excursions show this is sufficient. -/
private theorem central :
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) →
    ∀ x : ℕ → ℝ, StrictMono x → Icc (x 1) (x 9) ⊆ Icc (0:ℝ) 1 →
      (∀ j, 1 ≤ j → j ≤ 9 →
        f (x j) = x ([9,8,5,6,7,4,3,2,1].getD (j-1) 0) ∧ g (x j) = x ([9,8,7,6,3,4,5,2,1].getD (j-1) 0)) →
      (∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) →
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) → (∀ t ∈ Icc (x 9) 1, f (g t) ≤ t) →
      ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
  intro f g cf cg mf mg comm x xs unit act sg _ _
  let A (i : ℕ) := Icc (x i) (x (i+1))
  have mono {i j : ℕ} (h : i ≤ j) := xs.monotone h
  have sub {i : ℕ} (hi : 1 ≤ i ∧ i < 9) : A i ⊆ Icc (0:ℝ) 1 :=
    (Icc_subset_Icc (mono hi.1) (mono hi.2)).trans unit
  have f2 : f (x 2) = x 8 := (act 2 (by decide) (by decide)).1
  have g2 : g (x 2) = x 8 := (act 2 (by decide) (by decide)).2
  have f3 : f (x 3) = x 5 := (act 3 (by decide) (by decide)).1
  have g3 : g (x 3) = x 7 := (act 3 (by decide) (by decide)).2
  have f4 : f (x 4) = x 6 := (act 4 (by decide) (by decide)).1
  have g4 : g (x 4) = x 6 := (act 4 (by decide) (by decide)).2
  have f5 : f (x 5) = x 7 := (act 5 (by decide) (by decide)).1
  have g5 : g (x 5) = x 3 := (act 5 (by decide) (by decide)).2
  have f6 : f (x 6) = x 4 := (act 6 (by decide) (by decide)).1
  have g6 : g (x 6) = x 4 := (act 6 (by decide) (by decide)).2
  have f7 : f (x 7) = x 3 := (act 7 (by decide) (by decide)).1
  have g7 : g (x 7) = x 5 := (act 7 (by decide) (by decide)).2
  have f8 : f (x 8) = x 2 := (act 8 (by decide) (by decide)).1
  have g8 : g (x 8) = x 2 := (act 8 (by decide) (by decide)).2
  have s2 : ∀ t ∈ A 2, t ≤ f (g t) := sg 2 (by decide) (by decide)
  have s3 : ∀ t ∈ A 3, f (g t) ≤ t := sg 3 (by decide) (by decide)
  have s4 : ∀ t ∈ A 4, t ≤ f (g t) := sg 4 (by decide) (by decide)
  have s5 : ∀ t ∈ A 5, f (g t) ≤ t := sg 5 (by decide) (by decide)
  have s6 : ∀ t ∈ A 6, t ≤ f (g t) := sg 6 (by decide) (by decide)
  have s7 : ∀ t ∈ A 7, f (g t) ≤ t := sg 7 (by decide) (by decide)

  have s3' : ∀ t ∈ A 3, g (f t) ≤ t := fun t h =>
    (comm t (sub (by decide) h)).symm.trans_le (s3 t h)
  have s4' : ∀ t ∈ A 4, t ≤ g (f t) := fun t h =>
    (s4 t h).trans_eq (comm t (sub (by decide) h))
  have ab := xs (by decide : 3 < 4)
  have bc := xs (by decide : 4 < 5)
  have cd := xs (by decide : 5 < 6)
  have de := xs (by decide : 6 < 7)
  have la := (sub (by decide : 1 ≤ 3 ∧ 3 < 9) (left_mem_Icc.mpr ab.le)).1
  have er := (sub (by decide : 1 ≤ 6 ∧ 6 < 9) (right_mem_Icc.mpr de.le)).2
  obtain ⟨fA,gD⟩ := barriers ab bc cd de (cf.mono (sub (by decide)))
    (cg.mono (sub (by decide))) f3 f4 f6 g4 g6 g7 s3' s6
  obtain ⟨u,v,lu,ua,ev,vr,hA,hD,fD,gA,fP,gQ⟩ :=
    ranges ab bc cd de la er cf cg mf mg comm f3 f4 f5 f6 f7 g3 g4 g5 g6 g7 s3 s6
  -- In the fifth gap f passes through x₅. At such a point z the value
  -- g(z) lies in the second gap, where f attains x₃.
  have excursion : x 3 ∈ f '' A 2 := by
    obtain ⟨z,hz,e⟩ := intermediate_value_Icc' cd.le (cf.mono (sub (by decide)))
      (show x 5 ∈ Icc (f (x 6)) (f (x 5)) by rw [f6,f5]; exact ⟨bc.le,(cd.trans de).le⟩)
    have h : f (g z) = x 3 := (comm z (sub (by decide) hz)).trans ((congrArg g e).trans g5)
    have subz : Icc (x 5) z ⊆ A 5 := Icc_subset_Icc le_rfl hz.2
    have low : x 2 ≤ g z := by
      by_contra! bad
      obtain ⟨w,hw,gw⟩ := intermediate_value_Icc' hz.1 (cg.mono (subz.trans (sub (by decide))))
        (show x 2 ∈ Icc (g z) (g (x 5)) from ⟨bad.le,(mono (by decide)).trans_eq g5.symm⟩)
      have d := s5 w (subz hw)
      rw [gw,f2] at d
      exact (xs (by decide : 6 < 8)).not_ge (d.trans (subz hw).2)
    have high : g z ≤ x 4 := by
      by_contra! bad
      obtain ⟨w,hw,gw⟩ := intermediate_value_Icc hz.1 (cg.mono (subz.trans (sub (by decide))))
        (show x 4 ∈ Icc (g (x 5)) (g z) from ⟨g5.trans_le ab.le,bad.le⟩)
      have d := s5 w (subz hw)
      rw [gw,f4] at d
      have ez := le_antisymm hz.2 (d.trans hw.2)
      exact bc.ne (f6.symm.trans ((congrArg f ez.symm).trans e))
    refine ⟨g z,⟨low,?_⟩,h⟩
    by_contra! bad
    have d := s3' (g z) ⟨bad.le,high⟩
    rw [h,g3] at d
    exact (xs (by decide : 4 < 7)).not_ge (d.trans high)
  -- Dually g attains x₇ in the seventh gap.
  have excursion' : x 7 ∈ g '' A 7 := by
    obtain ⟨z,hz,e⟩ := intermediate_value_Icc' bc.le (cg.mono (sub (by decide)))
      (show x 5 ∈ Icc (g (x 5)) (g (x 4)) by rw [g5,g4]; exact ⟨(ab.trans bc).le,cd.le⟩)
    have h : g (f z) = x 7 := (comm z (sub (by decide) hz)).symm.trans ((congrArg f e).trans f5)
    have subz : Icc z (x 5) ⊆ A 4 := Icc_subset_Icc hz.1 le_rfl
    have high : f z ≤ x 8 := by
      by_contra! bad
      obtain ⟨w,hw,fw⟩ := intermediate_value_Icc' hz.2 (cf.mono (subz.trans (sub (by decide))))
        (show x 8 ∈ Icc (f (x 5)) (f z) from ⟨f5.trans_le (mono (by decide)),bad.le⟩)
      have d := s4' w (subz hw)
      rw [fw,g8] at d
      exact (xs (by decide : 2 < 4)).not_ge ((subz hw).1.trans d)
    have low : x 6 ≤ f z := by
      by_contra! bad
      obtain ⟨w,hw,fw⟩ := intermediate_value_Icc hz.2 (cf.mono (subz.trans (sub (by decide))))
        (show x 6 ∈ Icc (f z) (f (x 5)) from ⟨bad.le,de.le.trans_eq f5.symm⟩)
      have d := s4' w (subz hw)
      rw [fw,g6] at d
      have ez := le_antisymm (hw.1.trans d) hz.1
      exact cd.ne (e.symm.trans ((congrArg g ez).trans g4))
    refine ⟨f z,⟨?_,high⟩,h⟩
    by_contra! bad
    have d := s6 (f z) ⟨low,bad.le⟩
    rw [h,f7] at d
    exact (xs (by decide : 3 < 6)).not_ge (low.trans d)
  -- Consequently f(A₃) ⊆ f(A₂) and g(A₆) ⊆ g(A₇). Transport each
  -- inclusion through the other factor to bound the extrema.
  have u2 : x 2 ≤ u := by
    obtain ⟨t,ht,et⟩ := hA.symm ▸ (show u ∈ Icc u (x 4) from left_mem_Icc.mpr (ua.trans ab.le))
    have fc := fA (mem_image_of_mem f ht)
    obtain ⟨r,hr,fr⟩ := cover (cf.mono (sub (by decide : 1 ≤ 2 ∧ 2 < 9))) excursion
      ⟨_,left_mem_Icc.mpr (mono (by decide)),f2⟩
      (show f t ∈ Icc (x 3) (x 8) from ⟨ab.le.trans fc.1,fc.2.trans (mono (by decide))⟩)
    exact (hr.1.trans (s2 r hr)).trans_eq ((comm r (sub (by decide) hr)).trans
      ((congrArg g fr).trans ((comm t (sub (by decide) ht)).symm.trans et)))
  have v8 : v ≤ x 8 := by
    obtain ⟨t,ht,et⟩ := hD.symm ▸ (show v ∈ Icc (x 6) v from right_mem_Icc.mpr (de.le.trans ev))
    have gc := gD (mem_image_of_mem g ht)
    obtain ⟨r,hr,gr⟩ := cover (cg.mono (sub (by decide : 1 ≤ 7 ∧ 7 < 9)))
      ⟨_,right_mem_Icc.mpr (mono (by decide)),g8⟩ excursion'
      (show g t ∈ Icc (x 2) (x 7) from ⟨(mono (by decide)).trans gc.1,gc.2.trans de.le⟩)
    exact (et.symm.trans (congrArg f gr.symm)).trans_le ((s7 r hr).trans hr.2)
  exact finish_ranges ab bc cd de lu ua ev vr cf cg comm f3 g3 f7 g7
    (fun t h => s2 t ⟨u2.trans h.1,h.2⟩) (fun t h => s7 t ⟨h.1,h.2.trans v8⟩)
    hA hD fD gA fP gQ

/-- For 567894321 use landmarks 1, 2, 5, 8, 9. The fourth and fifth
gaps supply the missing transitions for the extremum argument. -/
private theorem outside :
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) →
    ∀ x : ℕ → ℝ, StrictMono x → Icc (x 1) (x 9) ⊆ Icc (0:ℝ) 1 →
      (∀ j, 1 ≤ j → j ≤ 9 →
        f (x j) = x ([5,6,7,8,9,4,3,2,1].getD (j-1) 0) ∧ g (x j) = x ([9,8,7,6,1,2,3,4,5].getD (j-1) 0)) →
      (∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) →
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) → (∀ t ∈ Icc (x 9) 1, f (g t) ≤ t) →
      ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by

  intro f g cf cg mf mg comm x xs unit act sg pos neg
  let A (i : ℕ) := Icc (x i) (x (i+1))
  let h (t : ℝ) := f (g t)
  have mono {i j : ℕ} (h : i ≤ j) := xs.monotone h
  have sub {i : ℕ} (hi : 1 ≤ i ∧ i < 9) : A i ⊆ Icc (0:ℝ) 1 :=
    (Icc_subset_Icc (mono hi.1) (mono hi.2)).trans unit
  have inc : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → x i < x j := fun _ _ _ l _ => xs l
  have sg' : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ A i,
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    intro i a b t ht
    rw [← comm t (sub ⟨a,b⟩ ht)]
    exact sg i a b t ht
  obtain ⟨_,across,wall⟩ := images f g x [5,6,7,8,9,4,3,2,1] [9,8,7,6,1,2,3,4,5] inc
    (cf.mono unit) (cg.mono unit) (fun t h => comm t (unit h)) act sg
  obtain ⟨_,across',wall'⟩ := images g f x [9,8,7,6,1,2,3,4,5] [5,6,7,8,9,4,3,2,1] inc
    (cg.mono unit) (cf.mono unit) (fun t h => (comm t (unit h)).symm)
    (fun i a b => (act i a b).symm) sg'
  have left : ∀ t ∈ A 1, h t ≤ t := sg 1 (by decide) (by decide)
  have right : ∀ t ∈ A 8, t ≤ h t := sg 8 (by decide) (by decide)
  have ab := xs (by decide : 1 < 2)
  have bc := xs (by decide : 2 < 5)
  have cd := xs (by decide : 5 < 8)
  have de := xs (by decide : 8 < 9)
  have ch : ContinuousOn h (Icc 0 1) := cf.comp cg mg
  have A1 : A 1 ⊆ Icc (0:ℝ) 1 := sub (by decide)
  have A8 : A 8 ⊆ Icc (0:ℝ) 1 := sub (by decide)
  obtain ⟨s,hs,min⟩ := isCompact_Icc.exists_isMinOn ⟨_,left_mem_Icc.mpr ab.le⟩ (ch.mono A1)
  obtain ⟨t,ht,max⟩ := isCompact_Icc.exists_isMaxOn ⟨_,right_mem_Icc.mpr de.le⟩ (ch.mono A8)
  let u := h s
  let v := h t
  have lu : 0 ≤ u := (mf (mg (A1 hs))).1
  have vr : v ≤ 1 := (mf (mg (A8 ht))).2
  have ua : u ≤ x 1 := (min (left_mem_Icc.mpr ab.le)).trans
    (left _ (left_mem_Icc.mpr ab.le))
  have ev : x 9 ≤ v := (right _ (right_mem_Icc.mpr de.le)).trans
    (max (right_mem_Icc.mpr de.le))
  have hA : h '' A 1 = Icc u (x 2) := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨min hy,(left _ hy).trans hy.2⟩
    · have h2 : h (x 2) = x 2 :=
        (congrArg f (show g (x 2) = x 8 from (act 2 (by decide) (by decide)).2)).trans
          (act 8 (by decide) (by decide)).1
      exact cover (ch.mono A1) ⟨s,hs,rfl⟩ ⟨_,right_mem_Icc.mpr ab.le,h2⟩
  have hD : h '' A 8 = Icc (x 8) v := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨hy.1.trans (right _ hy),max hy⟩
    · have h8 : h (x 8) = x 8 :=
        (congrArg f (show g (x 8) = x 4 from (act 8 (by decide) (by decide)).2)).trans
          (act 4 (by decide) (by decide)).1
      exact cover (ch.mono A8) ⟨_,left_mem_Icc.mpr de.le,h8⟩ ⟨t,ht,rfl⟩
  have fD : f '' A 8 ⊆ Icc u (x 2) := by
    rw [← hA]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨w,hw,gw⟩ := across' 1 8 9 (by decide) hy
    exact ⟨w,hw,congrArg f gw⟩
  have gA : g '' A 1 ⊆ Icc (x 8) v := by
    rw [← hD]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨w,hw,fw⟩ := across 8 1 2 (by decide) hy
    exact ⟨w,hw,(comm w (A8 hw)).trans (congrArg g fw)⟩
  have fP : Icc u (x 5) ⊆ f '' Icc u (x 1) := by
    have low : x 4 ≤ f s := wall 1 4 true (by decide) s hs
    have high : f s ≤ x 6 := wall 1 6 false (by decide) s hs
    obtain ⟨z,hz,fz⟩ := across 5 4 9 (by decide)
      (show f s ∈ Icc (x 4) (x 9) from ⟨low,high.trans (mono (by decide))⟩)
    have hu : f (g z) = u := (comm z (sub (by decide) hz)).trans
      ((congrArg g fz).trans (comm s (A1 hs)).symm)
    have gz : g z ∈ Icc u (x 2) := by
      rw [← hA]
      obtain ⟨w,hw,fw⟩ := across 1 5 6 (by decide) hz
      exact ⟨w,hw,(comm w (A1 hw)).trans (congrArg g fw)⟩
    have small : g z ≤ x 1 := by
      by_contra! bad
      have l : x 4 ≤ f (g z) := wall 1 4 true (by decide) _ ⟨bad.le,gz.2⟩
      exact (xs (by decide : 1 < 4)).not_ge ((l.trans_eq hu).trans ua)
    exact cover (cf.mono (Icc_subset_Icc lu (A1 (left_mem_Icc.mpr ab.le)).2))
      ⟨_,⟨gz.1,small⟩,hu⟩ ⟨_,right_mem_Icc.mpr ua,(act 1 (by decide) (by decide)).1⟩
  have gQ : Icc (x 5) v ⊆ g '' Icc (x 9) v := by
    have low : x 4 ≤ g t := wall' 8 4 true (by decide) t ht
    have high : g t ≤ x 6 := wall' 8 6 false (by decide) t ht
    obtain ⟨z,hz,gz⟩ := across' 4 1 6 (by decide)
      (show g t ∈ Icc (x 1) (x 6) from ⟨(mono (by decide)).trans low,high⟩)
    have hv : g (f z) = v := (comm z (sub (by decide) hz)).symm.trans (congrArg f gz)
    have fz : f z ∈ Icc (x 8) v := by
      rw [← hD]
      obtain ⟨w,hw,gw⟩ := across' 8 4 5 (by decide) hz
      exact ⟨w,hw,congrArg f gw⟩
    have big : x 9 ≤ f z := by
      by_contra! bad
      have l : g (f z) ≤ x 6 := wall' 8 6 false (by decide) _ ⟨fz.1,bad.le⟩
      exact (xs (by decide : 6 < 9)).not_ge ((ev.trans_eq hv.symm).trans l)
    exact cover (cg.mono (Icc_subset_Icc (A8 (right_mem_Icc.mpr de.le)).1 vr))
      ⟨_,left_mem_Icc.mpr ev,(act 9 (by decide) (by decide)).2⟩ ⟨_,⟨big,fz.2⟩,hv⟩
  exact finish_ranges ab bc cd de lu ua ev vr cf cg comm
    (act 1 (by decide) (by decide)).1 (act 1 (by decide) (by decide)).2
    (act 9 (by decide) (by decide)).1 (act 9 (by decide) (by decide)).2
    (fun t h => pos t ⟨lu.trans h.1,h.2⟩) (fun t h => neg t ⟨h.1,h.2.trans vr⟩)
    hA hD fD gA fP gQ

end NineCrossing

open NineCrossing Set in
theorem ElevenCrossing.nine : OMA.R_mo_200568_R1.H3 := by
  intro f g cf cg mf mg comm _ word hw x xs marks sg left right
  have inc : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 9 → x i < x j := fun _ _ _ l _ => xs l
  have unit : Icc (x 1) (x 9) ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (marks 1 (by decide) (by decide)).1.1 (marks 9 (by decide) (by decide)).1.2
  have com : ∀ t ∈ Icc (x 1) (x 9), f (g t) = g (f t) := fun t h => comm t (unit h)
  have com' : ∀ t ∈ Icc (x 1) (x 9), g (f t) = f (g t) := fun t h => (com t h).symm
  have sg' : ∀ i : ℕ, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    intro i hi hu t ht
    have sub : Icc (x i) (x (i+1)) ⊆ Icc (x 1) (x 9) :=
      Icc_subset_Icc (xs.monotone hi) (xs.monotone hu)
    rw [← com t (sub ht)]
    exact sg i hi hu t ht
  have swap : ∀ t ∈ Icc (0:ℝ) 1, g (f t) = f (g t) := fun t h => (comm t h).symm
  have left' : ∀ t ∈ Icc 0 (x 1), t ≤ g (f t) := fun t h =>
    (left t h).trans_eq (comm t ⟨h.1,h.2.trans (marks 1 (by decide) (by decide)).1.2⟩)
  have right' : ∀ t ∈ Icc (x 9) 1, g (f t) ≤ t := fun t h =>
    (swap t ⟨(marks 9 (by decide) (by decide)).1.1.trans h.1,h.2⟩).trans_le (right t h)
  have rev : (∃ t ∈ Icc (0:ℝ) 1, g t = t ∧ f t = t) → ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
    rintro ⟨t,h,a,b⟩
    exact ⟨t,h,b,a⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine outer f g cf cg mf mg comm x xs unit ?_ sg left right
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine outside f g cf cg mf mg comm x xs unit ?_ sg left right
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (blocked f g x [5,6,9,8,7,4,1,2,3] [7,8,9,6,1,2,5,4,3]
      (by decide) inc (cf.mono unit) (cg.mono unit) com ?_ sg)
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (blocked f g x [5,6,9,8,7,4,3,2,1] [9,8,7,6,1,2,5,4,3]
      (by decide) inc (cf.mono unit) (cg.mono unit) com ?_ sg)
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (reflected g f x [5,6,9,8,7,4,1,2,3] [7,8,9,6,1,2,5,4,3]
      (by decide) inc (cg.mono unit) (cf.mono unit) com' ?_ sg')
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (10-i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (reflected g f x [5,6,9,8,7,4,3,2,1] [9,8,7,6,1,2,5,4,3]
      (by decide) inc (cg.mono unit) (cf.mono unit) com' ?_ sg')
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (10-i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine rev (outer g f cg cf mg mf swap x xs unit ?_ sg' left' right')
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (blocked g f x [5,6,9,8,7,4,1,2,3] [7,8,9,6,1,2,5,4,3]
      (by decide) inc (cg.mono unit) (cf.mono unit) com' ?_ sg')
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (reflected f g x [5,6,9,8,7,4,1,2,3] [7,8,9,6,1,2,5,4,3]
      (by decide) inc (cf.mono unit) (cg.mono unit) com ?_ sg)
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (10-i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine central f g cf cg mf mg comm x xs unit ?_ sg left right
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine rev (outside g f cg cf mg mf swap x xs unit ?_ sg' left' right')
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (blocked g f x [5,6,9,8,7,4,3,2,1] [9,8,7,6,1,2,5,4,3]
      (by decide) inc (cg.mono unit) (cf.mono unit) com' ?_ sg')
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine False.elim (reflected f g x [5,6,9,8,7,4,3,2,1] [9,8,7,6,1,2,5,4,3]
      (by decide) inc (cf.mono unit) (cg.mono unit) com ?_ sg)
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (10-i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
  · refine rev (central g f cg cf mg mf swap x xs unit ?_ sg' left' right')
    intro i hi hu
    obtain ⟨_,u,v⟩ := marks (i) (by omega) (by omega)
    rw [u,v]
    interval_cases i <;> exact ⟨rfl,rfl⟩
