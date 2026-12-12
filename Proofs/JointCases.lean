import Joint2
import Joint9
import Joint17

/-! All eight surviving rank orders, including reversal and exchange. -/
namespace ElevenCrossing.Joint
open Set OMA.S_mo_200568
variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {i j : ℕ} {w : List ℕ}

theorem Repeat.swap (p : Repeat g f x i j) : Repeat f g x i j := by
  obtain ⟨t,h,a,b⟩ := p
  exact ⟨t,h,b,a⟩

theorem Repeat.reverse (p : Repeat (reflMap f) (reflMap g) (reflPts x) i j)
    (il : 1 ≤ i) (ih : i ≤ 11) (jl : 1 ≤ j) (jh : j < 11) :
    Repeat f g x (12-i) (11-j) := by
  obtain ⟨t,⟨a,b⟩,s,u⟩ := p
  rw [reflPts_eq jl jh.le] at a
  rw [reflPts_eq (by omega) (by omega),show 12-(j+1) = 11-j by omega] at b
  simp only [reflMap, reflPts_eq il ih,sub_sub_cancel,sub_right_inj] at s u
  refine ⟨1-t,⟨?_,?_⟩,s,u⟩
  · linarith
  · rw [show 11-j+1 = 12-j by omega]
    linarith

def OuterFour (f g : ℝ → ℝ) (x : ℕ → ℝ) :=
  (Repeat f g x 8 2 ∧ Repeat f g x 6 4 ∧ Repeat f g x 4 7 ∧ Repeat f g x 2 9) ∨
  (Repeat f g x 10 2 ∧ Repeat f g x 8 4 ∧ Repeat f g x 6 7 ∧ Repeat f g x 4 9)

theorem OuterFour.swap (h : OuterFour g f x) : OuterFour f g x := by
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact Or.inl ⟨a.swap,b.swap,c.swap,d.swap⟩
  · exact Or.inr ⟨a.swap,b.swap,c.swap,d.swap⟩

private theorem fromC (c : Config f g x) (t : Thin f g x)
    (r : Realizes f g x [3,4,7,8,11,10,9,6,5,2,1]) : OuterFour f g x := by
  obtain ⟨a,b,u,d⟩ := row2 c t r
  exact Or.inl ⟨u,a,b,d⟩

private theorem fromMirror (c : Config f g x) (t : Thin f g x)
    (r : Realizes f g x [11,10,7,6,3,2,1,4,5,8,9]) : OuterFour f g x := by
  have h : Realizes (reflMap f) (reflMap g) (reflPts x) [3,4,7,8,11,10,9,6,5,2,1] := by
    intro k lo hi
    interval_cases k <;> constructor
    · exact mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1
    · exact mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2
    · exact mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1
    · exact mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2
    · exact mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1
    · exact mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2
    · exact mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1
    · exact mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2
    · exact mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1
    · exact mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2
    · exact mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1
    · exact mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2
    · exact mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1
    · exact mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2
    · exact mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1
    · exact mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2
    · exact mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1
    · exact mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2
    · exact mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1
    · exact mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2
    · exact mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1
    · exact mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2
  obtain ⟨a,b,u,d⟩ := row2 c.reflect (t.reflect c) h
  exact Or.inr ⟨d.reverse (by decide) (by decide) (by decide) (by decide),
    b.reverse (by decide) (by decide) (by decide) (by decide),
    a.reverse (by decide) (by decide) (by decide) (by decide),
    u.reverse (by decide) (by decide) (by decide) (by decide)⟩

theorem third (c : Config f g x) (t : Thin f g x) (r : Realizes f g x w)
    (hw : w ∈ thirdClass) : OuterFour f g x := by
  simp only [thirdClass, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact fromC c t r
  · apply OuterFour.swap
    apply fromMirror c.swap (t.swap c)
    intro k lo hi
    interval_cases k <;> exact (r _ lo hi).symm
  · apply OuterFour.swap
    apply fromC c.swap (t.swap c)
    intro k lo hi
    interval_cases k <;> exact (r _ lo hi).symm
  · exact fromMirror c t r


def Pattern (f g : ℝ → ℝ) (x : ℕ → ℝ) :=
  (Repeat f g x 6 4 ∧ Repeat f g x 6 7) ∨
  (Repeat f g x 2 3 ∧ Repeat f g x 10 8) ∨ OuterFour f g x

theorem patterns (c : Config f g x) (t : Thin f g x) (r : Realizes f g x w)
    (hw : w ∈ survivors) : Pattern f g x := by
  change w ∈ _ :: _ :: _ :: _ :: thirdClass at hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl|rfl|rfl|rfl|h
  · exact Or.inl (row9 c t r)
  · have s : Realizes g f x [5,6,7,8,9,10,11,4,1,2,3] := by
      intro k lo hi
      interval_cases k <;> exact (r _ lo hi).symm
    obtain ⟨a,b⟩ := row9 c.swap (t.swap c) s
    exact Or.inl ⟨a.swap,b.swap⟩
  · exact Or.inr (Or.inl (row17 c t r))
  · have s : Realizes g f x [7,6,5,8,11,10,9,4,1,2,3] := by
      intro k lo hi
      interval_cases k <;> exact (r _ lo hi).symm
    obtain ⟨a,b⟩ := row17 c.swap (t.swap c) s
    exact Or.inr (Or.inl ⟨a.swap,b.swap⟩)
  · exact Or.inr (Or.inr (third c t r h))

end ElevenCrossing.Joint
