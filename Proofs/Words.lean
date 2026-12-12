import Base

open Set
namespace ElevenCrossing

def Thin (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t ∈ J, (t < x 1 ∨ x 11 < t) → f (g t) ≠ t

def Bridge (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ u v : ℝ, u ∈ Icc 0 (x 1) ∧ v ∈ Icc (x 11) 1 ∧
    (∃ t ∈ Icc u (x 1), v ≤ f (g t)) ∧ ∃ t ∈ Icc (x 11) v, f (g t) ≤ u

def Realizes (f g : ℝ → ℝ) (x : ℕ → ℝ) (w : List ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 11 →
    f (x i) = x (w.getD (i-1) 0) ∧ g (x i) = x (w.idxOf i+1)

def OuterCycle (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ a ∈ J, ∃ b ∈ J, a < x 1 ∧ x 11 < b ∧ f (g a) = b ∧ f (g b) = a

end ElevenCrossing
