import Base

/- Adapted from the statement by Sudharsan Rajendiran. The fixed set and domain are unchanged. -/
namespace OMA.S_mo_200568

/-- The fixed points of `f ∘ g` in `[0, 1]`. -/
def fixComp (f g : ℝ → ℝ) : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ f (g x) = x}

end OMA.S_mo_200568
