import Words

/-!
# An interval cycle forcing infinitely many fixed points of the square

Write H for f ∘ g and Iᵢ for the gap [xᵢ,xᵢ₊₁]. A covering cycle
I₄ → R → I₇ → I₄ → I₄ with arrows f, g, f, g gives a two-cycle
of H in I₄ and I₇. Under f that pair moves into a region in which
one endpoint is always strictly beyond x₁₁. Since f is injective on
Fix(H²), the original pair cannot have a finite forward orbit there.
-/

open Set

namespace ElevenCrossing

/-- Only these image bounds and coverings are needed. -/
structure TransientBounds (f g : ℝ → ℝ) (x : ℕ → ℝ) (v : ℝ) : Prop where
  above : x 11 < v
  cap : v ≤ 1
  fR : MapsTo f (Icc (x 11) v) (Icc (x 2) (x 8))
  f4 : MapsTo f (Icc (x 4) (x 5)) (Icc (x 8) v)
  f6 : MapsTo f (Icc (x 6) (x 7)) (Icc (x 8) v)
  gHigh : MapsTo g (Icc (x 8) (x 11)) (Iic (x 8))
  gLow : MapsTo g (Icc (x 2) (x 4)) (Ici (x 8))
  f4R : SurjOn f (Icc (x 4) (x 5)) (Icc (x 11) v)
  gR7 : SurjOn g (Icc (x 11) v) (Icc (x 7) (x 8))
  f74 : SurjOn f (Icc (x 7) (x 8)) (Icc (x 4) (x 5))
  g44 : SurjOn g (Icc (x 4) (x 5)) (Icc (x 4) (x 5))

end ElevenCrossing
