import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eleven crossings for commuting interval maps

SPDX-License-Identifier: Apache-2.0
The assumptions follow the crossing formulation of @UlteriorAI in
https://github.com/lefttosolve2/open-math-agents/pull/126548
and the configuration interface used by @asieke in
https://github.com/lefttosolve2/open-math-agents/pull/261682.
-/

namespace ElevenCrossing

open Set

abbrev J := Icc (0 : ℝ) 1

/-- The two maps commute and have no common fixed point. The landmark
gaps carry alternating weak signs, so additional contacts with the
diagonal inside a gap are allowed. -/
structure Config (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop where
  cf : ContinuousOn f J
  cg : ContinuousOn g J
  mf : MapsTo f J J
  mg : MapsTo g J J
  comm : ∀ t ∈ J, f (g t) = g (f t)
  apart : ∀ t ∈ J, ¬ (f t = t ∧ g t = t)
  xs : StrictMono x
  unit : ∀ i, 1 ≤ i → i ≤ 11 → x i ∈ J
  sg : ∀ i, 1 ≤ i → i < 11 → ∀ t ∈ Icc (x i) (x (i+1)),
    if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t
  left : ∀ t ∈ Icc 0 (x 1), t ≤ f (g t)
  right : ∀ t ∈ Icc (x 11) 1, f (g t) ≤ t

theorem Config.swap {f g x} (c : Config f g x) : Config g f x := by
  refine ⟨c.cg,c.cf,c.mg,c.mf,fun t h => (c.comm t h).symm,
    fun t h e => c.apart t h e.symm,c.xs,c.unit,?_,?_,?_⟩
  · intro i hi hu t ht
    have sub : Icc (x i) (x (i+1)) ⊆ J :=
      Icc_subset_Icc (c.unit i hi hu.le).1 (c.unit (i+1) (by omega) hu).2
    rw [← c.comm t (sub ht)]
    exact c.sg i hi hu t ht
  · intro t ht
    rw [← c.comm t ⟨ht.1,ht.2.trans (c.unit 1 le_rfl (by decide)).2⟩]
    exact c.left t ht
  · intro t ht
    rw [← c.comm t ⟨(c.unit 11 (by decide) le_rfl).1.trans ht.1,ht.2⟩]
    exact c.right t ht

end ElevenCrossing
