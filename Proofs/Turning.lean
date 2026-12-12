import Bands
import Shape
import TransientBounds

/-!
# Transport of bounds for the two symmetric words

The second symmetric word uses information from both orientations.
A low value of g to the left of the first landmark becomes a high
value of f on the right, with the interval controlled by the product.
-/

open Set

namespace ElevenCrossing

theorem Band.forwards {f : ℝ → ℝ} {a b l r i j : ℝ}
    (h : Band f a b l r) (u : i ≤ l) (v : r ≤ j) :
    MapsTo f (Icc a b) (Icc i j) := by
  intro t ht
  exact ⟨u.trans (h.boundL rfl ht.1 ht.2), (h.boundR rfl ht.1 ht.2).trans v⟩

theorem Band.covers {f : ℝ → ℝ} {a b l r i j : ℝ}
    (h : Band f a b l r) (u : l ≤ i) (v : j ≤ r) :
    SurjOn f (Icc a b) (Icc i j) := by
  unfold SurjOn
  rw [h.image]
  exact Icc_subset_Icc u v

def Turn (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ t ≤ x 1, g t < x 8 ∧ ∃ z ∈ Icc (x 7) (x 8), f (g z) ≤ t

theorem mirrorStep {f : ℝ → ℝ} {x : ℕ → ℝ} {i j : ℕ}
    (a : 1 ≤ i) (b : i ≤ 11) (d : 1 ≤ j) (e : j ≤ 11)
    (h : f (x (12-i)) = x (12-j)) : reflMap f (reflPts x i) = reflPts x j := by
  rw [reflPts_eq a b, reflPts_eq d e]
  simp only [reflMap, sub_sub_cancel, h]

theorem Turn.right {f g x} (c : Config f g x)
    (turn : Turn (reflMap g) (reflMap f) (reflPts x))
    {l r u v : ℝ} (H : Band (f ∘ g) (x 4) (x 5) l r)
    (F : Band f (x 11) r u v) : x 4 < v := by
  obtain ⟨t,t1,ft,z,⟨z7,z8⟩,hz⟩ := turn
  rw [reflPts_eq (i := 1) (by decide) (by decide)] at t1
  rw [reflPts_eq (i := 8) (by decide) (by decide)] at ft z8
  rw [reflPts_eq (i := 7) (by decide) (by decide)] at z7
  change t ≤ 1 - x 11 at t1
  change 1 - f (1 - t) < 1 - x 4 at ft
  change 1 - x 5 ≤ z at z7
  change z ≤ 1 - x 4 at z8
  simp only [reflMap, sub_sub_cancel] at hz
  have zh : 1-z ∈ Icc (x 4) (x 5) := ⟨by linarith, by linarith⟩
  have zj : 1-z ∈ J := Icc_subset_Icc (c.unit 4 (by decide) (by decide)).1
    (c.unit 5 (by decide) (by decide)).2 zh
  rw [← c.comm _ zj] at hz
  have high : f (g (1-z)) ≤ r := H.boundR rfl zh.1 zh.2
  have hit : f (1-t) ≤ v := F.boundR rfl (by linarith) (by linarith)
  linarith

end ElevenCrossing
