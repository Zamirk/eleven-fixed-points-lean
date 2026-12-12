import Words

/-!
# Comparing ranges and witnesses

SPDX-License-Identifier: Apache-2.0
The interval image representation and the proof using commutation in
Config.frame are adapted from @asieke, Left To Solve PR 261682,
proofs/mo-200568.lean, commit 2b96f0ec44851b0ed21f9ba49961407ba3054ea2.
We use this representation for eleven crossings and two exterior intervals.
-/

namespace ElevenCrossing

open Set

structure Band (u : ℝ → ℝ) (a b l r : ℝ) : Prop where
  ord : l ≤ r
  image : u '' Icc a b = Icc l r

variable {u f g : ℝ → ℝ} {a b l r z t : ℝ}

namespace Band

theorem point (h : u a = b) : Band u a a b b :=
  ⟨le_rfl, by simp [h]⟩

theorem low (h : Band u a b l r) : l ∈ u '' Icc a b :=
  h.image.symm ▸ left_mem_Icc.mpr h.ord

theorem high (h : Band u a b l r) : r ∈ u '' Icc a b :=
  h.image.symm ▸ right_mem_Icc.mpr h.ord

theorem down (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, u x ≤ x) : r ≤ b := by
  obtain ⟨x,hx,rfl⟩ := h.high
  exact (sg _ hx).trans hx.2

theorem up (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, x ≤ u x) : a ≤ l := by
  obtain ⟨x,hx,rfl⟩ := h.low
  exact hx.1.trans (sg _ hx)

theorem strictDown (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, u x ≤ x)
    (hn : u b ≠ b) : r < b := by
  obtain ⟨x,hx,e⟩ := h.high
  refine (h.down sg).lt_of_ne fun he => hn ?_
  have ex := e.trans he
  have xb := le_antisymm hx.2 (ex ▸ sg _ hx : b ≤ x)
  exact xb ▸ ex

theorem strictUp (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, x ≤ u x)
    (hn : u a ≠ a) : a < l := by
  obtain ⟨x,hx,e⟩ := h.low
  refine (h.up sg).lt_of_ne fun he => hn ?_
  have ex := e.trans he.symm
  have xa := le_antisymm (ex ▸ sg _ hx : x ≤ a) hx.1
  exact xa ▸ ex

theorem of_cont (cf : ContinuousOn u (Icc a b)) (ab : a ≤ b) :
    ∃ l r, Band u a b l r := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab) cf
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) cf
  refine ⟨u x,u y,hmin hy,Subset.antisymm ?_ (isPreconnected_Icc.intermediate_value hx hy cf)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨hmin ht,hmax ht⟩


theorem boundL (h : Band u a b l r) (e : u t = z) (x : a ≤ t) (y : t ≤ b) : l ≤ z :=
  (show z ∈ Icc l r from h.image ▸ (show z ∈ u '' Icc a b from ⟨t, ⟨x,y⟩, e⟩)).1

theorem boundR (h : Band u a b l r) (e : u t = z) (x : a ≤ t) (y : t ≤ b) : z ≤ r :=
  (show z ∈ Icc l r from h.image ▸ (show z ∈ u '' Icc a b from ⟨t, ⟨x,y⟩, e⟩)).2

theorem escapeLL (h : Band u a b l r) (e : u t = z) (y : t ≤ b) (p : z < l) : t < a :=
  lt_of_not_ge fun q => p.not_ge (h.boundL e q y)

theorem escapeLR (h : Band u a b l r) (e : u t = z) (y : t ≤ b) (p : r < z) : t < a :=
  lt_of_not_ge fun q => p.not_ge (h.boundR e q y)

theorem escapeRL (h : Band u a b l r) (e : u t = z) (y : a ≤ t) (p : z < l) : b < t :=
  lt_of_not_ge fun q => p.not_ge (h.boundL e y q)

theorem escapeRR (h : Band u a b l r) (e : u t = z) (y : a ≤ t) (p : r < z) : b < t :=
  lt_of_not_ge fun q => p.not_ge (h.boundR e y q)

end Band

structure Frame (f g : ℝ → ℝ) (a b fl fr gl gr hl hr : ℝ) : Prop where
  fI : Band f a b fl fr
  gI : Band g a b gl gr
  hI : Band (f ∘ g) a b hl hr
  fg : Band f gl gr hl hr
  gf : Band g fl fr hl hr

theorem Config.frame {x} (p : Config f g x) (ha : a ∈ J) (hb : b ∈ J) (ab : a ≤ b) :
    ∃ fl fr gl gr hl hr, Frame f g a b fl fr gl gr hl hr := by
  have sub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  obtain ⟨fl,fr,F⟩ := Band.of_cont (p.cf.mono sub) ab
  obtain ⟨gl,gr,G⟩ := Band.of_cont (p.cg.mono sub) ab
  obtain ⟨hl,hr,H⟩ := Band.of_cont ((p.cf.comp p.cg p.mg).mono sub) ab
  refine ⟨fl,fr,gl,gr,hl,hr,F,G,H,⟨H.ord,?_⟩,⟨H.ord,?_⟩⟩
  · rw [← G.image, image_image]
    exact H.image
  · rw [← F.image, image_image, ← H.image]
    exact image_congr fun x hx => (p.comm x (sub hx)).symm

theorem inJ (ha : a ∈ J) (hb : b ∈ J) (hu : MapsTo u J J)
    (hz : z ∈ u '' Icc a b) : z ∈ J :=
  hu.image_subset (image_mono (Icc_subset_Icc ha.1 hb.2) hz)


theorem signUp (sg : ∀ w ∈ Icc a b, w ≤ u w)
    (e : u t = z) (x : a ≤ t) (y : t ≤ b) : t ≤ z :=
  (sg t ⟨x,y⟩).trans_eq e

theorem signDown (sg : ∀ w ∈ Icc a b, u w ≤ w)
    (e : u t = z) (x : a ≤ t) (y : t ≤ b) : z ≤ t :=
  e.symm.trans_le (sg t ⟨x,y⟩)

end ElevenCrossing
