import Subdivision

/-!
# Eleven branches in the third class

Each successive gap supplies a witness on the opposite side.
The first and last witnesses lie in the two exterior intervals.
-/

namespace ElevenCrossing

open Set

theorem Config.elevenFold {f g x} (c : Config f g x) {u v : ℝ}
    (hu : u ∈ Icc 0 (x 1)) (hv : v ∈ Icc (x 11) 1)
    (hit0 : ∃ t ∈ Icc u (x 1), v ≤ (f ∘ g) t)
    (hit1 : ∃ t ∈ Icc (x 1) (x 2), (f ∘ g) t ≤ u)
    (hit2 : ∃ t ∈ Icc (x 2) (x 3), v ≤ (f ∘ g) t)
    (hit3 : ∃ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ u)
    (hit4 : ∃ t ∈ Icc (x 4) (x 5), v ≤ (f ∘ g) t)
    (hit5 : ∃ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ u)
    (hit6 : ∃ t ∈ Icc (x 6) (x 7), v ≤ (f ∘ g) t)
    (hit7 : ∃ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ u)
    (hit8 : ∃ t ∈ Icc (x 8) (x 9), v ≤ (f ∘ g) t)
    (hit9 : ∃ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ u)
    (hit10 : ∃ t ∈ Icc (x 10) (x 11), v ≤ (f ∘ g) t)
    (hit11 : ∃ t ∈ Icc (x 11) v, (f ∘ g) t ≤ u) :
    Horseshoe (f ∘ g) 11 := by
  obtain ⟨t0, h0, e0⟩ := hit0
  obtain ⟨t1, h1, e1⟩ := hit1
  obtain ⟨t2, h2, e2⟩ := hit2
  obtain ⟨t3, h3, e3⟩ := hit3
  obtain ⟨t4, h4, e4⟩ := hit4
  obtain ⟨t5, h5, e5⟩ := hit5
  obtain ⟨t6, h6, e6⟩ := hit6
  obtain ⟨t7, h7, e7⟩ := hit7
  obtain ⟨t8, h8, e8⟩ := hit8
  obtain ⟨t9, h9, e9⟩ := hit9
  obtain ⟨t10, h10, e10⟩ := hit10
  obtain ⟨t11, h11, e11⟩ := hit11
  have uv := hu.2.trans_lt ((c.xs (show 1 < 11 by decide)).trans_le hv.1)
  have a0 : t0 < t1 := (h0.2.trans h1.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e0.trans e1))
  have a1 : t1 < t2 := (h1.2.trans h2.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e2.trans e1))
  have a2 : t2 < t3 := (h2.2.trans h3.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e2.trans e3))
  have a3 : t3 < t4 := (h3.2.trans h4.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e4.trans e3))
  have a4 : t4 < t5 := (h4.2.trans h5.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e4.trans e5))
  have a5 : t5 < t6 := (h5.2.trans h6.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e6.trans e5))
  have a6 : t6 < t7 := (h6.2.trans h7.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e6.trans e7))
  have a7 : t7 < t8 := (h7.2.trans h8.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e8.trans e7))
  have a8 : t8 < t9 := (h8.2.trans h9.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e8.trans e9))
  have a9 : t9 < t10 := (h9.2.trans h10.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e10.trans e9))
  have a10 : t10 < t11 := (h10.2.trans h11.1).lt_of_ne (by
    rintro rfl
    exact uv.not_ge (e10.trans e11))
  have b0 := h11.2.trans e0
  have b1 := e1.trans h0.1
  have b2 := h11.2.trans e2
  have b3 := e3.trans h0.1
  have b4 := h11.2.trans e4
  have b5 := e5.trans h0.1
  have b6 := h11.2.trans e6
  have b7 := e7.trans h0.1
  have b8 := h11.2.trans e8
  have b9 := e9.trans h0.1
  have b10 := h11.2.trans e10
  have b11 := e11.trans h0.1
  have p0 : Branches (f ∘ g) t0 t11 t0 t1 1 := .one a0 (.inr ⟨b0,b1⟩)
  have p1 := p0.join (.one a1 (.inl ⟨b1,b2⟩))
  have p2 := p1.join (.one a2 (.inr ⟨b2,b3⟩))
  have p3 := p2.join (.one a3 (.inl ⟨b3,b4⟩))
  have p4 := p3.join (.one a4 (.inr ⟨b4,b5⟩))
  have p5 := p4.join (.one a5 (.inl ⟨b5,b6⟩))
  have p6 := p5.join (.one a6 (.inr ⟨b6,b7⟩))
  have p7 := p6.join (.one a7 (.inl ⟨b7,b8⟩))
  have p8 := p7.join (.one a8 (.inr ⟨b8,b9⟩))
  have p9 := p8.join (.one a9 (.inl ⟨b9,b10⟩))
  have p10 := p9.join (.one a10 (.inr ⟨b10,b11⟩))
  exact ⟨t0,t11,hu.1.trans h0.1,h11.2.trans hv.2,p10⟩

end ElevenCrossing
