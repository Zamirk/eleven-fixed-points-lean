import TwoTargets

/-!
# Eleven branches in the third class

Each successive gap supplies a witness on the opposite side.
The first and last witnesses lie in the two exterior intervals.
-/

namespace ElevenCrossing

open Set

theorem Config.elevenFold {f g x} (c : Config f g x) {m u v : ℝ}
    (hm : 0 ≤ m) (left : ∃ t, m ≤ t ∧ t < u ∧ (f ∘ g) t ≤ u)
    (hu : u ∈ Icc 0 (x 1)) (hv : v ∈ Icc (x 11) 1)
    (hit0 : ∃ t ∈ Icc u (x 1), v ≤ (f ∘ g) t)
    (hit1 : ∃ t ∈ Icc (x 1) (x 2), (f ∘ g) t ≤ m)
    (hit2 : ∃ t ∈ Icc (x 2) (x 3), v ≤ (f ∘ g) t)
    (hit3 : ∃ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ u)
    (hit4 : ∃ t ∈ Icc (x 4) (x 5), v ≤ (f ∘ g) t)
    (hit5 : ∃ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ m)
    (hit6 : ∃ t ∈ Icc (x 6) (x 7), v ≤ (f ∘ g) t)
    (hit7 : ∃ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ u)
    (hit8 : ∃ t ∈ Icc (x 8) (x 9), v ≤ (f ∘ g) t)
    (hit9 : ∃ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ m)
    (hit10 : ∃ t ∈ Icc (x 10) (x 11), v ≤ (f ∘ g) t)
    (hit11 : ∃ t ∈ Icc (x 11) v, (f ∘ g) t ≤ u) :
    Horseshoe (f ∘ g) 11 ∧ Growth (f ∘ g) := by
  obtain ⟨w,mw,wu,ew⟩ := left
  have mu := mw.trans wu.le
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
  have em1 := e1
  have e1 := e1.trans mu
  have em5 := e5
  have e5 := e5.trans mu
  have em9 := e9
  have e9 := e9.trans mu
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
  refine ⟨⟨t0,t11,hu.1.trans h0.1,h11.2.trans hv.2,p10⟩, ?_⟩
  apply TwoTargets.count _ (c.cf.comp c.cg c.mg) (c.mf.comp c.mg)
  have s0 : Blocks (f ∘ g) m u v t0 t1 0 1 := .broad a0 (.inr ⟨e0,em1⟩)
  have s1 := s0.join (.broad a1 (.inl ⟨em1,e2⟩))
  have s2 := s1.join (.narrow a2 (.inr ⟨e2,e3⟩))
  have s3 := s2.join (.narrow a3 (.inl ⟨e3,e4⟩))
  have s4 := s3.join (.broad a4 (.inr ⟨e4,em5⟩))
  have s5 := s4.join (.broad a5 (.inl ⟨em5,e6⟩))
  have s6 := s5.join (.narrow a6 (.inr ⟨e6,e7⟩))
  have s7 := s6.join (.narrow a7 (.inl ⟨e7,e8⟩))
  have s8 := s7.join (.broad a8 (.inr ⟨e8,em9⟩))
  have s9 := s8.join (.broad a9 (.inl ⟨em9,e10⟩))
  have s10 := s9.join (.narrow a10 (.inr ⟨e10,e11⟩))
  have extra : Blocks (f ∘ g) m u v w t0 1 0 :=
    .narrow (wu.trans_le h0.1) (.inl ⟨ew,e0⟩)
  exact ⟨m,u,v,w,t0,t11,hm,mw,wu,h0.1,h11.2,hv.2,s10,extra.join s10,.inl ⟨ew,e0⟩⟩

end ElevenCrossing
