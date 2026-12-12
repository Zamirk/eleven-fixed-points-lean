import Agreement

/-! Case C. Both maps preserve the image of the span of the fixed points. -/
namespace ElevenCrossing.Coincidence
open Set

structure Trap (f g : ℝ → ℝ) (x : ℕ → ℝ) (m v : ℝ) : Prop where
  low : m < x 1
  high : x 11 < v
  start : MapsTo (f ∘ g) (Icc (x 1) (x 11)) (Icc m v)
  stay : MapsTo f (Icc m v) (Icc m v)
  one : ∀ t ∈ Icc (x 1) (x 2), f t < g t
  three : ∀ t ∈ Icc (x 3) (x 4), g t < f t
  seven : ∀ t ∈ Icc (x 7) (x 8), g t < f t
  nine : ∀ t ∈ Icc (x 9) (x 10), f t < g t
  ten : ∀ t ∈ Icc (x 10) (x 11), f t < g t
  middle : ∀ t ∈ Icc (x 5) (x 6), x 10 ≤ f t
  far : ∀ t ∈ Icc (x 11) v, f t ≤ x 2

structure Track (f g : ℝ → ℝ) (x : ℕ → ℝ) (m v : ℝ) : Prop extends Trap f g x m v where
  core : (f ∘ g) '' Icc (x 1) (x 11) = Icc m v
  gStay : MapsTo g (Icc m v) (Icc m v)
  leftCap : ∀ t ∈ Icc m (x 1), f t ≤ x 4
  six : ∀ t ∈ Icc (x 6) (x 7), g t < f t
  f2 : ∀ t ∈ Icc (x 2) (x 3), x 4 ≤ f t
  F2 : ∀ t ∈ Icc (x 2) (x 3), f t < x 8
  f4 : ∀ t ∈ Icc (x 4) (x 5), x 8 ≤ f t
  G4 : ∀ t ∈ Icc (x 4) (x 5), g t ≤ x 10
  f8 : ∀ t ∈ Icc (x 8) (x 9), x 4 ≤ f t
  F8 : ∀ t ∈ Icc (x 8) (x 9), f t ≤ x 6
  F9 : ∀ t ∈ Icc (x 9) (x 10), f t ≤ x 6

set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

theorem track {f g x} (c : Config f g x) (thin : Thin f g x)
    (r : Realizes f g x [3,4,7,8,11,10,9,6,5,2,1]) :
    ∃ m v, Track f g x m v := by
  have ef1 : f (x 1) = x 3 := (r 1 (by decide) (by decide)).1
  have eg1 : g (x 1) = x 11 := (r 1 (by decide) (by decide)).2
  have ef2 : f (x 2) = x 4 := (r 2 (by decide) (by decide)).1
  have eg2 : g (x 2) = x 10 := (r 2 (by decide) (by decide)).2
  have ef3 : f (x 3) = x 7 := (r 3 (by decide) (by decide)).1
  have eg3 : g (x 3) = x 1 := (r 3 (by decide) (by decide)).2
  have ef4 : f (x 4) = x 8 := (r 4 (by decide) (by decide)).1
  have eg4 : g (x 4) = x 2 := (r 4 (by decide) (by decide)).2
  have ef5 : f (x 5) = x 11 := (r 5 (by decide) (by decide)).1
  have eg5 : g (x 5) = x 9 := (r 5 (by decide) (by decide)).2
  have ef6 : f (x 6) = x 10 := (r 6 (by decide) (by decide)).1
  have eg6 : g (x 6) = x 8 := (r 6 (by decide) (by decide)).2
  have ef7 : f (x 7) = x 9 := (r 7 (by decide) (by decide)).1
  have eg7 : g (x 7) = x 3 := (r 7 (by decide) (by decide)).2
  have ef8 : f (x 8) = x 6 := (r 8 (by decide) (by decide)).1
  have eg8 : g (x 8) = x 4 := (r 8 (by decide) (by decide)).2
  have ef9 : f (x 9) = x 5 := (r 9 (by decide) (by decide)).1
  have eg9 : g (x 9) = x 7 := (r 9 (by decide) (by decide)).2
  have ef10 : f (x 10) = x 2 := (r 10 (by decide) (by decide)).1
  have eg10 : g (x 10) = x 6 := (r 10 (by decide) (by decide)).2
  have ef11 : f (x 11) = x 1 := (r 11 (by decide) (by decide)).1
  have eg11 : g (x 11) = x 5 := (r 11 (by decide) (by decide)).2
  have ux1 : x 1 ∈ J := c.unit 1 (by decide) (by decide)
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  have d1 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  obtain ⟨f1, F1, g1, G1, h1, H1, I1⟩ := c.frame ux1 ux2 d1.le
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  have d2 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d2.le
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have d3 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  obtain ⟨f3, F3, g3, G3, h3, H3, I3⟩ := c.frame ux3 ux4 d3.le
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d4 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d4.le
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d5 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d5.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have d6 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d6.le
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d7 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d7.le
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have d8 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d8.le
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  have d9 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d9.le
  have ux11 : x 11 ∈ J := c.unit 11 (by decide) (by decide)
  have d10 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  obtain ⟨f10, F10, g10, G10, h10, H10, I10⟩ := c.frame ux10 ux11 d10.le
  have uH4 : H4 ∈ J := inJ ux4 ux5 (c.mf.comp c.mg) I4.hI.high
  have d11 : g4 ≤ x 2 := I4.gI.boundL eg4 (le_refl (x 4)) d4.le
  have d12 : x 2 < x 4 := lt_of_lt_of_le d2 d3.le
  have d13 : x 2 < x 5 := lt_of_lt_of_le d12 d4.le
  have d14 : g4 < x 5 := lt_of_le_of_lt d11 d13
  have d15 : x 5 < x 7 := lt_of_lt_of_le d5 d6.le
  have d16 : x 5 < x 8 := lt_of_lt_of_le d15 d7.le
  have d17 : x 5 < x 9 := lt_of_lt_of_le d16 d8.le
  have d18 : x 9 ≤ G4 := I4.gI.boundR eg5 d4.le (le_refl (x 5))
  have d19 : x 5 < G4 := lt_of_lt_of_le d17 d18
  have d20 : x 11 ≤ H4 := I4.fg.boundR ef5 d14.le d19.le
  obtain ⟨fa1, Fa1, ga1, Ga1, ha1, Ha1, Ia1⟩ := c.frame ux11 uH4 d20
  have uh1 : h1 ∈ J := inJ ux1 ux2 (c.mf.comp c.mg) I1.hI.low
  have eh1 : (f ∘ g) (x 1) = x 1 := by rw [Function.comp_apply, eg1, ef11]
  have d21 : h1 ≤ x 1 := I1.hI.boundL eh1 (le_refl (x 1)) d1.le
  obtain ⟨fa2, Fa2, ga2, Ga2, ha2, Ha2, Ia2⟩ := c.frame uh1 ux1 d21
  obtain ⟨pt65, hp65, ep65⟩ := I3.gI.low
  have d22 : f1 ≤ x 3 := I1.fI.boundL ef1 (le_refl (x 1)) d1.le
  have d23 : f1 ≤ pt65 := le_trans d22 hp65.1
  have d24 : x 4 ≤ F1 := I1.fI.boundR ef2 d1.le (le_refl (x 2))
  have d25 : pt65 ≤ F1 := le_trans hp65.2 d24
  have d26 : h1 ≤ g3 := I1.gf.boundL ep65 d23 d25
  obtain ⟨pt69, hp69, ep69⟩ := I3.fg.low
  have d27 : h1 ≤ pt69 := le_trans d26 hp69.1
  obtain ⟨pt66, hp66, ep66⟩ := I3.gI.high
  have d28 : f1 ≤ pt66 := le_trans d22 hp66.1
  have d29 : pt66 ≤ F1 := le_trans hp66.2 d24
  have d30 : G3 ≤ H1 := I1.gf.boundR ep66 d28 d29
  have s1 : ∀ t ∈ Icc (x 1) (x 2), (f ∘ g) t ≤ t := c.sg 1 (by decide) (by decide)
  have d31 : H1 ≤ x 2 := I1.hI.down s1
  have d32 : G3 ≤ x 2 := le_trans d30 d31
  have d33 : pt69 ≤ x 2 := le_trans hp69.2 d32
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d34 : f3 ≤ x 7 := I3.fI.boundL ef3 (le_refl (x 3)) d3.le
  have d35 : f3 ≤ pt105 := le_trans d34 hp105.1
  have d36 : x 8 ≤ F3 := I3.fI.boundR ef4 d3.le (le_refl (x 4))
  have d37 : pt105 ≤ F3 := le_trans hp105.2 d36
  have d38 : h3 ≤ g7 := I3.gf.boundL ep105 d35 d37
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d39 : h3 ≤ pt109 := le_trans d38 hp109.1
  have d40 : g7 ≤ x 3 := I7.gI.boundL eg7 (le_refl (x 7)) d7.le
  have d41 : x 3 < x 5 := lt_of_lt_of_le d3 d4.le
  have d42 : g7 < x 5 := lt_of_le_of_lt d40 d41
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d43 : H7 ≤ x 8 := I7.hI.down s7
  have d44 : H7 < x 9 := lt_of_le_of_lt d43 d8
  have d45 : H7 < x 10 := lt_of_lt_of_le d44 d9.le
  have d46 : H7 < x 11 := lt_of_lt_of_le d45 d10.le
  have d47 : G7 < x 5 := I7.fg.escapeRR ef5 d42.le d46
  have d48 : G7 < G4 := lt_of_lt_of_le d47 d19.le
  have d49 : pt109 < G4 := lt_of_le_of_lt hp109.2 d48
  have d50 : f7 ≤ x 6 := I7.fI.boundL ef8 d7.le (le_refl (x 8))
  have d51 : f7 < x 7 := lt_of_le_of_lt d50 d6
  have d52 : x 7 < x 9 := lt_of_lt_of_le d7 d8.le
  have d53 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d7.le
  have d54 : x 7 < F7 := lt_of_lt_of_le d52 d53
  have d55 : h7 ≤ x 3 := I7.gf.boundL eg7 d51.le d54.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d56 : x 4 ≤ h4 := I4.hI.up s4
  have d57 : x 3 < h4 := lt_of_lt_of_le d3 d56
  have d58 : h7 < h4 := lt_of_le_of_lt d55 d57
  have d59 : pt109 < g4 := I4.fg.escapeLL ep109 d49.le d58
  have d60 : x 3 ≤ F1 := I1.fI.boundR ef1 (le_refl (x 1)) d1.le
  have d61 : x 2 < F1 := lt_of_lt_of_le d2 d60
  have d62 : H1 < x 3 := lt_of_le_of_lt d31 d2
  have d63 : H1 < x 4 := lt_of_lt_of_le d62 d3.le
  have d64 : H1 < x 5 := lt_of_lt_of_le d63 d4.le
  have d65 : H1 < x 6 := lt_of_lt_of_le d64 d5.le
  have d66 : H1 < x 7 := lt_of_lt_of_le d65 d6.le
  have d67 : H1 < x 8 := lt_of_lt_of_le d66 d7.le
  have d68 : H1 < x 9 := lt_of_lt_of_le d67 d8.le
  have d69 : H1 < x 10 := lt_of_lt_of_le d68 d9.le
  have d70 : x 2 < f1 := I1.gf.escapeLR eg2 d61.le d69
  have d71 : g4 < f1 := lt_of_le_of_lt d11 d70
  have d72 : pt109 < f1 := lt_of_lt_of_le d59 d71.le
  have d73 : h3 < f1 := lt_of_le_of_lt d39 d72
  have d74 : pt69 < x 1 := I1.fI.escapeLL ep69 d33 d73
  have d75 : h1 < x 1 := lt_of_le_of_lt d27 d74
  obtain ⟨pt91, hp91, ep91⟩ := I5.gf.low
  have s10 : ∀ t ∈ Icc (x 10) (x 11), t ≤ (f ∘ g) t := c.sg 10 (by decide) (by decide)
  have d76 : x 10 ≤ h10 := I10.hI.up s10
  obtain ⟨pt83, hp83, ep83⟩ := I5.fI.low
  have d77 : g10 ≤ x 5 := I10.gI.boundL eg11 d10.le (le_refl (x 11))
  have d78 : g10 ≤ pt83 := le_trans d77 hp83.1
  have d79 : x 6 ≤ G10 := I10.gI.boundR eg10 (le_refl (x 10)) d10.le
  have d80 : pt83 ≤ G10 := le_trans hp83.2 d79
  have d81 : h10 ≤ f5 := I10.fg.boundL ep83 d78 d80
  have d82 : h10 ≤ pt91 := le_trans d81 hp91.1
  have d83 : x 10 ≤ pt91 := le_trans d76 d82
  have d84 : g5 ≤ x 8 := I5.gI.boundL eg6 d5.le (le_refl (x 6))
  have d85 : x 8 < x 10 := lt_of_lt_of_le d8 d9.le
  have d86 : x 8 < x 11 := lt_of_lt_of_le d85 d10.le
  have d87 : g5 < x 11 := lt_of_le_of_lt d84 d86
  have d88 : g8 ≤ x 4 := I8.gI.boundL eg8 (le_refl (x 8)) d8.le
  have d89 : g8 < x 5 := lt_of_le_of_lt d88 d4
  have d90 : x 7 ≤ G8 := I8.gI.boundR eg9 d8.le (le_refl (x 9))
  have d91 : x 5 < G8 := lt_of_lt_of_le d15 d90
  have d92 : x 11 ≤ H8 := I8.fg.boundR ef5 d89.le d91.le
  obtain ⟨pt122, hp122, ep122⟩ := I8.gf.high
  have d93 : x 5 ≤ F8 := I8.fI.boundR ef9 d8.le (le_refl (x 9))
  have d94 : x 4 < F8 := lt_of_lt_of_le d4 d93
  have d95 : x 2 < x 6 := lt_of_lt_of_le d13 d5.le
  have d96 : x 2 < x 7 := lt_of_lt_of_le d95 d6.le
  have d97 : x 2 < x 8 := lt_of_lt_of_le d96 d7.le
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d98 : x 8 ≤ h8 := I8.hI.up s8
  have d99 : x 2 < h8 := lt_of_lt_of_le d97 d98
  have d100 : x 4 < f8 := I8.gf.escapeLL eg4 d94.le d99
  have d101 : x 4 < pt122 := lt_of_lt_of_le d100 hp122.1
  have d102 : x 2 < x 9 := lt_of_lt_of_le d97 d8.le
  have d103 : x 2 < x 10 := lt_of_lt_of_le d102 d9.le
  have d104 : g4 < x 10 := lt_of_le_of_lt d11 d103
  have d105 : x 2 < h4 := lt_of_lt_of_le d12 d56
  have d106 : G4 < x 10 := I4.fg.escapeRL ef10 d104.le d105
  have d107 : x 4 < x 6 := lt_of_lt_of_le d4 d5.le
  have d108 : g8 < x 6 := lt_of_le_of_lt d88 d107
  have d109 : x 6 < G8 := lt_of_lt_of_le d6 d90
  have d110 : x 10 ≤ H8 := I8.fg.boundR ef6 d108.le d109.le
  have d111 : G4 < H8 := lt_of_lt_of_le d106 d110
  have d112 : x 5 < pt122 := I4.gI.escapeRR ep122 d101.le d111
  obtain ⟨pt114, hp114, ep114⟩ := I8.fI.high
  have d113 : g5 ≤ pt114 := le_trans d84 hp114.1
  have d114 : x 9 ≤ G5 := I5.gI.boundR eg5 (le_refl (x 5)) d5.le
  have d115 : pt114 ≤ G5 := le_trans hp114.2 d114
  have d116 : F8 ≤ H5 := I5.fg.boundR ep114 d113 d115
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d117 : H5 ≤ x 6 := I5.hI.down s5
  have d118 : F8 ≤ x 6 := le_trans d116 d117
  have d119 : pt122 ≤ x 6 := le_trans hp122.2 d118
  have d120 : H8 ≤ G5 := I5.gI.boundR ep122 d112.le d119
  have d121 : x 11 ≤ G5 := le_trans d92 d120
  have d122 : h5 ≤ x 1 := I5.fg.boundL ef11 d87.le d121
  have d123 : x 1 < x 3 := lt_of_lt_of_le d1 d2.le
  have d124 : x 1 < x 4 := lt_of_lt_of_le d123 d3.le
  have d125 : x 1 < x 5 := lt_of_lt_of_le d124 d4.le
  have d126 : x 5 ≤ G10 := I10.gI.boundR eg11 d10.le (le_refl (x 11))
  have d127 : x 1 < G10 := lt_of_lt_of_le d125 d126
  have d128 : x 3 < x 6 := lt_of_lt_of_le d41 d5.le
  have d129 : x 3 < x 7 := lt_of_lt_of_le d128 d6.le
  have d130 : x 3 < x 8 := lt_of_lt_of_le d129 d7.le
  have d131 : x 3 < x 9 := lt_of_lt_of_le d130 d8.le
  have d132 : x 3 < x 10 := lt_of_lt_of_le d131 d9.le
  have d133 : x 3 < h10 := lt_of_lt_of_le d132 d76
  have d134 : x 1 < g10 := I10.fg.escapeLL ef1 d127.le d133
  have d135 : h5 < g10 := lt_of_le_of_lt d122 d134
  have d136 : x 11 < pt91 := I10.gI.escapeRL ep91 d83 d135
  obtain ⟨pt84, hp84, ep84⟩ := I5.fI.high
  have d137 : x 2 < pt84 := lt_of_lt_of_le d13 hp84.1
  have d138 : g4 < pt84 := lt_of_le_of_lt d11 d137
  have d139 : pt84 < x 7 := lt_of_le_of_lt hp84.2 d6
  have d140 : pt84 < x 8 := lt_of_lt_of_le d139 d7.le
  have d141 : pt84 < x 9 := lt_of_lt_of_le d140 d8.le
  have d142 : pt84 < G4 := lt_of_lt_of_le d141 d18
  have d143 : F5 ≤ H4 := I4.fg.boundR ep84 d138.le d142.le
  have d144 : pt91 ≤ H4 := le_trans hp91.2 d143
  have d145 : x 11 < H4 := lt_of_lt_of_le d136 d144
  have d146 : H1 < h4 := lt_of_lt_of_le d63 d56
  have d147 : h4 ≤ H4 := I4.hI.ord
  have d148 : H1 < H4 := lt_of_lt_of_le d146 d147
  have d149 : h1 ≤ H1 := I1.hI.ord
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d150 : x 2 ≤ h2 := I2.hI.up s2
  have d151 : H1 ≤ h2 := le_trans d31 d150
  have d152 : h1 ≤ h2 := le_trans d149 d151
  obtain ⟨pt60, hp60, ep60⟩ := I2.fg.high
  have d153 : x 2 ≤ G3 := I3.gI.boundR eg4 d3.le (le_refl (x 4))
  have d154 : g4 ≤ G3 := le_trans d11 d153
  have d155 : g3 ≤ x 1 := I3.gI.boundL eg3 (le_refl (x 3)) d3.le
  have d156 : g3 < x 3 := lt_of_le_of_lt d155 d123
  have s3 : ∀ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ t := c.sg 3 (by decide) (by decide)
  have d157 : H3 ≤ x 4 := I3.hI.down s3
  have d158 : H3 < x 5 := lt_of_le_of_lt d157 d4
  have d159 : H3 < x 6 := lt_of_lt_of_le d158 d5.le
  have d160 : H3 < x 7 := lt_of_lt_of_le d159 d6.le
  have d161 : G3 < x 3 := I3.fg.escapeRR ef3 d156.le d160
  have d162 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d2.le
  have d163 : x 3 < G2 := lt_of_lt_of_le d132 d162
  have d164 : G3 < G2 := lt_of_lt_of_le d161 d163.le
  have d165 : pt69 < G2 := lt_of_le_of_lt hp69.2 d164
  have d166 : g4 ≤ h2 := le_trans d11 d150
  have d167 : pt109 < h2 := lt_of_lt_of_le d59 d166
  have d168 : h3 < h2 := lt_of_le_of_lt d39 d167
  have d169 : pt69 < g2 := I2.fg.escapeLL ep69 d165.le d168
  have d170 : pt69 < pt60 := lt_of_lt_of_le d169 hp60.1
  have d171 : g3 < pt60 := lt_of_le_of_lt hp69.1 d170
  have d172 : g2 ≤ x 1 := I2.gI.boundL eg3 d2.le (le_refl (x 3))
  have d173 : x 1 < x 6 := lt_of_lt_of_le d125 d5.le
  have d174 : x 1 < x 7 := lt_of_lt_of_le d173 d6.le
  have d175 : x 1 < x 8 := lt_of_lt_of_le d174 d7.le
  have d176 : x 1 < x 9 := lt_of_lt_of_le d175 d8.le
  have d177 : g2 < x 9 := lt_of_le_of_lt d172 d176
  have d178 : x 9 < G2 := lt_of_lt_of_le d9 d162
  have d179 : x 5 ≤ H2 := I2.fg.boundR ef9 d177.le d178.le
  have d180 : H3 < H2 := lt_of_lt_of_le d158 d179
  have d181 : G3 < pt60 := I3.fg.escapeRR ep60 d171.le d180
  have d182 : g4 < pt60 := lt_of_le_of_lt d154 d181
  obtain ⟨pt56, hp56, ep56⟩ := I2.gI.high
  have d183 : f9 ≤ x 2 := I9.fI.boundL ef10 d9.le (le_refl (x 10))
  have d184 : f9 ≤ pt56 := le_trans d183 hp56.1
  have d185 : pt56 < x 4 := lt_of_le_of_lt hp56.2 d3
  have d186 : pt56 < x 5 := lt_of_lt_of_le d185 d4.le
  have d187 : x 5 ≤ F9 := I9.fI.boundR ef9 (le_refl (x 9)) d9.le
  have d188 : pt56 < F9 := lt_of_lt_of_le d186 d187
  have d189 : G2 ≤ H9 := I9.gf.boundR ep56 d184 d188.le
  have d190 : pt60 ≤ H9 := le_trans hp60.2 d189
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d191 : H9 ≤ x 10 := I9.hI.down s9
  have d192 : pt60 ≤ x 10 := le_trans d190 d191
  obtain ⟨pt62, hp62, ep62⟩ := I2.gf.high
  have d193 : f9 < x 3 := lt_of_le_of_lt d183 d2
  have d194 : x 4 ≤ F2 := I2.fI.boundR ef2 (le_refl (x 2)) d2.le
  have d195 : x 3 < F2 := lt_of_lt_of_le d3 d194
  have d196 : x 1 < h2 := lt_of_lt_of_le d1 d150
  have d197 : x 3 < f2 := I2.gf.escapeLL eg3 d195.le d196
  have d198 : f9 < f2 := lt_of_lt_of_le d193 d197.le
  have d199 : f9 < pt62 := lt_of_lt_of_le d198 hp62.1
  have d200 : H9 < x 11 := lt_of_le_of_lt d191 d10
  have d201 : g2 < x 5 := lt_of_le_of_lt d172 d125
  have d202 : x 5 < x 10 := lt_of_lt_of_le d17 d9.le
  have d203 : x 5 < G2 := lt_of_lt_of_le d202 d162
  have d204 : x 11 ≤ H2 := I2.fg.boundR ef5 d201.le d203.le
  have d205 : H9 < H2 := lt_of_lt_of_le d200 d204
  have d206 : F9 < pt62 := I9.gf.escapeRR ep62 d199.le d205
  obtain ⟨pt54, hp54, ep54⟩ := I2.fI.high
  have d207 : x 1 < pt54 := lt_of_lt_of_le d1 hp54.1
  have d208 : g2 < pt54 := lt_of_le_of_lt d172 d207
  have d209 : pt54 < x 4 := lt_of_le_of_lt hp54.2 d3
  have d210 : pt54 < x 5 := lt_of_lt_of_le d209 d4.le
  have d211 : pt54 < x 6 := lt_of_lt_of_le d210 d5.le
  have d212 : pt54 < x 7 := lt_of_lt_of_le d211 d6.le
  have d213 : pt54 < x 8 := lt_of_lt_of_le d212 d7.le
  have d214 : pt54 < x 9 := lt_of_lt_of_le d213 d8.le
  have d215 : pt54 < x 10 := lt_of_lt_of_le d214 d9.le
  have d216 : pt54 < G2 := lt_of_lt_of_le d215 d162
  have d217 : F2 ≤ H2 := I2.fg.boundR ep54 d208.le d216.le
  have d218 : pt62 ≤ H2 := le_trans hp62.2 d217
  have d219 : F9 < H2 := lt_of_lt_of_le d206 d218
  have d220 : pt60 < x 9 := I9.fI.escapeLR ep60 d192 d219
  have d221 : pt60 < G4 := lt_of_lt_of_le d220 d18
  have d222 : H2 ≤ H4 := I4.fg.boundR ep60 d182.le d221.le
  obtain ⟨pt131, hp131, ep131⟩ := I9.gf.low
  obtain ⟨pt123, hp123, ep123⟩ := I9.fI.low
  have d223 : x 1 < pt123 := lt_of_lt_of_le d176 hp123.1
  have d224 : g2 < pt123 := lt_of_le_of_lt d172 d223
  have d225 : pt123 ≤ G2 := le_trans hp123.2 d162
  have d226 : h2 ≤ f9 := I2.fg.boundL ep123 d224.le d225
  have d227 : x 2 ≤ f9 := le_trans d150 d226
  have d228 : x 2 ≤ pt131 := le_trans d227 hp131.1
  have d229 : x 2 < pt65 := lt_of_lt_of_le d2 hp65.1
  have d230 : f9 < pt65 := lt_of_le_of_lt d183 d229
  have d231 : pt65 < x 5 := lt_of_le_of_lt hp65.2 d4
  have d232 : pt65 < F9 := lt_of_lt_of_le d231 d187
  have d233 : h9 ≤ g3 := I9.gf.boundL ep65 d230.le d232.le
  have d234 : h9 ≤ pt69 := le_trans d233 hp69.1
  have d235 : h9 < g2 := lt_of_le_of_lt d234 d169
  have d236 : x 3 < pt131 := I2.gI.escapeRL ep131 d228 d235
  have d237 : F9 < F2 := lt_of_lt_of_le d206 hp62.2
  have d238 : pt131 < F2 := lt_of_le_of_lt hp131.2 d237
  have d239 : x 3 < F9 := lt_of_lt_of_le d41 d187
  have d240 : h9 ≤ x 1 := I9.gf.boundL eg3 d193.le d239.le
  have d241 : h9 < h2 := lt_of_le_of_lt d240 d196
  have d242 : pt131 < f2 := I2.gf.escapeLL ep131 d238.le d241
  have d243 : f2 ≤ x 4 := I2.fI.boundL ef2 (le_refl (x 2)) d2.le
  have d244 : pt131 < x 4 := lt_of_lt_of_le d242 d243
  have d245 : g3 ≤ h9 := I3.gI.boundL ep131 d236.le d244.le
  have d246 : h1 ≤ h9 := le_trans d26 d245
  obtain ⟨pt89, hp89, ep89⟩ := I5.fg.low
  have d247 : g9 ≤ x 6 := I9.gI.boundL eg10 d9.le (le_refl (x 10))
  have d248 : x 6 < x 8 := lt_of_lt_of_le d6 d7.le
  have d249 : x 8 ≤ G5 := I5.gI.boundR eg6 d5.le (le_refl (x 6))
  have d250 : x 6 < G5 := lt_of_lt_of_le d248 d249
  have d251 : H5 < x 7 := lt_of_le_of_lt d117 d6
  have d252 : H5 < x 8 := lt_of_lt_of_le d251 d7.le
  have d253 : H5 < x 9 := lt_of_lt_of_le d252 d8.le
  have d254 : H5 < x 10 := lt_of_lt_of_le d253 d9.le
  have d255 : x 6 < g5 := I5.fg.escapeLR ef6 d250.le d254
  have d256 : g9 < g5 := lt_of_le_of_lt d247 d255
  have d257 : g9 < pt89 := lt_of_lt_of_le d256 hp89.1
  obtain ⟨pt86, hp86, ep86⟩ := I5.gI.high
  have d258 : f8 ≤ x 5 := I8.fI.boundL ef9 d8.le (le_refl (x 9))
  have d259 : f8 ≤ pt86 := le_trans d258 hp86.1
  have d260 : x 6 ≤ F8 := I8.fI.boundR ef8 (le_refl (x 8)) d8.le
  have d261 : pt86 ≤ F8 := le_trans hp86.2 d260
  have d262 : G5 ≤ H8 := I8.gf.boundR ep86 d259 d261
  have d263 : pt89 ≤ H8 := le_trans hp89.2 d262
  obtain ⟨pt120, hp120, ep120⟩ := I8.fg.high
  have d264 : g6 ≤ x 3 := I6.gI.boundL eg7 d6.le (le_refl (x 7))
  have d265 : x 4 ≤ G8 := I8.gI.boundR eg8 (le_refl (x 8)) d8.le
  have d266 : x 3 < G8 := lt_of_lt_of_le d3 d265
  have d267 : x 7 < h8 := lt_of_lt_of_le d7 d98
  have d268 : x 3 < g8 := I8.fg.escapeLL ef3 d266.le d267
  have d269 : g6 < g8 := lt_of_le_of_lt d264 d268
  have d270 : g6 < pt120 := lt_of_lt_of_le d269 hp120.1
  have d271 : x 4 < x 7 := lt_of_lt_of_le d107 d6.le
  have d272 : x 4 < x 8 := lt_of_lt_of_le d271 d7.le
  have d273 : g8 < x 8 := lt_of_le_of_lt d88 d272
  have d274 : x 6 < h8 := lt_of_lt_of_le d248 d98
  have d275 : G8 < x 8 := I8.fg.escapeRL ef8 d273.le d274
  have d276 : x 8 ≤ G6 := I6.gI.boundR eg6 (le_refl (x 6)) d6.le
  have d277 : G8 < G6 := lt_of_lt_of_le d275 d276
  have d278 : pt120 < G6 := lt_of_le_of_lt hp120.2 d277
  have d279 : H8 ≤ H6 := I6.fg.boundR ep120 d270.le d278.le
  obtain ⟨pt102, hp102, ep102⟩ := I6.gf.high
  have d280 : x 9 ≤ F6 := I6.fI.boundR ef7 d6.le (le_refl (x 7))
  have d281 : x 8 < F6 := lt_of_lt_of_le d8 d280
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d282 : x 6 ≤ h6 := I6.hI.up s6
  have d283 : x 4 < h6 := lt_of_lt_of_le d107 d282
  have d284 : x 8 < f6 := I6.gf.escapeLL eg8 d281.le d283
  have d285 : x 8 < pt102 := lt_of_lt_of_le d284 hp102.1
  have d286 : g6 < x 4 := lt_of_le_of_lt d264 d3
  have d287 : x 4 < G6 := lt_of_lt_of_le d272 d276
  have d288 : x 8 ≤ H6 := I6.fg.boundR ef4 d286.le d287.le
  have d289 : G8 < H6 := lt_of_lt_of_le d275 d288
  have d290 : x 9 < pt102 := I8.gI.escapeRR ep102 d285.le d289
  obtain ⟨pt94, hp94, ep94⟩ := I6.fI.high
  have d291 : g9 ≤ pt94 := le_trans d247 hp94.1
  have d292 : x 7 ≤ G9 := I9.gI.boundR eg9 (le_refl (x 9)) d9.le
  have d293 : pt94 ≤ G9 := le_trans hp94.2 d292
  have d294 : F6 ≤ H9 := I9.fg.boundR ep94 d291 d293
  have d295 : pt102 ≤ H9 := le_trans hp102.2 d294
  have d296 : pt102 ≤ x 10 := le_trans d295 d191
  have d297 : H6 ≤ G9 := I9.gI.boundR ep102 d290.le d296
  have d298 : H8 ≤ G9 := le_trans d279 d297
  have d299 : pt89 ≤ G9 := le_trans d263 d298
  have d300 : h9 ≤ h5 := I9.fg.boundL ep89 d257.le d299
  have d301 : h1 ≤ h5 := le_trans d246 d300
  obtain ⟨pt163, hp163, ep163⟩ := Ia1.fI.low
  have d302 : g5 < pt163 := lt_of_lt_of_le d87 hp163.1
  obtain ⟨pt80, hp80, ep80⟩ := I4.fg.high
  have d303 : x 4 ≤ G7 := I7.gI.boundR eg8 d7.le (le_refl (x 8))
  have d304 : g8 ≤ G7 := le_trans d88 d303
  have d305 : pt109 < pt80 := lt_of_lt_of_le d59 hp80.1
  have d306 : g7 < pt80 := lt_of_le_of_lt hp109.1 d305
  have d307 : g4 < x 7 := lt_of_le_of_lt d11 d96
  have d308 : x 7 < G4 := lt_of_lt_of_le d52 d18
  have d309 : x 9 ≤ H4 := I4.fg.boundR ef7 d307.le d308.le
  have d310 : H7 < H4 := lt_of_lt_of_le d44 d309
  have d311 : G7 < pt80 := I7.fg.escapeRR ep80 d306.le d310
  have d312 : g8 < pt80 := lt_of_le_of_lt d304 d311
  have d313 : g6 < x 6 := lt_of_le_of_lt d264 d128
  have d314 : x 6 < G6 := lt_of_lt_of_le d248 d276
  have d315 : x 10 ≤ H6 := I6.fg.boundR ef6 d313.le d314.le
  have d316 : G4 < H6 := lt_of_lt_of_le d106 d315
  have d317 : pt80 < H6 := lt_of_le_of_lt hp80.2 d316
  have d318 : pt80 < G9 := lt_of_lt_of_le d317 d297
  have d319 : H9 < H4 := lt_of_lt_of_le d200 d20
  have d320 : pt80 < g9 := I9.fg.escapeLR ep80 d318.le d319
  have d321 : g9 < x 7 := lt_of_le_of_lt d247 d6
  have d322 : g9 < G8 := lt_of_lt_of_le d321 d90
  have d323 : pt80 < G8 := lt_of_lt_of_le d320 d322.le
  have d324 : H4 ≤ H8 := I8.fg.boundR ep80 d312.le d323.le
  have d325 : H4 ≤ G5 := le_trans d324 d120
  have d326 : pt163 ≤ G5 := le_trans hp163.2 d325
  have d327 : h5 ≤ fa1 := I5.fg.boundL ep163 d302.le d326
  have d328 : h1 ≤ fa1 := le_trans d301 d327
  obtain ⟨pt171, hp171, ep171⟩ := Ia1.gf.low
  have d329 : h1 ≤ pt171 := le_trans d328 hp171.1
  have uh7 : h7 ∈ J := inJ ux7 ux8 (c.mf.comp c.mg) I7.hI.low
  have d330 : x 6 < pt105 := lt_of_lt_of_le d6 hp105.1
  have d331 : f7 < pt105 := lt_of_le_of_lt d50 d330
  have d332 : pt105 < x 9 := lt_of_le_of_lt hp105.2 d8
  have d333 : pt105 < F7 := lt_of_lt_of_le d332 d53
  have d334 : h7 ≤ g7 := I7.gf.boundL ep105 d331.le d333.le
  have d335 : h7 ≤ pt109 := le_trans d334 hp109.1
  have d336 : pt109 < x 2 := lt_of_lt_of_le d59 d11
  have d337 : h7 < f1 := lt_of_le_of_lt d335 d72
  have d338 : pt109 < x 1 := I1.fI.escapeLL ep109 d336.le d337
  have d339 : h7 < x 1 := lt_of_le_of_lt d335 d338
  obtain ⟨fa0, Fa0, ga0, Ga0, ha0, Ha0, Ia0⟩ := c.frame uh7 ux1 d339.le
  obtain ⟨pt160, hp160, ep160⟩ := Ia0.fg.high
  obtain ⟨pt156, hp156, ep156⟩ := Ia0.gI.high
  obtain ⟨pt49, hp49, ep49⟩ := I1.fg.low
  obtain ⟨pt45, hp45, ep45⟩ := I1.gI.low
  have d340 : f10 ≤ x 1 := I10.fI.boundL ef11 d10.le (le_refl (x 11))
  have d341 : f10 ≤ pt45 := le_trans d340 hp45.1
  have d342 : x 2 ≤ F10 := I10.fI.boundR ef10 (le_refl (x 10)) d10.le
  have d343 : pt45 ≤ F10 := le_trans hp45.2 d342
  have d344 : h10 ≤ g1 := I10.gf.boundL ep45 d341 d343
  have d345 : h10 ≤ pt49 := le_trans d344 hp49.1
  have d346 : x 10 ≤ pt49 := le_trans d76 d345
  obtain ⟨pt46, hp46, ep46⟩ := I1.gI.high
  have d347 : f10 ≤ pt46 := le_trans d340 hp46.1
  have d348 : pt46 ≤ F10 := le_trans hp46.2 d342
  have d349 : G1 ≤ H10 := I10.gf.boundR ep46 d347 d348
  have d350 : pt49 ≤ H10 := le_trans hp49.2 d349
  obtain ⟨pt140, hp140, ep140⟩ := I10.fg.high
  have d351 : x 2 < G10 := lt_of_lt_of_le d13 d126
  have d352 : x 4 < x 9 := lt_of_lt_of_le d272 d8.le
  have d353 : x 4 < x 10 := lt_of_lt_of_le d352 d9.le
  have d354 : x 4 < h10 := lt_of_lt_of_le d353 d76
  have d355 : x 2 < g10 := I10.fg.escapeLL ef2 d351.le d354
  have d356 : g4 < g10 := lt_of_le_of_lt d11 d355
  have d357 : g4 < pt140 := lt_of_lt_of_le d356 hp140.1
  have d358 : g10 < x 7 := lt_of_le_of_lt d77 d15
  have d359 : x 9 < h10 := lt_of_lt_of_le d9 d76
  have d360 : G10 < x 7 := I10.fg.escapeRL ef7 d358.le d359
  have d361 : G10 < G4 := lt_of_lt_of_le d360 d308.le
  have d362 : pt140 < G4 := lt_of_le_of_lt hp140.2 d361
  have d363 : H10 ≤ H4 := I4.fg.boundR ep140 d357.le d362.le
  have d364 : pt49 ≤ H4 := le_trans d350 d363
  obtain ⟨pt133, hp133, ep133⟩ := I10.fI.low
  have d365 : g1 ≤ x 10 := I1.gI.boundL eg2 d1.le (le_refl (x 2))
  have d366 : g1 ≤ pt133 := le_trans d365 hp133.1
  have d367 : x 11 ≤ G1 := I1.gI.boundR eg1 (le_refl (x 1)) d1.le
  have d368 : pt133 ≤ G1 := le_trans hp133.2 d367
  have d369 : h1 ≤ f10 := I1.fg.boundL ep133 d366 d368
  obtain ⟨pt142, hp142, ep142⟩ := I10.gf.high
  have d370 : h1 ≤ pt142 := le_trans d369 hp142.1
  obtain ⟨pt134, hp134, ep134⟩ := I10.fI.high
  have d371 : g1 ≤ pt134 := le_trans d365 hp134.1
  have d372 : pt134 ≤ G1 := le_trans hp134.2 d367
  have d373 : F10 ≤ H1 := I1.fg.boundR ep134 d371 d372
  have d374 : F10 ≤ x 2 := le_trans d373 d31
  have d375 : pt142 ≤ x 2 := le_trans hp142.2 d374
  have eh11 : (f ∘ g) (x 11) = x 11 := by rw [Function.comp_apply, eg11, ef5]
  have d376 : x 11 ≤ H10 := I10.hI.boundR eh11 d10.le (le_refl (x 11))
  have d377 : x 10 < H10 := lt_of_lt_of_le d10 d376
  have d378 : pt142 < x 2 := (Band.point eg2).escapeLR ep142 d375 d377
  have sa1 : ∀ t ∈ Icc (x 11) H4, (f ∘ g) t ≤ t := fun t ht => c.right t ⟨ht.1, ht.2.trans uH4.2⟩
  have d380 : Ha1 < H4 := Ia1.hI.strictDown sa1 (thin _ uH4 (Or.inr d145))
  have d381 : x 4 < pt80 := lt_of_le_of_lt d303 d311
  have d382 : f4 ≤ x 8 := I4.fI.boundL ef4 (le_refl (x 4)) d4.le
  have d383 : f4 < x 9 := lt_of_le_of_lt d382 d8
  have d384 : x 10 ≤ F5 := I5.fI.boundR ef6 d5.le (le_refl (x 6))
  have d385 : x 9 < F5 := lt_of_lt_of_le d9 d384
  have d386 : x 9 < f5 := I5.gf.escapeLR eg9 d385.le d251
  have d387 : f4 < f5 := lt_of_lt_of_le d383 d386.le
  have d388 : f4 < pt91 := lt_of_lt_of_le d387 hp91.1
  have d389 : x 1 < h4 := lt_of_lt_of_le d124 d56
  have d390 : h5 < h4 := lt_of_le_of_lt d122 d389
  have d391 : F4 < pt91 := I4.gf.escapeRL ep91 d388.le d390
  have d392 : F4 < H4 := lt_of_lt_of_le d391 d144
  have d393 : x 5 < pt80 := I4.fI.escapeRR ep80 d381.le d392
  have d394 : pt80 < x 6 := lt_of_lt_of_le d320 d247
  have d395 : H4 ≤ F5 := I5.fI.boundR ep80 d393.le d394.le
  have d396 : g10 ≤ pt84 := le_trans d77 hp84.1
  have d397 : pt84 ≤ G10 := le_trans hp84.2 d79
  have d398 : F5 ≤ H10 := I10.fg.boundR ep84 d396 d397
  have d399 : H4 ≤ H10 := le_trans d395 d398
  have d400 : Ha1 < H10 := lt_of_lt_of_le d380 d399
  have d408 : ga1 ≤ h5 := Ia1.gI.boundL ep91 d136.le d144
  have d409 : x 10 ≤ G1 := I1.gI.boundR eg2 d1.le (le_refl (x 2))
  have d410 : x 8 < G1 := lt_of_lt_of_le d85 d409
  have d411 : x 8 < g1 := I1.fg.escapeLR ef8 d410.le d65
  have d412 : g5 < g1 := lt_of_le_of_lt d84 d411
  have d413 : g5 < pt49 := lt_of_lt_of_le d412 hp49.1
  have d414 : x 4 < G10 := lt_of_lt_of_le d4 d126
  have d415 : x 8 < h10 := lt_of_lt_of_le d85 d76
  have d416 : x 4 < g10 := I10.fg.escapeLL ef4 d414.le d415
  have d417 : g8 < g10 := lt_of_le_of_lt d88 d416
  have d418 : g8 < pt140 := lt_of_lt_of_le d417 hp140.1
  have d419 : G10 < G8 := lt_of_lt_of_le d360 d90
  have d420 : pt140 < G8 := lt_of_le_of_lt hp140.2 d419
  have d421 : H10 ≤ H8 := I8.fg.boundR ep140 d418.le d420.le
  have d422 : H10 ≤ G5 := le_trans d421 d120
  have d423 : pt49 ≤ G5 := le_trans d350 d422
  have d424 : h5 ≤ h1 := I5.fg.boundL ep49 d413.le d423
  have d425 : h5 ≤ pt69 := le_trans d424 d27
  have d426 : h5 < x 1 := lt_of_le_of_lt d425 d74
  have d427 : ga1 < x 1 := lt_of_le_of_lt d408 d426
  have d428 : x 5 ≤ Ga1 := Ia1.gI.boundR eg11 (le_refl (x 11)) d20
  have d429 : x 1 < Ga1 := lt_of_lt_of_le d125 d428
  have d430 : ha1 ≤ x 3 := Ia1.fg.boundL ef1 d427.le d429.le
  have d431 : ha1 < h10 := lt_of_le_of_lt d430 d133
  have d434 : ga1 ≤ pt69 := le_trans d408 d425
  have d435 : g3 < x 5 := lt_of_le_of_lt d155 d125
  have d436 : H3 < x 8 := lt_of_lt_of_le d160 d7.le
  have d437 : H3 < x 9 := lt_of_lt_of_le d436 d8.le
  have d438 : H3 < x 10 := lt_of_lt_of_le d437 d9.le
  have d439 : H3 < x 11 := lt_of_lt_of_le d438 d10.le
  have d440 : G3 < x 5 := I3.fg.escapeRR ef5 d435.le d439
  have d441 : pt69 < x 5 := lt_of_le_of_lt hp69.2 d440
  have d442 : pt69 < Ga1 := lt_of_lt_of_le d441 d428
  have d443 : ha1 ≤ h3 := Ia1.fg.boundL ep69 d434 d442.le
  have d444 : G7 < G2 := lt_of_lt_of_le d47 d203.le
  have d445 : pt109 < G2 := lt_of_le_of_lt hp109.2 d444
  have d446 : h7 < h2 := lt_of_le_of_lt d335 d167
  have d447 : pt109 < g2 := I2.fg.escapeLL ep109 d445.le d446
  have d448 : h3 < g2 := lt_of_le_of_lt d39 d447
  have d449 : ha1 < g2 := lt_of_le_of_lt d443 d448
  obtain ⟨pt164, hp164, ep164⟩ := Ia1.fI.high
  have d451 : g5 < pt164 := lt_of_lt_of_le d87 hp164.1
  have d452 : pt164 ≤ G5 := le_trans hp164.2 d325
  have d453 : Fa1 ≤ H5 := I5.fg.boundR ep164 d451.le d452
  have d454 : x 7 ≤ F2 := I2.fI.boundR ef3 d2.le (le_refl (x 3))
  have d455 : H5 < F2 := lt_of_lt_of_le d251 d454
  have d456 : Fa1 < F2 := lt_of_le_of_lt d453 d455
  have d457 : pt171 < F2 := lt_of_le_of_lt hp171.2 d456
  have d458 : ha1 < h2 := lt_of_le_of_lt d443 d168
  have d459 : pt171 < f2 := I2.gf.escapeLL ep171 d457.le d458
  have d460 : pt171 < x 4 := lt_of_lt_of_le d459 d243
  obtain ⟨pt111, hp111, ep111⟩ := I7.gf.low
  obtain ⟨pt103, hp103, ep103⟩ := I7.fI.low
  have d463 : x 3 < pt103 := lt_of_lt_of_le d129 hp103.1
  have d464 : g6 < pt103 := lt_of_le_of_lt d264 d463
  have d465 : pt103 ≤ G6 := le_trans hp103.2 d276
  have d466 : h6 ≤ f7 := I6.fg.boundL ep103 d464.le d465
  have d467 : x 6 ≤ f7 := le_trans d282 d466
  have d468 : x 6 ≤ pt111 := le_trans d467 hp111.1
  have d469 : x 5 < G6 := lt_of_lt_of_le d16 d276
  have d470 : G7 < G6 := lt_of_lt_of_le d47 d469.le
  have d471 : pt109 < G6 := lt_of_le_of_lt hp109.2 d470
  have d472 : x 3 < h6 := lt_of_lt_of_le d128 d282
  have d473 : h7 < h6 := lt_of_le_of_lt d55 d472
  have d474 : pt109 < g6 := I6.fg.escapeLL ep109 d471.le d473
  have d475 : h7 < g6 := lt_of_le_of_lt d335 d474
  have d476 : x 7 < pt111 := I6.gI.escapeRL ep111 d468 d475
  have d477 : f3 < pt111 := lt_of_le_of_lt d34 d476
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have d478 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d4.le
  have d479 : x 7 < F4 := lt_of_lt_of_le d7 d478
  have d480 : x 7 < f4 := I4.gf.escapeLL eg7 d479.le d57
  have d481 : f7 < f4 := lt_of_lt_of_le d51 d480.le
  have d482 : f7 < pt82 := lt_of_lt_of_le d481 hp82.1
  have d483 : F7 < pt82 := I7.gf.escapeRR ep82 d482.le d310
  have d484 : F7 < F4 := lt_of_lt_of_le d483 hp82.2
  have d485 : pt111 < F4 := lt_of_le_of_lt hp111.2 d484
  have d486 : pt111 < f4 := I4.gf.escapeLL ep111 d485.le d58
  have d487 : f4 ≤ F3 := le_trans d382 d36
  have d488 : pt111 < F3 := lt_of_lt_of_le d486 d487
  have d489 : h3 ≤ h7 := I3.gf.boundL ep111 d477.le d488.le
  have d490 : h3 ≤ pt156 := le_trans d489 hp156.1
  have d491 : ha1 ≤ pt156 := le_trans d443 d490
  have d493 : x 1 < F10 := lt_of_lt_of_le d1 d342
  have d494 : pt156 < F10 := lt_of_le_of_lt hp156.2 d493
  have d498 : fa0 ≤ h7 := Ia0.fI.boundL ep109 d335 d338.le
  have d499 : h7 < x 2 := lt_of_le_of_lt d335 d336
  have d500 : fa0 < x 2 := lt_of_le_of_lt d498 d499
  have d501 : x 3 ≤ Fa0 := Ia0.fI.boundR ef1 d339.le (le_refl (x 1))
  have d502 : x 2 < Fa0 := lt_of_lt_of_le d2 d501
  have d503 : x 10 ≤ Ha0 := Ia0.gf.boundR eg2 d500.le d502.le
  have d504 : H5 < Ha0 := lt_of_lt_of_le d254 d503
  have d505 : Fa1 < Ha0 := lt_of_le_of_lt d453 d504
  have d507 : h1 < x 2 := lt_of_le_of_lt d21 d1
  have d508 : x 10 < pt49 := (Band.point ef10).escapeRL ep49 d346 d507
  have d509 : x 11 ≤ Ga0 := Ia0.gI.boundR eg1 d339.le (le_refl (x 1))
  have sa0 : ∀ t ∈ Icc h7 (x 1), t ≤ (f ∘ g) t := fun t ht => c.left t ⟨uh7.1.trans ht.1, ht.2⟩
  have d512 : h7 < ha0 := Ia0.hI.strictUp sa0 (thin _ uh7 (Or.inl d339))
  have d513 : h3 < ha0 := lt_of_le_of_lt d489 d512
  have d514 : ha1 < ha0 := lt_of_le_of_lt d443 d513
  have d519 : x 1 < x 10 := lt_of_lt_of_le d176 d9.le
  have d520 : f10 < x 10 := lt_of_le_of_lt d340 d519
  have d521 : x 6 < x 9 := lt_of_lt_of_le d248 d8.le
  have d522 : x 6 < x 10 := lt_of_lt_of_le d521 d9.le
  have d523 : x 6 < h10 := lt_of_lt_of_le d522 d76
  have d524 : F10 < x 10 := I10.gf.escapeRL eg10 d520.le d523
  have d525 : F10 < Ha0 := lt_of_lt_of_le d524 d503
  have d528 : Fa1 ≤ x 2 := by
    apply le_of_not_gt
    intro opp
    have d379 : pt142 < Fa1 := lt_of_lt_of_le d378 opp.le
    have d401 : pt142 < fa1 := Ia1.gf.escapeLR ep142 d379.le d400
    have d402 : h1 < fa1 := lt_of_le_of_lt d370 d401
    have d403 : pt49 < x 11 := Ia1.fI.escapeLL ep49 d364 d402
    have d404 : f10 ≤ h1 := I10.fI.boundL ep49 d346 d403.le
    have d405 : f10 ≤ g3 := le_trans d404 d26
    have d406 : f10 < fa1 := lt_of_le_of_lt hp142.1 d401
    have d407 : f10 < pt171 := lt_of_lt_of_le d406 hp171.1
    have d432 : F10 < pt171 := I10.gf.escapeRL ep171 d407.le d431
    have d433 : x 2 < pt171 := lt_of_le_of_lt d342 d432
    have d450 : x 3 < pt171 := I2.gI.escapeRL ep171 d433.le d449
    have d461 : g3 ≤ ha1 := I3.gI.boundL ep171 d450.le d460.le
    have d462 : f10 ≤ ha1 := le_trans d405 d461
    have d492 : f10 ≤ pt156 := le_trans d462 d491
    have d495 : Ga0 ≤ H10 := I10.gf.boundR ep156 d492 d494.le
    have d496 : Ga0 ≤ H4 := le_trans d495 d363
    have d497 : pt160 ≤ H4 := le_trans hp160.2 d496
    have d506 : pt160 < x 11 := Ia1.fI.escapeLR ep160 d497 d505
    have d510 : pt49 < Ga0 := lt_of_lt_of_le d403 d509
    have d511 : h1 ≤ ha1 := le_trans d26 d461
    have d515 : h1 < ha0 := lt_of_le_of_lt d511 d514
    have d516 : pt49 < ga0 := Ia0.fg.escapeLL ep49 d510.le d515
    have d517 : x 10 < ga0 := lt_of_lt_of_le d508 d516.le
    have d518 : x 10 < pt160 := lt_of_lt_of_le d517 hp160.1
    have d526 : x 11 < pt160 := I10.fI.escapeRR ep160 d518.le d525
    have d527 : pt160 < pt160 := lt_of_lt_of_le d506 d526.le
    exact (lt_irrefl _) d527
  have d529 : pt171 ≤ x 2 := le_trans hp171.2 d528
  have d530 : x 3 < G1 := lt_of_lt_of_le d132 d409
  have d531 : x 3 < g1 := I1.fg.escapeLR ef3 d530.le d66
  have d532 : ha1 < g1 := lt_of_le_of_lt d430 d531
  have d533 : pt171 < x 1 := I1.gI.escapeLL ep171 d529 d532
  have d534 : x 5 < x 11 := lt_of_lt_of_le d202 d10.le
  have d535 : G7 < x 11 := lt_of_lt_of_le d47 d534.le
  have d536 : pt109 < x 11 := lt_of_le_of_lt hp109.2 d535
  have d537 : pt109 < Ga0 := lt_of_lt_of_le d536 d509
  have d538 : pt109 < ga0 := Ia0.fg.escapeLL ep109 d537.le d512
  have d539 : h3 < ga0 := lt_of_le_of_lt d39 d538
  have d540 : ha1 < ga0 := lt_of_le_of_lt d443 d539
  have d541 : pt171 < h7 := Ia0.gI.escapeLL ep171 d533.le d540
  obtain ⟨pt71, hp71, ep71⟩ := I3.gf.low
  have d542 : x 7 ≤ F3 := I3.fI.boundR ef3 (le_refl (x 3)) d3.le
  have d543 : x 6 < F3 := lt_of_lt_of_le d6 d542
  have d544 : x 6 < f3 := I3.gf.escapeLR eg6 d543.le d436
  have d545 : f7 < f3 := lt_of_le_of_lt d50 d544
  have d546 : f7 < pt71 := lt_of_lt_of_le d545 hp71.1
  have d547 : f3 < x 9 := lt_of_le_of_lt d34 d52
  have d548 : F3 < x 9 := I3.gf.escapeRR eg9 d547.le d160
  have d549 : F3 < F7 := lt_of_lt_of_le d548 d53
  have d550 : pt71 < F7 := lt_of_le_of_lt hp71.2 d549
  have d551 : h7 ≤ h3 := I7.gf.boundL ep71 d546.le d550.le
  have d552 : pt171 < h3 := lt_of_lt_of_le d541 d551
  have d553 : h1 < h3 := lt_of_le_of_lt d329 d552
  have d554 : H3 ≤ h4 := le_trans d157 d56
  have d555 : H3 ≤ H4 := le_trans d554 d147
  have d556 : h1 < h4 := lt_of_le_of_lt d149 d146
  have d557 : g4 < x 8 := lt_of_le_of_lt d11 d97
  have d558 : x 8 < G4 := lt_of_lt_of_le d8 d18
  have d559 : x 6 ≤ H4 := I4.fg.boundR ef8 d557.le d558.le
  have d560 : H5 ≤ H4 := le_trans d117 d559
  have d561 : H1 < h6 := lt_of_lt_of_le d65 d282
  have d562 : h1 < h6 := lt_of_le_of_lt d149 d561
  obtain ⟨pt100, hp100, ep100⟩ := I6.fg.high
  have d563 : x 3 ≤ G6 := I6.gI.boundR eg7 d6.le (le_refl (x 7))
  have d564 : x 2 < G6 := lt_of_lt_of_le d2 d563
  have d565 : x 2 < g6 := I6.fg.escapeLL ef2 d564.le d283
  have d566 : g4 < g6 := lt_of_le_of_lt d11 d565
  have d567 : g4 < pt100 := lt_of_lt_of_le d566 hp100.1
  have d568 : g6 < x 9 := lt_of_le_of_lt d264 d131
  have d569 : x 5 < h6 := lt_of_lt_of_le d5 d282
  have d570 : G6 < x 9 := I6.fg.escapeRL ef9 d568.le d569
  have d571 : G6 < G4 := lt_of_lt_of_le d570 d18
  have d572 : pt100 < G4 := lt_of_le_of_lt hp100.2 d571
  have d573 : H6 ≤ H4 := I4.fg.boundR ep100 d567.le d572.le
  have d574 : h1 < h7 := lt_of_le_of_lt d329 d541
  have d575 : g4 < x 4 := lt_of_le_of_lt d11 d12
  have d576 : x 4 < G4 := lt_of_lt_of_le d352 d18
  have d577 : x 8 ≤ H4 := I4.fg.boundR ef4 d575.le d576.le
  have d578 : H7 ≤ H4 := le_trans d43 d577
  have d579 : H1 < h8 := lt_of_lt_of_le d67 d98
  have d580 : h1 < h8 := lt_of_le_of_lt d149 d579
  have d581 : x 2 < G8 := lt_of_lt_of_le d12 d265
  have d582 : x 4 < h8 := lt_of_lt_of_le d272 d98
  have d583 : x 2 < g8 := I8.fg.escapeLL ef2 d581.le d582
  have d584 : g4 < g8 := lt_of_le_of_lt d11 d583
  have d585 : g4 < pt120 := lt_of_lt_of_le d584 hp120.1
  have d586 : G8 < G4 := lt_of_lt_of_le d275 d558.le
  have d587 : pt120 < G4 := lt_of_le_of_lt hp120.2 d586
  have d588 : H8 ≤ H4 := I4.fg.boundR ep120 d585.le d587.le
  have d589 : g4 < x 6 := lt_of_le_of_lt d11 d95
  have d590 : x 6 < G4 := lt_of_lt_of_le d521 d18
  have d591 : x 10 ≤ H4 := I4.fg.boundR ef6 d589.le d590.le
  have d592 : H9 ≤ H4 := le_trans d191 d591
  have d593 : H1 < h10 := lt_of_lt_of_le d69 d76
  have d594 : h1 < h10 := lt_of_le_of_lt d149 d593
  obtain ⟨pt173, hp173, ep173⟩ := Ia2.fI.low
  obtain ⟨pt51, hp51, ep51⟩ := I1.gf.low
  have d595 : x 2 < pt51 := lt_of_lt_of_le d70 hp51.1
  have d596 : h1 < g2 := lt_of_le_of_lt d27 d169
  have d597 : x 3 < pt51 := I2.gI.escapeRL ep51 d595.le d596
  obtain ⟨pt44, hp44, ep44⟩ := I1.fI.high
  have d598 : g3 ≤ pt44 := le_trans d155 hp44.1
  have d599 : pt44 ≤ G3 := le_trans hp44.2 d153
  have d600 : F1 ≤ H3 := I3.fg.boundR ep44 d598 d599
  have d601 : pt51 ≤ H3 := le_trans hp51.2 d600
  have d602 : pt51 ≤ x 4 := le_trans d601 d157
  have d603 : g3 ≤ h1 := I3.gI.boundL ep51 d597.le d602
  have d604 : g3 ≤ pt173 := le_trans d603 hp173.1
  have d605 : x 1 < G3 := lt_of_lt_of_le d1 d153
  have d606 : pt173 < G3 := lt_of_le_of_lt hp173.2 d605
  have d607 : h3 ≤ fa2 := I3.fg.boundL ep173 d604 d606.le
  have d608 : h7 ≤ fa2 := le_trans d551 d607
  have d609 : pt171 < fa2 := lt_of_lt_of_le d541 d608
  have d610 : h1 < fa2 := lt_of_le_of_lt d329 d609
  obtain ⟨pt174, hp174, ep174⟩ := Ia2.fI.high
  have d611 : g3 ≤ pt174 := le_trans d603 hp174.1
  have d612 : pt174 < G3 := lt_of_le_of_lt hp174.2 d605
  have d613 : Fa2 ≤ H3 := I3.fg.boundR ep174 d611 d612.le
  have eh5 : (f ∘ g) (x 5) = x 5 := by rw [Function.comp_apply, eg5, ef9]
  have d614 : x 5 ≤ H4 := I4.hI.boundR eh5 d4.le (le_refl (x 5))
  have d615 : H3 < H4 := lt_of_lt_of_le d158 d614
  have d616 : Fa2 < H4 := lt_of_le_of_lt d613 d615
  have d617 : x 1 < F1 := lt_of_lt_of_le d123 d60
  have d618 : H1 < x 11 := lt_of_lt_of_le d69 d10.le
  have d619 : x 1 < f1 := I1.gf.escapeLR eg1 d617.le d618
  have d620 : h1 < f1 := lt_of_le_of_lt d21 d619
  have d621 : f1 < x 5 := lt_of_le_of_lt d22 d41
  have d622 : F1 < x 5 := I1.gf.escapeRR eg5 d621.le d68
  have d623 : F1 < H4 := lt_of_lt_of_le d622 d614
  have d624 : h1 < x 3 := lt_of_le_of_lt d149 d62
  have d625 : h1 < f2 := lt_of_lt_of_le d624 d197.le
  have d626 : g4 ≤ pt54 := le_trans d11 hp54.1
  have d627 : pt54 < G4 := lt_of_lt_of_le d214 d18
  have d628 : F2 ≤ H4 := I4.fg.boundR ep54 d626 d627.le
  have d629 : x 1 < F3 := lt_of_lt_of_le d174 d542
  have d630 : x 1 < f3 := I3.gf.escapeLR eg1 d629.le d439
  have d631 : h1 < f3 := lt_of_le_of_lt d21 d630
  obtain ⟨pt64, hp64, ep64⟩ := I3.fI.high
  have d632 : x 2 < pt64 := lt_of_lt_of_le d2 hp64.1
  have d633 : g4 < pt64 := lt_of_le_of_lt d11 d632
  have d634 : pt64 < x 5 := lt_of_le_of_lt hp64.2 d4
  have d635 : pt64 < x 6 := lt_of_lt_of_le d634 d5.le
  have d636 : pt64 < x 7 := lt_of_lt_of_le d635 d6.le
  have d637 : pt64 < x 8 := lt_of_lt_of_le d636 d7.le
  have d638 : pt64 < x 9 := lt_of_lt_of_le d637 d8.le
  have d639 : pt64 < G4 := lt_of_lt_of_le d638 d18
  have d640 : F3 ≤ H4 := I4.fg.boundR ep64 d633.le d639.le
  have d641 : x 3 < F4 := lt_of_lt_of_le d130 d478
  have d642 : x 3 < f4 := I4.gf.escapeLL eg3 d641.le d389
  have d643 : h1 < f4 := lt_of_lt_of_le d624 d642.le
  obtain ⟨pt74, hp74, ep74⟩ := I4.fI.high
  have d644 : x 2 < pt74 := lt_of_lt_of_le d12 hp74.1
  have d645 : g4 < pt74 := lt_of_le_of_lt d11 d644
  have d646 : pt74 < x 6 := lt_of_le_of_lt hp74.2 d5
  have d647 : pt74 < x 7 := lt_of_lt_of_le d646 d6.le
  have d648 : pt74 < x 8 := lt_of_lt_of_le d647 d7.le
  have d649 : pt74 < x 9 := lt_of_lt_of_le d648 d8.le
  have d650 : pt74 < G4 := lt_of_lt_of_le d649 d18
  have d651 : F4 ≤ H4 := I4.fg.boundR ep74 d645.le d650.le
  have d652 : x 1 < F5 := lt_of_lt_of_le d519 d384
  have d653 : H5 < x 11 := lt_of_lt_of_le d254 d10.le
  have d654 : x 1 < f5 := I5.gf.escapeLR eg1 d652.le d653
  have d655 : h1 < f5 := lt_of_le_of_lt d21 d654
  have d656 : x 3 < F6 := lt_of_lt_of_le d131 d280
  have d657 : x 1 < h6 := lt_of_lt_of_le d173 d282
  have d658 : x 3 < f6 := I6.gf.escapeLL eg3 d656.le d657
  have d659 : h1 < f6 := lt_of_lt_of_le d624 d658.le
  have d660 : x 2 < pt94 := lt_of_lt_of_le d95 hp94.1
  have d661 : g4 < pt94 := lt_of_le_of_lt d11 d660
  have d662 : pt94 < x 8 := lt_of_le_of_lt hp94.2 d7
  have d663 : pt94 < x 9 := lt_of_lt_of_le d662 d8.le
  have d664 : pt94 < G4 := lt_of_lt_of_le d663 d18
  have d665 : F6 ≤ H4 := I4.fg.boundR ep94 d661.le d664.le
  have d666 : x 6 ≤ F7 := I7.fI.boundR ef8 d7.le (le_refl (x 8))
  have d667 : x 1 < F7 := lt_of_lt_of_le d173 d666
  have d668 : x 1 < f7 := I7.gf.escapeLR eg1 d667.le d46
  have d669 : h1 < f7 := lt_of_le_of_lt d21 d668
  obtain ⟨pt104, hp104, ep104⟩ := I7.fI.high
  have d670 : x 2 < pt104 := lt_of_lt_of_le d96 hp104.1
  have d671 : g4 < pt104 := lt_of_le_of_lt d11 d670
  have d672 : pt104 < x 9 := lt_of_le_of_lt hp104.2 d8
  have d673 : pt104 < G4 := lt_of_lt_of_le d672 d18
  have d674 : F7 ≤ H4 := I4.fg.boundR ep104 d671.le d673.le
  have d675 : x 3 < F8 := lt_of_lt_of_le d41 d93
  have d676 : x 1 < h8 := lt_of_lt_of_le d175 d98
  have d677 : x 3 < f8 := I8.gf.escapeLL eg3 d675.le d676
  have d678 : h1 < f8 := lt_of_lt_of_le d624 d677.le
  have d679 : x 2 < pt114 := lt_of_lt_of_le d97 hp114.1
  have d680 : g4 < pt114 := lt_of_le_of_lt d11 d679
  have d681 : pt114 ≤ G4 := le_trans hp114.2 d18
  have d682 : F8 ≤ H4 := I4.fg.boundR ep114 d680.le d681
  have d683 : x 2 ≤ F9 := I9.fI.boundR ef10 d9.le (le_refl (x 10))
  have d684 : x 1 < F9 := lt_of_lt_of_le d1 d683
  have d685 : x 1 < f9 := I9.gf.escapeLR eg1 d684.le d200
  have d686 : h1 < f9 := lt_of_le_of_lt d21 d685
  have d687 : pt62 ≤ H4 := le_trans hp62.2 d628
  have d688 : F9 < H4 := lt_of_lt_of_le d206 d687
  have d689 : f10 < x 3 := lt_of_le_of_lt d340 d123
  have d690 : x 1 < h10 := lt_of_lt_of_le d519 d76
  have d691 : F10 < x 3 := I10.gf.escapeRL eg3 d689.le d690
  have d692 : x 3 < H4 := lt_of_lt_of_le d57 d147
  have d693 : F10 < H4 := lt_of_lt_of_le d691 d692.le
  have d694 : g4 < x 3 := lt_of_le_of_lt d11 d2
  have d695 : x 3 < G4 := lt_of_lt_of_le d131 d18
  have d696 : x 7 ≤ H4 := I4.fg.boundR ef3 d694.le d695.le
  have d697 : H5 < H4 := lt_of_lt_of_le d251 d696
  have d698 : Fa1 < H4 := lt_of_le_of_lt d453 d697
  have d699 : x 5 < G1 := lt_of_lt_of_le d202 d409
  have d700 : x 5 < g1 := I1.fg.escapeLR ef5 d699.le d618
  have d701 : F1 < g1 := lt_of_lt_of_le d622 d700.le
  have d702 : x 5 < F3 := lt_of_lt_of_le d15 d542
  have d703 : x 5 < f3 := I3.gf.escapeLR eg5 d702.le d437
  have d704 : G3 < f3 := lt_of_lt_of_le d440 d703.le
  have d705 : x 5 < F7 := lt_of_lt_of_le d5 d666
  have d706 : x 5 < f7 := I7.gf.escapeLR eg5 d705.le d44
  have d707 : G7 < f7 := lt_of_lt_of_le d47 d706.le
  have d708 : f9 < f8 := lt_of_lt_of_le d193 d677.le
  have d709 : f9 < pt122 := lt_of_lt_of_le d708 hp122.1
  have d710 : H9 < H8 := lt_of_lt_of_le d200 d92
  have d711 : F9 < pt122 := I9.gf.escapeRR ep122 d709.le d710
  have d712 : H5 ≤ h6 := le_trans d117 d282
  have d713 : F8 ≤ h6 := le_trans d116 d712
  obtain ⟨pt125, hp125, ep125⟩ := I9.gI.low
  have d714 : f6 ≤ x 9 := I6.fI.boundL ef7 d6.le (le_refl (x 7))
  have d715 : f6 ≤ pt125 := le_trans d714 hp125.1
  have d716 : x 10 ≤ F6 := I6.fI.boundR ef6 (le_refl (x 6)) d6.le
  have d717 : pt125 ≤ F6 := le_trans hp125.2 d716
  have d718 : h6 ≤ g9 := I6.gf.boundL ep125 d715 d717
  have d719 : F8 ≤ g9 := le_trans d713 d718
  have d720 : pt122 ≤ g9 := le_trans hp122.2 d719
  have d721 : F9 < g9 := lt_of_lt_of_le d711 d720
  have d722 : x 3 < G10 := lt_of_lt_of_le d41 d126
  have d723 : x 7 < x 10 := lt_of_lt_of_le d52 d9.le
  have d724 : x 7 < h10 := lt_of_lt_of_le d723 d76
  have d725 : x 3 < g10 := I10.fg.escapeLL ef3 d722.le d724
  have d726 : F10 < g10 := lt_of_lt_of_le d691 d725.le
  have d727 : x 10 ≤ f5 := le_trans d76 d81
  obtain ⟨pt169, hp169, ep169⟩ := Ia1.fg.low
  have d728 : g3 ≤ h5 := le_trans d245 d300
  obtain ⟨pt165, hp165, ep165⟩ := Ia1.gI.low
  have d729 : f5 ≤ x 10 := I5.fI.boundL ef6 d5.le (le_refl (x 6))
  have d730 : f5 < x 11 := lt_of_le_of_lt d729 d10
  have d731 : f5 < pt165 := lt_of_lt_of_le d730 hp165.1
  have d732 : pt165 ≤ F5 := le_trans hp165.2 d395
  have d733 : h5 ≤ ga1 := I5.gf.boundL ep165 d731.le d732
  have d734 : g3 ≤ ga1 := le_trans d728 d733
  have d735 : g3 ≤ pt169 := le_trans d734 hp169.1
  obtain ⟨pt166, hp166, ep166⟩ := Ia1.gI.high
  have d736 : f5 < pt166 := lt_of_lt_of_le d730 hp166.1
  have d737 : pt166 ≤ F5 := le_trans hp166.2 d395
  have d738 : Ga1 ≤ H5 := I5.gf.boundR ep166 d736.le d737
  have d739 : H5 < G2 := lt_of_lt_of_le d254 d162
  have d740 : Ga1 < G2 := lt_of_le_of_lt d738 d739
  have d741 : pt169 < G2 := lt_of_le_of_lt hp169.2 d740
  have d742 : pt169 < g2 := I2.fg.escapeLL ep169 d741.le d458
  have d743 : x 1 ≤ G3 := I3.gI.boundR eg3 (le_refl (x 3)) d3.le
  have d744 : g2 ≤ G3 := le_trans d172 d743
  have d745 : pt169 < G3 := lt_of_lt_of_le d742 d744
  have d746 : h3 ≤ ha1 := I3.fg.boundL ep169 d735 d745.le
  have d747 : h7 ≤ ha1 := le_trans d551 d746
  have d748 : pt171 < ha1 := lt_of_lt_of_le d541 d747
  have d749 : h1 < ha1 := lt_of_le_of_lt d329 d748
  obtain ⟨pt175, hp175, ep175⟩ := Ia2.gI.low
  have d750 : Fa1 ≤ F10 := le_trans d528 d342
  have d751 : pt171 ≤ F10 := le_trans hp171.2 d750
  have d752 : pt171 < f10 := I10.gf.escapeLL ep171 d751 d431
  have d753 : h1 < f10 := lt_of_le_of_lt d329 d752
  have d754 : x 11 < pt49 := I10.fI.escapeRL ep49 d346 d753
  have d755 : fa1 ≤ h1 := Ia1.fI.boundL ep49 d754.le d364
  have d756 : fa1 ≤ pt175 := le_trans d755 hp175.1
  have d757 : x 1 ≤ Fa1 := Ia1.fI.boundR ef11 (le_refl (x 11)) d20
  have d758 : pt175 ≤ Fa1 := le_trans hp175.2 d757
  have d759 : ha1 ≤ ga2 := Ia1.gf.boundL ep175 d756 d758
  have d760 : h1 < ga2 := lt_of_lt_of_le d749 d759
  obtain ⟨pt176, hp176, ep176⟩ := Ia2.gI.high
  have d761 : fa1 ≤ pt176 := le_trans d755 hp176.1
  have d762 : pt176 ≤ Fa1 := le_trans hp176.2 d757
  have d763 : Ga2 ≤ Ha1 := Ia1.gf.boundR ep176 d761 d762
  have d764 : Ga2 < H4 := lt_of_le_of_lt d763 d380
  have d765 : x 1 < G1 := lt_of_lt_of_le d519 d409
  have d766 : x 1 < g1 := I1.fg.escapeLR ef1 d765.le d62
  have d767 : h1 < g1 := lt_of_le_of_lt d21 d766
  have d768 : G1 ≤ H4 := le_trans d349 d363
  have d769 : x 1 < x 11 := lt_of_lt_of_le d519 d10.le
  have d770 : g2 < x 11 := lt_of_le_of_lt d172 d769
  have d771 : G2 < x 11 := I2.fg.escapeRL ef11 d770.le d196
  have d772 : G2 < H4 := lt_of_lt_of_le d771 d20
  have d773 : G3 < H4 := lt_of_lt_of_le d161 d692.le
  have d774 : x 2 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d4.le
  have d775 : x 1 < G4 := lt_of_lt_of_le d1 d774
  have d776 : x 1 < g4 := I4.fg.escapeLL ef1 d775.le d57
  have d777 : h1 < g4 := lt_of_le_of_lt d21 d776
  have d778 : G4 < H4 := lt_of_lt_of_le d106 d591
  have d779 : x 3 < G5 := lt_of_lt_of_le d130 d249
  have d780 : x 3 < g5 := I5.fg.escapeLR ef3 d779.le d251
  have d781 : h1 < g5 := lt_of_lt_of_le d624 d780.le
  have d782 : G5 ≤ H4 := le_trans d262 d588
  have d783 : x 1 < G6 := lt_of_lt_of_le d123 d563
  have d784 : x 1 < g6 := I6.fg.escapeLL ef1 d783.le d472
  have d785 : h1 < g6 := lt_of_le_of_lt d21 d784
  have d786 : G6 < H4 := lt_of_lt_of_le d570 d309
  have d787 : pt171 < g7 := lt_of_lt_of_le d541 d334
  have d788 : h1 < g7 := lt_of_le_of_lt d329 d787
  have d789 : G7 < H4 := lt_of_lt_of_le d47 d614
  have d790 : x 1 < G8 := lt_of_lt_of_le d124 d265
  have d791 : x 3 < h8 := lt_of_lt_of_le d130 d98
  have d792 : x 1 < g8 := I8.fg.escapeLL ef1 d790.le d791
  have d793 : h1 < g8 := lt_of_le_of_lt d21 d792
  obtain ⟨pt116, hp116, ep116⟩ := I8.gI.high
  have d794 : f4 ≤ pt116 := le_trans d382 hp116.1
  have d795 : pt116 < x 10 := lt_of_le_of_lt hp116.2 d9
  have d796 : pt116 < x 11 := lt_of_lt_of_le d795 d10.le
  have d797 : x 11 ≤ F4 := I4.fI.boundR ef5 d4.le (le_refl (x 5))
  have d798 : pt116 < F4 := lt_of_lt_of_le d796 d797
  have d799 : G8 ≤ H4 := I4.gf.boundR ep116 d794 d798.le
  have d800 : h1 < x 5 := lt_of_le_of_lt d149 d64
  have d801 : x 6 ≤ G9 := I9.gI.boundR eg10 d9.le (le_refl (x 10))
  have d802 : x 5 < G9 := lt_of_lt_of_le d5 d801
  have d803 : x 5 < g9 := I9.fg.escapeLR ef5 d802.le d200
  have d804 : h1 < g9 := lt_of_lt_of_le d800 d803.le
  obtain ⟨pt126, hp126, ep126⟩ := I9.gI.high
  have d805 : x 8 < pt126 := lt_of_lt_of_le d8 hp126.1
  have d806 : f4 < pt126 := lt_of_le_of_lt d382 d805
  have d807 : pt126 < x 11 := lt_of_le_of_lt hp126.2 d10
  have d808 : pt126 < F4 := lt_of_lt_of_le d807 d797
  have d809 : G9 ≤ H4 := I4.gf.boundR ep126 d806.le d808.le
  have d810 : h1 < g10 := lt_of_le_of_lt d21 d134
  obtain ⟨pt136, hp136, ep136⟩ := I10.gI.high
  have d811 : x 8 < pt136 := lt_of_lt_of_le d85 hp136.1
  have d812 : f4 < pt136 := lt_of_le_of_lt d382 d811
  have d813 : pt136 ≤ F4 := le_trans hp136.2 d797
  have d814 : G10 ≤ H4 := I4.gf.boundR ep136 d812.le d813
  have d815 : h1 ≤ ga1 := le_trans d301 d733
  have d816 : Ga1 < H4 := lt_of_le_of_lt d738 d697
  have d817 : Fa2 ≤ x 4 := le_trans d613 d157
  obtain ⟨pt96, hp96, ep96⟩ := I6.gI.high
  have d818 : f7 ≤ pt96 := le_trans d50 hp96.1
  have d819 : pt96 < x 8 := lt_of_le_of_lt hp96.2 d7
  have d820 : pt96 < x 9 := lt_of_lt_of_le d819 d8.le
  have d821 : pt96 < F7 := lt_of_lt_of_le d820 d53
  have d822 : G6 ≤ H7 := I7.gf.boundR ep96 d818 d821.le
  have d823 : H7 < f6 := lt_of_le_of_lt d43 d284
  have d824 : G6 < f6 := lt_of_le_of_lt d822 d823
  obtain ⟨pt53, hp53, ep53⟩ := I2.fI.low
  have d825 : g4 ≤ pt53 := le_trans d11 hp53.1
  have d826 : pt53 < x 4 := lt_of_le_of_lt hp53.2 d3
  have d827 : pt53 < x 5 := lt_of_lt_of_le d826 d4.le
  have d828 : pt53 < x 6 := lt_of_lt_of_le d827 d5.le
  have d829 : pt53 < x 7 := lt_of_lt_of_le d828 d6.le
  have d830 : pt53 < x 8 := lt_of_lt_of_le d829 d7.le
  have d831 : pt53 < x 9 := lt_of_lt_of_le d830 d8.le
  have d832 : pt53 < G4 := lt_of_lt_of_le d831 d18
  have d833 : h4 ≤ f2 := I4.fg.boundL ep53 d825 d832.le
  have d834 : x 4 ≤ f2 := le_trans d56 d833
  have d835 : f2 < x 5 := lt_of_le_of_lt d243 d4
  have d836 : f2 < f3 := lt_of_lt_of_le d835 d703.le
  have d837 : f2 < pt71 := lt_of_lt_of_le d836 hp71.1
  have d838 : F2 < pt71 := I2.gf.escapeRL ep71 d837.le d168
  have d839 : g7 ≤ pt64 := le_trans d40 hp64.1
  have d840 : pt64 ≤ G7 := le_trans hp64.2 d303
  have d841 : F3 ≤ H7 := I7.fg.boundR ep64 d839 d840
  have d842 : pt71 ≤ H7 := le_trans hp71.2 d841
  have d843 : pt71 ≤ x 8 := le_trans d842 d43
  have d844 : F2 < x 8 := lt_of_lt_of_le d838 d843
  obtain ⟨pt73, hp73, ep73⟩ := I4.fI.low
  have d845 : g8 ≤ pt73 := le_trans d88 hp73.1
  have d846 : pt73 < x 6 := lt_of_le_of_lt hp73.2 d5
  have d847 : pt73 < x 7 := lt_of_lt_of_le d846 d6.le
  have d848 : pt73 < G8 := lt_of_lt_of_le d847 d90
  have d849 : h8 ≤ f4 := I8.fg.boundL ep73 d845 d848.le
  have d850 : x 8 ≤ f4 := le_trans d98 d849
  have d851 : F9 < x 6 := lt_of_lt_of_le d711 d119
  have aux : Trap f g x h1 H4 := by
    refine ⟨d75,d145,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases le_total t (x 2) with l1|l1
      · exact ⟨(le_refl h1).trans (I1.hI.boundL (t := t) rfl ht.1 l1), (I1.hI.boundR (t := t) rfl ht.1 l1).trans d148.le⟩
      rcases le_total t (x 3) with l2|l2
      · exact ⟨d152.trans (I2.hI.boundL (t := t) rfl l1 l2), (I2.hI.boundR (t := t) rfl l1 l2).trans d222⟩
      rcases le_total t (x 4) with l3|l3
      · exact ⟨d553.le.trans (I3.hI.boundL (t := t) rfl l2 l3), (I3.hI.boundR (t := t) rfl l2 l3).trans d555⟩
      rcases le_total t (x 5) with l4|l4
      · exact ⟨d556.le.trans (I4.hI.boundL (t := t) rfl l3 l4), (I4.hI.boundR (t := t) rfl l3 l4).trans (le_refl H4)⟩
      rcases le_total t (x 6) with l5|l5
      · exact ⟨d301.trans (I5.hI.boundL (t := t) rfl l4 l5), (I5.hI.boundR (t := t) rfl l4 l5).trans d560⟩
      rcases le_total t (x 7) with l6|l6
      · exact ⟨d562.le.trans (I6.hI.boundL (t := t) rfl l5 l6), (I6.hI.boundR (t := t) rfl l5 l6).trans d573⟩
      rcases le_total t (x 8) with l7|l7
      · exact ⟨d574.le.trans (I7.hI.boundL (t := t) rfl l6 l7), (I7.hI.boundR (t := t) rfl l6 l7).trans d578⟩
      rcases le_total t (x 9) with l8|l8
      · exact ⟨d580.le.trans (I8.hI.boundL (t := t) rfl l7 l8), (I8.hI.boundR (t := t) rfl l7 l8).trans d588⟩
      rcases le_total t (x 10) with l9|l9
      · exact ⟨d246.trans (I9.hI.boundL (t := t) rfl l8 l9), (I9.hI.boundR (t := t) rfl l8 l9).trans d592⟩
      exact ⟨d594.le.trans (I10.hI.boundL (t := t) rfl l9 ht.2), (I10.hI.boundR (t := t) rfl l9 ht.2).trans d363⟩
    · intro t ht
      rcases le_total t (x 1) with l1|l1
      · exact ⟨d610.le.trans (Ia2.fI.boundL (t := t) rfl ht.1 l1), (Ia2.fI.boundR (t := t) rfl ht.1 l1).trans d616.le⟩
      rcases le_total t (x 2) with l2|l2
      · exact ⟨d620.le.trans (I1.fI.boundL (t := t) rfl l1 l2), (I1.fI.boundR (t := t) rfl l1 l2).trans d623.le⟩
      rcases le_total t (x 3) with l3|l3
      · exact ⟨d625.le.trans (I2.fI.boundL (t := t) rfl l2 l3), (I2.fI.boundR (t := t) rfl l2 l3).trans d628⟩
      rcases le_total t (x 4) with l4|l4
      · exact ⟨d631.le.trans (I3.fI.boundL (t := t) rfl l3 l4), (I3.fI.boundR (t := t) rfl l3 l4).trans d640⟩
      rcases le_total t (x 5) with l5|l5
      · exact ⟨d643.le.trans (I4.fI.boundL (t := t) rfl l4 l5), (I4.fI.boundR (t := t) rfl l4 l5).trans d651⟩
      rcases le_total t (x 6) with l6|l6
      · exact ⟨d655.le.trans (I5.fI.boundL (t := t) rfl l5 l6), (I5.fI.boundR (t := t) rfl l5 l6).trans d143⟩
      rcases le_total t (x 7) with l7|l7
      · exact ⟨d659.le.trans (I6.fI.boundL (t := t) rfl l6 l7), (I6.fI.boundR (t := t) rfl l6 l7).trans d665⟩
      rcases le_total t (x 8) with l8|l8
      · exact ⟨d669.le.trans (I7.fI.boundL (t := t) rfl l7 l8), (I7.fI.boundR (t := t) rfl l7 l8).trans d674⟩
      rcases le_total t (x 9) with l9|l9
      · exact ⟨d678.le.trans (I8.fI.boundL (t := t) rfl l8 l9), (I8.fI.boundR (t := t) rfl l8 l9).trans d682⟩
      rcases le_total t (x 10) with l10|l10
      · exact ⟨d686.le.trans (I9.fI.boundL (t := t) rfl l9 l10), (I9.fI.boundR (t := t) rfl l9 l10).trans d688.le⟩
      rcases le_total t (x 11) with l11|l11
      · exact ⟨d369.trans (I10.fI.boundL (t := t) rfl l10 l11), (I10.fI.boundR (t := t) rfl l10 l11).trans d693.le⟩
      exact ⟨d328.trans (Ia1.fI.boundL (t := t) rfl l11 ht.2), (Ia1.fI.boundR (t := t) rfl l11 ht.2).trans d698.le⟩
    · exact fun t ht => lt_of_le_of_lt (I1.fI.boundR (t := t) rfl ht.1 ht.2) (d701.trans_le (I1.gI.boundL (t := t) rfl ht.1 ht.2))
    · exact fun t ht => lt_of_le_of_lt (I3.gI.boundR (t := t) rfl ht.1 ht.2) (d704.trans_le (I3.fI.boundL (t := t) rfl ht.1 ht.2))
    · exact fun t ht => lt_of_le_of_lt (I7.gI.boundR (t := t) rfl ht.1 ht.2) (d707.trans_le (I7.fI.boundL (t := t) rfl ht.1 ht.2))
    · exact fun t ht => lt_of_le_of_lt (I9.fI.boundR (t := t) rfl ht.1 ht.2) (d721.trans_le (I9.gI.boundL (t := t) rfl ht.1 ht.2))
    · exact fun t ht => lt_of_le_of_lt (I10.fI.boundR (t := t) rfl ht.1 ht.2) (d726.trans_le (I10.gI.boundL (t := t) rfl ht.1 ht.2))
    · exact fun t ht => d727.trans (I5.fI.boundL (t := t) rfl ht.1 ht.2)
    · exact fun t ht => (Ia1.fI.boundR (t := t) rfl ht.1 ht.2).trans d528
  refine ⟨h1,H4,aux,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have sub : Icc (x 1) (x 11) ⊆ J :=
      Icc_subset_Icc (c.unit 1 (by decide) (by decide)).1 (c.unit 11 (by decide) (by decide)).2
    have sc := isPreconnected_Icc.image _ ((c.cf.comp c.cg c.mg).mono sub)
    obtain ⟨a,ma,ea⟩ := I1.hI.low
    obtain ⟨b,mb,eb⟩ := I4.hI.high
    exact Set.Subset.antisymm aux.start.image_subset (sc.Icc_subset
      ⟨a,⟨ma.1,ma.2.trans (c.xs (show 2 < 11 by decide)).le⟩,ea⟩
      ⟨b,⟨(c.xs (show 1 < 4 by decide)).le.trans mb.1,
        mb.2.trans (c.xs (show 5 < 11 by decide)).le⟩,eb⟩)
  · intro t ht
    rcases le_total t (x 1) with l1|l1
    · exact ⟨d760.le.trans (Ia2.gI.boundL (t := t) rfl ht.1 l1), (Ia2.gI.boundR (t := t) rfl ht.1 l1).trans d764.le⟩
    rcases le_total t (x 2) with l2|l2
    · exact ⟨d767.le.trans (I1.gI.boundL (t := t) rfl l1 l2), (I1.gI.boundR (t := t) rfl l1 l2).trans d768⟩
    rcases le_total t (x 3) with l3|l3
    · exact ⟨d596.le.trans (I2.gI.boundL (t := t) rfl l2 l3), (I2.gI.boundR (t := t) rfl l2 l3).trans d772.le⟩
    rcases le_total t (x 4) with l4|l4
    · exact ⟨d26.trans (I3.gI.boundL (t := t) rfl l3 l4), (I3.gI.boundR (t := t) rfl l3 l4).trans d773.le⟩
    rcases le_total t (x 5) with l5|l5
    · exact ⟨d777.le.trans (I4.gI.boundL (t := t) rfl l4 l5), (I4.gI.boundR (t := t) rfl l4 l5).trans d778.le⟩
    rcases le_total t (x 6) with l6|l6
    · exact ⟨d781.le.trans (I5.gI.boundL (t := t) rfl l5 l6), (I5.gI.boundR (t := t) rfl l5 l6).trans d782⟩
    rcases le_total t (x 7) with l7|l7
    · exact ⟨d785.le.trans (I6.gI.boundL (t := t) rfl l6 l7), (I6.gI.boundR (t := t) rfl l6 l7).trans d786.le⟩
    rcases le_total t (x 8) with l8|l8
    · exact ⟨d788.le.trans (I7.gI.boundL (t := t) rfl l7 l8), (I7.gI.boundR (t := t) rfl l7 l8).trans d789.le⟩
    rcases le_total t (x 9) with l9|l9
    · exact ⟨d793.le.trans (I8.gI.boundL (t := t) rfl l8 l9), (I8.gI.boundR (t := t) rfl l8 l9).trans d799⟩
    rcases le_total t (x 10) with l10|l10
    · exact ⟨d804.le.trans (I9.gI.boundL (t := t) rfl l9 l10), (I9.gI.boundR (t := t) rfl l9 l10).trans d809⟩
    rcases le_total t (x 11) with l11|l11
    · exact ⟨d810.le.trans (I10.gI.boundL (t := t) rfl l10 l11), (I10.gI.boundR (t := t) rfl l10 l11).trans d814⟩
    exact ⟨d815.trans (Ia1.gI.boundL (t := t) rfl l11 ht.2), (Ia1.gI.boundR (t := t) rfl l11 ht.2).trans d816.le⟩
  · exact fun t ht => (Ia2.fI.boundR (t := t) rfl ht.1 ht.2).trans d817
  · exact fun t ht => lt_of_le_of_lt (I6.gI.boundR (t := t) rfl ht.1 ht.2) (d824.trans_le (I6.fI.boundL (t := t) rfl ht.1 ht.2))
  · exact fun t ht => d834.trans (I2.fI.boundL (t := t) rfl ht.1 ht.2)
  · exact fun t ht => (I2.fI.boundR (t := t) rfl ht.1 ht.2).trans_lt d844
  · exact fun t ht => d850.trans (I4.fI.boundL (t := t) rfl ht.1 ht.2)
  · exact fun t ht => (I4.gI.boundR (t := t) rfl ht.1 ht.2).trans d106.le
  · exact fun t ht => d100.le.trans (I8.fI.boundL (t := t) rfl ht.1 ht.2)
  · exact fun t ht => (I8.fI.boundR (t := t) rfl ht.1 ht.2).trans d118
  · exact fun t ht => (I9.fI.boundR (t := t) rfl ht.1 ht.2).trans d851.le

end ElevenCrossing.Coincidence
