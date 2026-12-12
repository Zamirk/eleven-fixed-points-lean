import Joint

/-!
Interval comparison certificate for [3, 4, 7, 8, 11, 10, 9, 6, 5, 2, 1].
The interval proof format uses the attributed Band and Frame lemmas.
Each final step applies the simultaneous return lemma from Joint.lean.
-/
namespace ElevenCrossing.Joint
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem row2 {f g x} (c : Config f g x) (_thin : Thin f g x)
    (r : Realizes f g x [3, 4, 7, 8, 11, 10, 9, 6, 5, 2, 1]) :
    Repeat f g x 6 4 ∧
    Repeat f g x 4 7 ∧
    Repeat f g x 8 2 ∧
    Repeat f g x 2 9 := by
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
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d1 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d1.le
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have d2 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d2.le
  obtain ⟨pt91, hp91, ep91⟩ := I5.gf.low
  have d3 : f4 ≤ x 8 := I4.fI.boundL ef4 (le_refl (x 4)) d2.le
  have d4 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d5 : f4 < x 9 := lt_of_le_of_lt d3 d4
  have d6 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d7 : x 10 ≤ F5 := I5.fI.boundR ef6 d1.le (le_refl (x 6))
  have d8 : x 9 < F5 := lt_of_lt_of_le d6 d7
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d9 : H5 ≤ x 6 := I5.hI.down s5
  have d10 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d11 : H5 < x 7 := lt_of_le_of_lt d9 d10
  have d12 : x 9 < f5 := I5.gf.escapeLR eg9 d8.le d11
  have d13 : f4 < f5 := lt_of_lt_of_le d5 d12.le
  have d14 : f4 < pt91 := lt_of_lt_of_le d13 hp91.1
  have d15 : g5 ≤ x 8 := I5.gI.boundL eg6 d1.le (le_refl (x 6))
  have d16 : x 8 < x 10 := lt_of_lt_of_le d4 d6.le
  have d17 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d18 : x 8 < x 11 := lt_of_lt_of_le d16 d17.le
  have d19 : g5 < x 11 := lt_of_le_of_lt d15 d18
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d4.le
  have d20 : g8 ≤ x 4 := I8.gI.boundL eg8 (le_refl (x 8)) d4.le
  have d21 : g8 < x 5 := lt_of_le_of_lt d20 d2
  have d22 : x 5 < x 7 := lt_of_lt_of_le d1 d10.le
  have d23 : x 7 ≤ G8 := I8.gI.boundR eg9 d4.le (le_refl (x 9))
  have d24 : x 5 < G8 := lt_of_lt_of_le d22 d23
  have d25 : x 11 ≤ H8 := I8.fg.boundR ef5 d21.le d24.le
  obtain ⟨pt122, hp122, ep122⟩ := I8.gf.high
  have d26 : x 5 ≤ F8 := I8.fI.boundR ef9 d4.le (le_refl (x 9))
  have d27 : x 4 < F8 := lt_of_lt_of_le d2 d26
  have d28 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d29 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d30 : x 2 < x 4 := lt_of_lt_of_le d28 d29.le
  have d31 : x 2 < x 5 := lt_of_lt_of_le d30 d2.le
  have d32 : x 2 < x 6 := lt_of_lt_of_le d31 d1.le
  have d33 : x 2 < x 7 := lt_of_lt_of_le d32 d10.le
  have d34 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  have d35 : x 2 < x 8 := lt_of_lt_of_le d33 d34.le
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d36 : x 8 ≤ h8 := I8.hI.up s8
  have d37 : x 2 < h8 := lt_of_lt_of_le d35 d36
  have d38 : x 4 < f8 := I8.gf.escapeLL eg4 d27.le d37
  have d39 : x 4 < pt122 := lt_of_lt_of_le d38 hp122.1
  have d40 : g4 ≤ x 2 := I4.gI.boundL eg4 (le_refl (x 4)) d2.le
  have d41 : x 2 < x 9 := lt_of_lt_of_le d35 d4.le
  have d42 : x 2 < x 10 := lt_of_lt_of_le d41 d6.le
  have d43 : g4 < x 10 := lt_of_le_of_lt d40 d42
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d44 : x 4 ≤ h4 := I4.hI.up s4
  have d45 : x 2 < h4 := lt_of_lt_of_le d30 d44
  have d46 : G4 < x 10 := I4.fg.escapeRL ef10 d43.le d45
  have d47 : x 4 < x 6 := lt_of_lt_of_le d2 d1.le
  have d48 : g8 < x 6 := lt_of_le_of_lt d20 d47
  have d49 : x 6 < G8 := lt_of_lt_of_le d10 d23
  have d50 : x 10 ≤ H8 := I8.fg.boundR ef6 d48.le d49.le
  have d51 : G4 < H8 := lt_of_lt_of_le d46 d50
  have d52 : x 5 < pt122 := I4.gI.escapeRR ep122 d39.le d51
  obtain ⟨pt114, hp114, ep114⟩ := I8.fI.high
  have d53 : g5 ≤ pt114 := le_trans d15 hp114.1
  have d54 : x 9 ≤ G5 := I5.gI.boundR eg5 (le_refl (x 5)) d1.le
  have d55 : pt114 ≤ G5 := le_trans hp114.2 d54
  have d56 : F8 ≤ H5 := I5.fg.boundR ep114 d53 d55
  have d57 : F8 ≤ x 6 := le_trans d56 d9
  have d58 : pt122 ≤ x 6 := le_trans hp122.2 d57
  have d59 : H8 ≤ G5 := I5.gI.boundR ep122 d52.le d58
  have d60 : x 11 ≤ G5 := le_trans d25 d59
  have d61 : h5 ≤ x 1 := I5.fg.boundL ef11 d19.le d60
  have d62 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d63 : x 1 < x 3 := lt_of_lt_of_le d62 d28.le
  have d64 : x 1 < x 4 := lt_of_lt_of_le d63 d29.le
  have d65 : x 1 < h4 := lt_of_lt_of_le d64 d44
  have d66 : h5 < h4 := lt_of_le_of_lt d61 d65
  have d67 : F4 < pt91 := I4.gf.escapeRL ep91 d14.le d66
  have d68 : F4 < F5 := lt_of_lt_of_le d67 hp91.2
  have d69 : G4 < G5 := lt_of_lt_of_le d51 d59
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d34.le
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have d70 : f7 ≤ x 6 := I7.fI.boundL ef8 d34.le (le_refl (x 8))
  have d71 : f7 < x 7 := lt_of_le_of_lt d70 d10
  have d72 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d2.le
  have d73 : x 7 < F4 := lt_of_lt_of_le d34 d72
  have d74 : x 3 < h4 := lt_of_lt_of_le d29 d44
  have d75 : x 7 < f4 := I4.gf.escapeLL eg7 d73.le d74
  have d76 : f7 < f4 := lt_of_lt_of_le d71 d75.le
  have d77 : f7 < pt82 := lt_of_lt_of_le d76 hp82.1
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d78 : H7 ≤ x 8 := I7.hI.down s7
  have d79 : H7 < x 9 := lt_of_le_of_lt d78 d4
  have d80 : g4 < x 7 := lt_of_le_of_lt d40 d33
  have d81 : x 7 < x 9 := lt_of_lt_of_le d34 d4.le
  have d82 : x 9 ≤ G4 := I4.gI.boundR eg5 d2.le (le_refl (x 5))
  have d83 : x 7 < G4 := lt_of_lt_of_le d81 d82
  have d84 : x 9 ≤ H4 := I4.fg.boundR ef7 d80.le d83.le
  have d85 : H7 < H4 := lt_of_lt_of_le d79 d84
  have d86 : F7 < pt82 := I7.gf.escapeRR ep82 d77.le d85
  have d87 : F7 < F4 := lt_of_lt_of_le d86 hp82.2
  have d88 : g7 ≤ x 3 := I7.gI.boundL eg7 (le_refl (x 7)) d34.le
  have d89 : x 3 < x 5 := lt_of_lt_of_le d29 d2.le
  have d90 : g7 < x 5 := lt_of_le_of_lt d88 d89
  have d91 : H7 < x 10 := lt_of_lt_of_le d79 d6.le
  have d92 : H7 < x 11 := lt_of_lt_of_le d91 d17.le
  have d93 : G7 < x 5 := I7.fg.escapeRR ef5 d90.le d92
  have d94 : x 5 < x 8 := lt_of_lt_of_le d22 d34.le
  have d95 : x 5 < x 9 := lt_of_lt_of_le d94 d4.le
  have d96 : x 5 < G4 := lt_of_lt_of_le d95 d82
  have d97 : G7 < G4 := lt_of_lt_of_le d93 d96.le
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d28.le
  obtain ⟨f3, F3, g3, G3, h3, H3, I3⟩ := c.frame ux3 ux4 d29.le
  obtain ⟨pt71, hp71, ep71⟩ := I3.gf.low
  have d98 : f2 ≤ x 4 := I2.fI.boundL ef2 (le_refl (x 2)) d28.le
  have d99 : f2 < x 5 := lt_of_le_of_lt d98 d2
  have d100 : x 7 ≤ F3 := I3.fI.boundR ef3 (le_refl (x 3)) d29.le
  have d101 : x 5 < F3 := lt_of_lt_of_le d22 d100
  have s3 : ∀ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ t := c.sg 3 (by decide) (by decide)
  have d102 : H3 ≤ x 4 := I3.hI.down s3
  have d103 : H3 < x 5 := lt_of_le_of_lt d102 d2
  have d104 : H3 < x 6 := lt_of_lt_of_le d103 d1.le
  have d105 : H3 < x 7 := lt_of_lt_of_le d104 d10.le
  have d106 : H3 < x 8 := lt_of_lt_of_le d105 d34.le
  have d107 : H3 < x 9 := lt_of_lt_of_le d106 d4.le
  have d108 : x 5 < f3 := I3.gf.escapeLR eg5 d101.le d107
  have d109 : f2 < f3 := lt_of_lt_of_le d99 d108.le
  have d110 : f2 < pt71 := lt_of_lt_of_le d109 hp71.1
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d111 : f3 ≤ x 7 := I3.fI.boundL ef3 (le_refl (x 3)) d29.le
  have d112 : f3 ≤ pt105 := le_trans d111 hp105.1
  have d113 : x 8 ≤ F3 := I3.fI.boundR ef4 d29.le (le_refl (x 4))
  have d114 : pt105 ≤ F3 := le_trans hp105.2 d113
  have d115 : h3 ≤ g7 := I3.gf.boundL ep105 d112 d114
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d116 : h3 ≤ pt109 := le_trans d115 hp109.1
  have d117 : pt109 < G4 := lt_of_le_of_lt hp109.2 d97
  have d118 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d34.le
  have d119 : x 7 < F7 := lt_of_lt_of_le d81 d118
  have d120 : h7 ≤ x 3 := I7.gf.boundL eg7 d71.le d119.le
  have d121 : h7 < h4 := lt_of_le_of_lt d120 d74
  have d122 : pt109 < g4 := I4.fg.escapeLL ep109 d117.le d121
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d123 : x 2 ≤ h2 := I2.hI.up s2
  have d124 : g4 ≤ h2 := le_trans d40 d123
  have d125 : pt109 < h2 := lt_of_lt_of_le d122 d124
  have d126 : h3 < h2 := lt_of_le_of_lt d116 d125
  have d127 : F2 < pt71 := I2.gf.escapeRL ep71 d110.le d126
  have d128 : f3 < x 9 := lt_of_le_of_lt d111 d81
  have d129 : F3 < x 9 := I3.gf.escapeRR eg9 d128.le d105
  have d130 : F3 < F7 := lt_of_lt_of_le d129 d118
  have d131 : pt71 < F7 := lt_of_le_of_lt hp71.2 d130
  have d132 : F2 < F7 := lt_of_lt_of_le d127 d131.le
  have d133 : x 5 < x 10 := lt_of_lt_of_le d95 d6.le
  have d134 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d28.le
  have d135 : x 5 < G2 := lt_of_lt_of_le d133 d134
  have d136 : G7 < G2 := lt_of_lt_of_le d93 d135.le
  have d137 : pt109 < G2 := lt_of_le_of_lt hp109.2 d136
  have d138 : x 6 < pt105 := lt_of_lt_of_le d10 hp105.1
  have d139 : f7 < pt105 := lt_of_le_of_lt d70 d138
  have d140 : pt105 < x 9 := lt_of_le_of_lt hp105.2 d4
  have d141 : pt105 < F7 := lt_of_lt_of_le d140 d118
  have d142 : h7 ≤ g7 := I7.gf.boundL ep105 d139.le d141.le
  have d143 : h7 ≤ pt109 := le_trans d142 hp109.1
  have d144 : h7 < h2 := lt_of_le_of_lt d143 d125
  have d145 : pt109 < g2 := I2.fg.escapeLL ep109 d137.le d144
  have d146 : g7 < g2 := lt_of_le_of_lt hp109.1 d145
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d6.le
  obtain ⟨pt62, hp62, ep62⟩ := I2.gf.high
  have d147 : f9 ≤ x 2 := I9.fI.boundL ef10 d6.le (le_refl (x 10))
  have d148 : f9 < x 3 := lt_of_le_of_lt d147 d28
  have d149 : x 4 ≤ F2 := I2.fI.boundR ef2 (le_refl (x 2)) d28.le
  have d150 : x 3 < F2 := lt_of_lt_of_le d29 d149
  have d151 : x 1 < h2 := lt_of_lt_of_le d62 d123
  have d152 : x 3 < f2 := I2.gf.escapeLL eg3 d150.le d151
  have d153 : f9 < f2 := lt_of_lt_of_le d148 d152.le
  have d154 : f9 < pt62 := lt_of_lt_of_le d153 hp62.1
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d155 : H9 ≤ x 10 := I9.hI.down s9
  have d156 : H9 < x 11 := lt_of_le_of_lt d155 d17
  have d157 : g2 ≤ x 1 := I2.gI.boundL eg3 d28.le (le_refl (x 3))
  have d158 : x 1 < x 5 := lt_of_lt_of_le d64 d2.le
  have d159 : g2 < x 5 := lt_of_le_of_lt d157 d158
  have d160 : x 11 ≤ H2 := I2.fg.boundR ef5 d159.le d135.le
  have d161 : H9 < H2 := lt_of_lt_of_le d156 d160
  have d162 : F9 < pt62 := I9.gf.escapeRR ep62 d154.le d161
  have d163 : F9 < F2 := lt_of_lt_of_le d162 hp62.2
  have d164 : x 6 ≤ G9 := I9.gI.boundR eg10 d6.le (le_refl (x 10))
  have d165 : x 5 < G9 := lt_of_lt_of_le d1 d164
  have d166 : x 5 < g9 := I9.fg.escapeLR ef5 d165.le d156
  have d167 : g2 < g9 := lt_of_lt_of_le d159 d166.le
  refine ⟨?_,?_,?_,?_⟩
  · apply joint c (Icc_subset_Icc ux5.1 ux6.2) (Icc_subset_Icc ux4.1 ux5.2) (c.xs (show 4 < 5 by decide)).le ⟨(c.xs (show 5 < 6 by decide)).le, le_rfl⟩ _ (upper I5.fI I4.fI (d := x 6) ⟨(c.xs (show 5 < 6 by decide)).le, le_rfl⟩ d68.le) (upper I5.gI I4.gI (d := x 6) ⟨(c.xs (show 5 < 6 by decide)).le, le_rfl⟩ d69.le)
    · apply Or.inl
      simp only [level, side, if_true, ef6, ef5, ef4, eg6, eg5, eg4]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr (c.xs (show 8 < 10 by decide))), lt_min (sub_pos.mpr (c.xs (show 10 < 11 by decide))) (sub_pos.mpr (c.xs (show 8 < 9 by decide)))⟩
    · intro t ht hs
      rw [c.marks 6 (by decide) (by decide)] at hs
      have sign : f (g t) ≤ t := c.sg 5 (by decide) (by decide) t ht
      exact le_antisymm ht.2 (by rw [← hs]; exact sign)
  · apply joint c (Icc_subset_Icc ux4.1 ux5.2) (Icc_subset_Icc ux7.1 ux8.2) (c.xs (show 7 < 8 by decide)).le ⟨le_rfl, (c.xs (show 4 < 5 by decide)).le⟩ _ (upper I4.fI I7.fI (d := x 4) ⟨le_rfl, (c.xs (show 4 < 5 by decide)).le⟩ d87.le) (upper I4.gI I7.gI (d := x 4) ⟨le_rfl, (c.xs (show 4 < 5 by decide)).le⟩ d97.le)
    · apply Or.inr
      simp only [level, side, if_true, ef4, ef7, ef8, eg4, eg7, eg8]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr (c.xs (show 6 < 8 by decide))), lt_min (sub_pos.mpr (c.xs (show 8 < 9 by decide))) (sub_pos.mpr (c.xs (show 2 < 3 by decide)))⟩
    · intro t ht hs
      rw [c.marks 4 (by decide) (by decide)] at hs
      have sign : t ≤ f (g t) := c.sg 4 (by decide) (by decide) t ht
      exact le_antisymm (by rw [← hs]; exact sign) ht.1
  · apply joint c (Icc_subset_Icc ux7.1 ux8.2) (Icc_subset_Icc ux2.1 ux3.2) (c.xs (show 2 < 3 by decide)).le ⟨(c.xs (show 7 < 8 by decide)).le, le_rfl⟩ _ (upper I7.fI I2.fI (d := x 8) ⟨(c.xs (show 7 < 8 by decide)).le, le_rfl⟩ d132.le) (lower I7.gI I2.gI (d := x 8) ⟨(c.xs (show 7 < 8 by decide)).le, le_rfl⟩ d146.le)
    · apply Or.inl
      simp only [level, side, Bool.false_eq_true, if_false, if_true, ef8, ef3, ef2, eg8, eg3, eg2]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr (c.xs (show 4 < 6 by decide))), lt_min (sub_pos.mpr (c.xs (show 6 < 7 by decide))) (sub_pos.mpr (c.xs (show 1 < 4 by decide)))⟩
    · intro t ht hs
      rw [c.marks 8 (by decide) (by decide)] at hs
      have sign : f (g t) ≤ t := c.sg 7 (by decide) (by decide) t ht
      exact le_antisymm ht.2 (by rw [← hs]; exact sign)
  · apply joint c (Icc_subset_Icc ux2.1 ux3.2) (Icc_subset_Icc ux9.1 ux10.2) (c.xs (show 9 < 10 by decide)).le ⟨le_rfl, (c.xs (show 2 < 3 by decide)).le⟩ _ (upper I2.fI I9.fI (d := x 2) ⟨le_rfl, (c.xs (show 2 < 3 by decide)).le⟩ d163.le) (lower I2.gI I9.gI (d := x 2) ⟨le_rfl, (c.xs (show 2 < 3 by decide)).le⟩ d167.le)
    · apply Or.inr
      simp only [level, side, Bool.false_eq_true, if_false, if_true, ef2, ef9, ef10, eg2, eg9, eg10]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr (c.xs (show 2 < 4 by decide))), lt_min (sub_pos.mpr (c.xs (show 4 < 5 by decide))) (sub_pos.mpr (c.xs (show 7 < 10 by decide)))⟩
    · intro t ht hs
      rw [c.marks 2 (by decide) (by decide)] at hs
      have sign : t ≤ f (g t) := c.sg 2 (by decide) (by decide) t ht
      exact le_antisymm (by rw [← hs]; exact sign) ht.1

end ElevenCrossing.Joint
