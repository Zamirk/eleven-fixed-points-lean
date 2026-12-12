import Turning
import Zones

/-!
Interval order certificate. A and B stand for 10 and 11.
The names f, F refer to the minimum and maximum of the first map
on a gap. Similarly g, G refer to the second map, and h, H to
their composition. The suffix is the index of the left endpoint.
The exterior intervals [h7, x 1] and [x 11, H4] use a0 and a1.
-/

namespace ElevenCrossing

open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/-- Order certificate for 7658BA94123. -/
theorem symmetric17 {f g x} (c : Config f g x) (thin : Thin f g x)
    (ef1 : f (x 1) = x 7) (eg1 : g (x 1) = x 9)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 5) (eg3 : g (x 3) = x 11)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 11) (eg5 : g (x 5) = x 3)
    (ef6 : f (x 6) = x 10) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 1)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 1) (eg9 : g (x 9) = x 7)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 6)
    (ef11 : f (x 11) = x 3) (eg11 : g (x 11) = x 5) : Turn f g x ∧ (Turn (reflMap g) (reflMap f) (reflPts x) → Outcome f g x ∧ ∃ u v, TransientBounds f g x v ∧ ZoneBounds f g x u v) := by
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d1 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d1.le
  have uh7 : h7 ∈ J := inJ ux7 ux8 (c.mf.comp c.mg) I7.hI.low
  have ux1 : x 1 ∈ J := c.unit 1 (by decide) (by decide)
  have d2 : f7 ≤ x 4 := I7.fI.boundL ef8 d1.le (le_refl (x 8))
  have d3 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d4 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d5 : x 4 < x 6 := lt_of_lt_of_le d3 d4.le
  have d6 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d7 : x 4 < x 7 := lt_of_lt_of_le d5 d6.le
  have d8 : f7 < x 7 := lt_of_le_of_lt d2 d7
  have d9 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d10 : x 7 < x 9 := lt_of_lt_of_le d1 d9.le
  have d11 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d1.le
  have d12 : x 7 < F7 := lt_of_lt_of_le d10 d11
  have d13 : h7 ≤ x 1 := I7.gf.boundL eg7 d8.le d12.le
  obtain ⟨fa0, Fa0, ga0, Ga0, ha0, Ha0, Ia0⟩ := c.frame uh7 ux1 d13
  obtain ⟨pt160, hp160, ep160⟩ := Ia0.fg.high
  have ux11 : x 11 ∈ J := c.unit 11 (by decide) (by decide)
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d3.le
  have uH4 : H4 ∈ J := inJ ux4 ux5 (c.mf.comp c.mg) I4.hI.high
  have d14 : g4 ≤ x 3 := I4.gI.boundL eg5 d3.le (le_refl (x 5))
  have d15 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d16 : x 3 < x 5 := lt_of_lt_of_le d15 d3.le
  have d17 : g4 < x 5 := lt_of_le_of_lt d14 d16
  have d18 : x 5 < x 7 := lt_of_lt_of_le d4 d6.le
  have d19 : x 5 < x 8 := lt_of_lt_of_le d18 d1.le
  have d20 : x 8 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d3.le
  have d21 : x 5 < G4 := lt_of_lt_of_le d19 d20
  have d22 : x 11 ≤ H4 := I4.fg.boundR ef5 d17.le d21.le
  obtain ⟨fa1, Fa1, ga1, Ga1, ha1, Ha1, Ia1⟩ := c.frame ux11 uH4 d22
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  obtain ⟨f3, F3, g3, G3, h3, H3, I3⟩ := c.frame ux3 ux4 d15.le
  obtain ⟨pt69, hp69, ep69⟩ := I3.fg.low
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d9.le
  obtain ⟨pt66, hp66, ep66⟩ := I3.gI.high
  have d23 : f8 ≤ x 1 := I8.fI.boundL ef9 d9.le (le_refl (x 9))
  have d24 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d25 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d26 : x 1 < x 3 := lt_of_lt_of_le d24 d25.le
  have d27 : x 1 < pt66 := lt_of_lt_of_le d26 hp66.1
  have d28 : f8 < pt66 := lt_of_le_of_lt d23 d27
  have d29 : x 4 ≤ F8 := I8.fI.boundR ef8 (le_refl (x 8)) d9.le
  have d30 : pt66 ≤ F8 := le_trans hp66.2 d29
  have d31 : G3 ≤ H8 := I8.gf.boundR ep66 d28.le d30
  have d32 : pt69 ≤ H8 := le_trans hp69.2 d31
  obtain ⟨pt120, hp120, ep120⟩ := I8.fg.high
  have d33 : x 4 ≤ G8 := I8.gI.boundR eg8 (le_refl (x 8)) d9.le
  have d34 : x 3 < G8 := lt_of_lt_of_le d15 d33
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d35 : x 8 ≤ h8 := I8.hI.up s8
  have d36 : x 5 < h8 := lt_of_lt_of_le d19 d35
  have d37 : x 3 < g8 := I8.fg.escapeLL ef3 d34.le d36
  have d38 : g4 < g8 := lt_of_le_of_lt d14 d37
  have d39 : g4 < pt120 := lt_of_lt_of_le d38 hp120.1
  have d40 : g8 ≤ x 4 := I8.gI.boundL eg8 (le_refl (x 8)) d9.le
  have d41 : x 4 < x 8 := lt_of_lt_of_le d7 d1.le
  have d42 : g8 < x 8 := lt_of_le_of_lt d40 d41
  have d43 : x 4 < h8 := lt_of_lt_of_le d41 d35
  have d44 : G8 < x 8 := I8.fg.escapeRL ef8 d42.le d43
  have d45 : G8 < G4 := lt_of_lt_of_le d44 d20
  have d46 : pt120 < G4 := lt_of_le_of_lt hp120.2 d45
  have d47 : H8 ≤ H4 := I4.fg.boundR ep120 d39.le d46.le
  have d48 : pt69 ≤ H4 := le_trans d32 d47
  obtain ⟨pt111, hp111, ep111⟩ := I7.gf.low
  have d49 : f3 ≤ x 5 := I3.fI.boundL ef3 (le_refl (x 3)) d15.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d50 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt103, hp103, ep103⟩ := I7.fI.low
  have d51 : x 3 < x 6 := lt_of_lt_of_le d16 d4.le
  have d52 : x 3 < x 7 := lt_of_lt_of_le d51 d6.le
  have d53 : x 3 < pt103 := lt_of_lt_of_le d52 hp103.1
  have d54 : g4 < pt103 := lt_of_le_of_lt d14 d53
  have d55 : pt103 ≤ G4 := le_trans hp103.2 d20
  have d56 : h4 ≤ f7 := I4.fg.boundL ep103 d54.le d55
  have d57 : x 4 ≤ f7 := le_trans d50 d56
  have d58 : x 4 ≤ pt111 := le_trans d57 hp111.1
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d59 : x 4 < pt105 := lt_of_lt_of_le d7 hp105.1
  have d60 : f7 < pt105 := lt_of_le_of_lt d2 d59
  have d61 : pt105 < x 9 := lt_of_le_of_lt hp105.2 d9
  have d62 : pt105 < F7 := lt_of_lt_of_le d61 d11
  have d63 : h7 ≤ g7 := I7.gf.boundL ep105 d60.le d62.le
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d64 : h7 ≤ pt109 := le_trans d63 hp109.1
  have d65 : g7 ≤ x 1 := I7.gI.boundL eg7 (le_refl (x 7)) d1.le
  have d66 : x 1 < x 4 := lt_of_lt_of_le d26 d15.le
  have d67 : x 1 < x 5 := lt_of_lt_of_le d66 d3.le
  have d68 : g7 < x 5 := lt_of_le_of_lt d65 d67
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d69 : H7 ≤ x 8 := I7.hI.down s7
  have d70 : H7 < x 9 := lt_of_le_of_lt d69 d9
  have d71 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d72 : H7 < x 10 := lt_of_lt_of_le d70 d71.le
  have d73 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d74 : H7 < x 11 := lt_of_lt_of_le d72 d73.le
  have d75 : G7 < x 5 := I7.fg.escapeRR ef5 d68.le d74
  have d76 : G7 < G4 := lt_of_lt_of_le d75 d21.le
  have d77 : pt109 < G4 := lt_of_le_of_lt hp109.2 d76
  have d78 : x 1 < h4 := lt_of_lt_of_le d66 d50
  have d79 : h7 < h4 := lt_of_le_of_lt d13 d78
  have d80 : pt109 < g4 := I4.fg.escapeLL ep109 d77.le d79
  have d81 : h7 < g4 := lt_of_le_of_lt d64 d80
  have d82 : x 5 < pt111 := I4.gI.escapeRL ep111 d58 d81
  have d83 : f3 < pt111 := lt_of_le_of_lt d49 d82
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have d84 : f7 < x 5 := lt_of_le_of_lt d2 d3
  have d85 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d3.le
  have d86 : x 5 < F4 := lt_of_lt_of_le d19 d85
  have d87 : x 3 < h4 := lt_of_lt_of_le d15 d50
  have d88 : x 5 < f4 := I4.gf.escapeLL eg5 d86.le d87
  have d89 : f7 < f4 := lt_of_lt_of_le d84 d88.le
  have d90 : f7 < pt82 := lt_of_lt_of_le d89 hp82.1
  have d91 : g4 < x 7 := lt_of_le_of_lt d14 d52
  have d92 : x 7 < G4 := lt_of_lt_of_le d1 d20
  have d93 : x 9 ≤ H4 := I4.fg.boundR ef7 d91.le d92.le
  have d94 : H7 < H4 := lt_of_lt_of_le d70 d93
  have d95 : F7 < pt82 := I7.gf.escapeRR ep82 d90.le d94
  have d96 : F7 < F4 := lt_of_lt_of_le d95 hp82.2
  have d97 : pt111 < F4 := lt_of_le_of_lt hp111.2 d96
  have d98 : pt111 < f4 := I4.gf.escapeLL ep111 d97.le d79
  have d99 : f4 ≤ x 8 := I4.fI.boundL ef4 (le_refl (x 4)) d3.le
  have d100 : x 8 ≤ F3 := I3.fI.boundR ef4 d15.le (le_refl (x 4))
  have d101 : f4 ≤ F3 := le_trans d99 d100
  have d102 : pt111 < F3 := lt_of_lt_of_le d98 d101
  have d103 : h3 ≤ h7 := I3.gf.boundL ep111 d83.le d102.le
  obtain ⟨pt156, hp156, ep156⟩ := Ia0.gI.high
  have d104 : h3 ≤ pt156 := le_trans d103 hp156.1
  have d105 : pt156 < x 3 := lt_of_le_of_lt hp156.2 d26
  have d106 : x 3 ≤ Fa1 := Ia1.fI.boundR ef11 (le_refl (x 11)) d22
  have d107 : pt156 < Fa1 := lt_of_lt_of_le d105 d106
  have sa1 : ∀ t ∈ Icc (x 11) H4, (f ∘ g) t ≤ t := fun t ht => c.right t ⟨ht.1, ht.2.trans uH4.2⟩
  obtain ⟨pt166, hp166, ep166⟩ := Ia1.gI.high
  have d108 : x 5 < x 9 := lt_of_lt_of_le d19 d9.le
  have d109 : x 5 < x 10 := lt_of_lt_of_le d108 d71.le
  have d110 : x 5 < x 11 := lt_of_lt_of_le d109 d73.le
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d25.le
  obtain ⟨pt106, hp106, ep106⟩ := I7.gI.high
  have d111 : x 5 < pt106 := lt_of_lt_of_le d18 hp106.1
  have d112 : f3 < pt106 := lt_of_le_of_lt d49 d111
  have d113 : pt106 ≤ F3 := le_trans hp106.2 d100
  have d114 : G7 ≤ H3 := I3.gf.boundR ep106 d112.le d113
  have s3 : ∀ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ t := c.sg 3 (by decide) (by decide)
  have d115 : H3 ≤ x 4 := I3.hI.down s3
  have d116 : G7 ≤ x 4 := le_trans d114 d115
  have d117 : pt109 ≤ x 4 := le_trans hp109.2 d116
  have d118 : x 5 ≤ F3 := I3.fI.boundR ef3 (le_refl (x 3)) d15.le
  have d119 : x 1 < F3 := lt_of_lt_of_le d67 d118
  have d120 : H3 < x 5 := lt_of_le_of_lt d115 d3
  have d121 : H3 < x 6 := lt_of_lt_of_le d120 d4.le
  have d122 : H3 < x 7 := lt_of_lt_of_le d121 d6.le
  have d123 : H3 < x 8 := lt_of_lt_of_le d122 d1.le
  have d124 : H3 < x 9 := lt_of_lt_of_le d123 d9.le
  have d125 : x 1 < f3 := I3.gf.escapeLR eg1 d119.le d124
  have d126 : h7 < f3 := lt_of_le_of_lt d13 d125
  have d127 : pt109 < x 3 := I3.fI.escapeLL ep109 d117 d126
  have d128 : h7 < x 3 := lt_of_le_of_lt d13 d26
  have d129 : x 5 ≤ F2 := I2.fI.boundR ef3 d25.le (le_refl (x 3))
  have d130 : x 3 < F2 := lt_of_lt_of_le d16 d129
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d71.le
  obtain ⟨pt60, hp60, ep60⟩ := I2.fg.high
  have d131 : g9 ≤ x 6 := I9.gI.boundL eg10 d71.le (le_refl (x 10))
  have d132 : x 6 < x 8 := lt_of_lt_of_le d6 d1.le
  have d133 : x 6 < x 9 := lt_of_lt_of_le d132 d9.le
  have d134 : g9 < x 9 := lt_of_le_of_lt d131 d133
  have d135 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d25.le
  have d136 : x 9 < G2 := lt_of_lt_of_le d71 d135
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d137 : x 2 ≤ h2 := I2.hI.up s2
  have d138 : x 1 < h2 := lt_of_lt_of_le d24 d137
  have d139 : x 9 < g2 := I2.fg.escapeLL ef9 d136.le d138
  have d140 : g9 < g2 := lt_of_lt_of_le d134 d139.le
  have d141 : g9 < pt60 := lt_of_lt_of_le d140 hp60.1
  obtain ⟨pt56, hp56, ep56⟩ := I2.gI.high
  have d142 : x 1 < pt56 := lt_of_lt_of_le d24 hp56.1
  have d143 : f8 < pt56 := lt_of_le_of_lt d23 d142
  have d144 : pt56 < x 4 := lt_of_le_of_lt hp56.2 d15
  have d145 : pt56 < F8 := lt_of_lt_of_le d144 d29
  have d146 : G2 ≤ H8 := I8.gf.boundR ep56 d143.le d145.le
  have d147 : pt60 ≤ H8 := le_trans hp60.2 d146
  have d148 : pt60 ≤ H4 := le_trans d147 d47
  obtain ⟨pt73, hp73, ep73⟩ := I4.fI.low
  have d149 : g8 ≤ pt73 := le_trans d40 hp73.1
  have d150 : pt73 < x 6 := lt_of_le_of_lt hp73.2 d4
  have d151 : pt73 < x 7 := lt_of_lt_of_le d150 d6.le
  have d152 : x 7 ≤ G8 := I8.gI.boundR eg9 d9.le (le_refl (x 9))
  have d153 : pt73 < G8 := lt_of_lt_of_le d151 d152
  have d154 : h8 ≤ f4 := I8.fg.boundL ep73 d149 d153.le
  have d155 : h8 ≤ pt82 := le_trans d154 hp82.1
  have d156 : x 8 ≤ pt82 := le_trans d35 d155
  have d157 : g4 < x 4 := lt_of_le_of_lt d14 d15
  have d158 : x 4 < G4 := lt_of_lt_of_le d41 d20
  have d159 : x 8 ≤ H4 := I4.fg.boundR ef4 d157.le d158.le
  have d160 : G8 < H4 := lt_of_lt_of_le d44 d159
  have d161 : x 9 < pt82 := I8.gI.escapeRR ep82 d156 d160
  obtain ⟨f10, F10, g10, G10, h10, H10, I10⟩ := c.frame ux10 ux11 d73.le
  obtain ⟨pt74, hp74, ep74⟩ := I4.fI.high
  have d162 : x 3 < pt74 := lt_of_lt_of_le d15 hp74.1
  have d163 : g4 < pt74 := lt_of_le_of_lt d14 d162
  have d164 : pt74 < x 6 := lt_of_le_of_lt hp74.2 d4
  have d165 : pt74 < x 7 := lt_of_lt_of_le d164 d6.le
  have d166 : pt74 < x 8 := lt_of_lt_of_le d165 d1.le
  have d167 : pt74 < G4 := lt_of_lt_of_le d166 d20
  have d168 : F4 ≤ H4 := I4.fg.boundR ep74 d163.le d167.le
  have d169 : pt82 ≤ H4 := le_trans hp82.2 d168
  have d172 : g10 ≤ x 5 := I10.gI.boundL eg11 d73.le (le_refl (x 11))
  have d173 : g10 < x 7 := lt_of_le_of_lt d172 d18
  have s10 : ∀ t ∈ Icc (x 10) (x 11), t ≤ (f ∘ g) t := c.sg 10 (by decide) (by decide)
  have d174 : x 10 ≤ h10 := I10.hI.up s10
  have d175 : x 9 < h10 := lt_of_lt_of_le d71 d174
  have d176 : G10 < x 7 := I10.fg.escapeRL ef7 d173.le d175
  have d177 : f4 < x 9 := lt_of_le_of_lt d99 d9
  have d178 : x 9 < x 11 := lt_of_lt_of_le d71 d73.le
  have d179 : x 11 ≤ F4 := I4.fI.boundR ef5 d3.le (le_refl (x 5))
  have d180 : x 9 < F4 := lt_of_lt_of_le d178 d179
  have d181 : x 7 ≤ H4 := I4.gf.boundR eg9 d177.le d180.le
  have d182 : G10 < H4 := lt_of_lt_of_le d176 d181
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d187 : H9 ≤ x 10 := I9.hI.down s9
  have d188 : H9 < x 11 := lt_of_le_of_lt d187 d73
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d6.le
  have d193 : x 2 ≤ G6 := I6.gI.boundR eg6 (le_refl (x 6)) d6.le
  obtain ⟨pt100, hp100, ep100⟩ := I6.fg.high
  have d194 : g6 ≤ x 1 := I6.gI.boundL eg7 d6.le (le_refl (x 7))
  have d195 : g6 < x 3 := lt_of_le_of_lt d194 d26
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d196 : x 6 ≤ h6 := I6.hI.up s6
  have d197 : x 5 < h6 := lt_of_lt_of_le d4 d196
  have d198 : G6 < x 3 := I6.fg.escapeRL ef3 d195.le d197
  have d199 : x 4 ≤ G7 := I7.gI.boundR eg8 d1.le (le_refl (x 8))
  have d200 : x 3 < G7 := lt_of_lt_of_le d15 d199
  have d201 : G6 < G7 := lt_of_lt_of_le d198 d200.le
  have d202 : pt100 < G7 := lt_of_le_of_lt hp100.2 d201
  have d203 : f6 ≤ x 9 := I6.fI.boundL ef7 d6.le (le_refl (x 7))
  have d204 : f6 < pt82 := lt_of_le_of_lt d203 d161
  have d205 : x 10 ≤ F6 := I6.fI.boundR ef6 (le_refl (x 6)) d6.le
  have d212 : x 1 < x 6 := lt_of_lt_of_le d67 d4.le
  have d213 : x 1 < h6 := lt_of_lt_of_le d212 d196
  have d214 : h7 < h6 := lt_of_le_of_lt d13 d213
  have d218 : x 11 ≤ Ga1 := by
    apply le_of_not_gt
    intro opp
    have d170 : Ga1 < H4 := lt_of_lt_of_le opp d22
    have d171 : pt82 < x 11 := Ia1.gI.escapeLR ep82 d169 d170
    have d183 : pt82 < x 10 := I10.gI.escapeLR ep82 d171.le d182
    have d184 : H4 ≤ G9 := I9.gI.boundR ep82 d161.le d183.le
    have d185 : pt60 ≤ G9 := le_trans d148 d184
    have d186 : H2 ≤ H9 := I9.fg.boundR ep60 d141.le d185
    have d189 : H2 < x 11 := lt_of_le_of_lt d186 d188
    have d190 : x 3 < f2 := I2.gf.escapeLR eg3 d130.le d189
    have d191 : h7 < f2 := lt_of_lt_of_le d128 d190.le
    have d192 : pt109 < x 2 := I2.fI.escapeLL ep109 d127.le d191
    have d206 : pt82 < F6 := lt_of_lt_of_le d183 d205
    have d207 : H4 ≤ H6 := I6.gf.boundR ep82 d204.le d206.le
    have d208 : H7 < H6 := lt_of_lt_of_le d94 d207
    have d209 : pt100 < g7 := I7.fg.escapeLR ep100 d202.le d208
    have d210 : g6 < g7 := lt_of_le_of_lt hp100.1 d209
    have d211 : g6 < pt109 := lt_of_lt_of_le d210 hp109.1
    have d215 : G6 < pt109 := I6.fg.escapeRL ep109 d211.le d214
    have d216 : x 2 < pt109 := lt_of_le_of_lt d193 d215
    have d217 : pt109 < pt109 := lt_of_lt_of_le d192 d216.le
    exact (lt_irrefl _) d217
  have d219 : x 5 < Ga1 := lt_of_lt_of_le d110 d218
  have d220 : x 11 < pt166 := (Band.point eg11).escapeRR ep166 hp166.1 d219
  have d221 : x 11 < H4 := lt_of_lt_of_le d220 hp166.2
  obtain ⟨pt65, hp65, ep65⟩ := I3.gI.low
  have d227 : x 1 < pt65 := lt_of_lt_of_le d26 hp65.1
  have d228 : f8 < pt65 := lt_of_le_of_lt d23 d227
  have d229 : pt65 ≤ F8 := le_trans hp65.2 d29
  have d230 : h8 ≤ g3 := I8.gf.boundL ep65 d228.le d229
  have d231 : h8 ≤ pt69 := le_trans d230 hp69.1
  have d232 : x 8 ≤ pt69 := le_trans d35 d231
  have d233 : x 1 < F8 := lt_of_lt_of_le d66 d29
  have d234 : pt156 < F8 := lt_of_le_of_lt hp156.2 d233
  have d239 : x 2 ≤ F9 := I9.fI.boundR ef10 d71.le (le_refl (x 10))
  have d240 : x 1 < F9 := lt_of_lt_of_le d24 d239
  have d241 : pt156 < F9 := lt_of_le_of_lt hp156.2 d240
  have d242 : H9 < H4 := lt_of_lt_of_le d188 d22
  have d247 : f3 < x 7 := lt_of_le_of_lt d49 d18
  have d248 : x 7 < F3 := lt_of_lt_of_le d1 d100
  have d249 : h3 ≤ x 1 := I3.gf.boundL eg7 d247.le d248.le
  have d250 : x 2 ≤ F10 := I10.fI.boundR ef10 (le_refl (x 10)) d73.le
  have d251 : x 1 < F10 := lt_of_lt_of_le d24 d250
  have d252 : x 1 < f10 := I10.gf.escapeLL eg1 d251.le d175
  have d253 : h3 < f10 := lt_of_le_of_lt d249 d252
  have d256 : Ga0 ≤ H4 := by
    apply le_of_not_gt
    intro opp
    have d222 : Ha1 < H4 := Ia1.hI.strictDown sa1 (thin _ uH4 (Or.inr d221))
    have d223 : Ha1 < Ga0 := lt_of_lt_of_le d222 opp.le
    have d224 : pt156 < fa1 := Ia1.gf.escapeLR ep156 d107.le d223
    have d225 : h3 < fa1 := lt_of_le_of_lt d104 d224
    have d226 : pt69 < x 11 := Ia1.fI.escapeLL ep69 d48 d225
    have d235 : H8 < Ga0 := lt_of_le_of_lt d47 opp
    have d236 : pt156 < f8 := I8.gf.escapeLR ep156 d234.le d235
    have d237 : h3 < f8 := lt_of_le_of_lt d104 d236
    have d238 : x 9 < pt69 := I8.fI.escapeRL ep69 d232 d237
    have d243 : H9 < Ga0 := lt_of_lt_of_le d242 opp.le
    have d244 : pt156 < f9 := I9.gf.escapeLR ep156 d241.le d243
    have d245 : h3 < f9 := lt_of_le_of_lt d104 d244
    have d246 : x 10 < pt69 := I9.fI.escapeRL ep69 d238.le d245
    have d254 : x 11 < pt69 := I10.fI.escapeRL ep69 d246.le d253
    have d255 : pt69 < pt69 := lt_of_lt_of_le d226 d254.le
    exact (lt_irrefl _) d255
  obtain ⟨pt126, hp126, ep126⟩ := I9.gI.high
  have d257 : f6 ≤ pt126 := le_trans d203 hp126.1
  have d258 : pt126 ≤ F6 := le_trans hp126.2 d205
  have d259 : G9 ≤ H6 := I6.gf.boundR ep126 d257 d258
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d4.le
  obtain ⟨pt91, hp91, ep91⟩ := I5.gf.low
  have d260 : x 10 ≤ F5 := I5.fI.boundR ef6 d4.le (le_refl (x 6))
  have d261 : x 9 < F5 := lt_of_lt_of_le d71 d260
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d262 : H5 ≤ x 6 := I5.hI.down s5
  have d263 : H5 < x 7 := lt_of_le_of_lt d262 d6
  have d264 : x 9 < f5 := I5.gf.escapeLR eg9 d261.le d263
  have d265 : f4 < f5 := lt_of_lt_of_le d177 d264.le
  have d266 : f4 < pt91 := lt_of_lt_of_le d265 hp91.1
  have d267 : f5 ≤ x 10 := I5.fI.boundL ef6 d4.le (le_refl (x 6))
  have d268 : f5 < x 11 := lt_of_le_of_lt d267 d73
  have d269 : f5 < pt166 := lt_of_lt_of_le d268 hp166.1
  have d270 : H5 < x 8 := lt_of_lt_of_le d263 d1.le
  have d271 : H5 < x 9 := lt_of_lt_of_le d270 d9.le
  have d272 : H5 < x 10 := lt_of_lt_of_le d271 d71.le
  have d273 : H5 < x 11 := lt_of_lt_of_le d272 d73.le
  have d274 : H5 < Ga1 := lt_of_lt_of_le d273 d218
  have d275 : F5 < pt166 := I5.gf.escapeRR ep166 d269.le d274
  have d276 : pt91 < pt166 := lt_of_le_of_lt hp91.2 d275
  have d277 : pt91 < H4 := lt_of_lt_of_le d276 hp166.2
  obtain ⟨pt80, hp80, ep80⟩ := I4.fg.high
  have d278 : pt109 < pt80 := lt_of_lt_of_le d80 hp80.1
  have d279 : g7 < pt80 := lt_of_le_of_lt hp109.1 d278
  have d280 : G7 < pt80 := I7.fg.escapeRR ep80 d279.le d94
  have d281 : x 4 < pt80 := lt_of_le_of_lt d199 d280
  obtain ⟨pt76, hp76, ep76⟩ := I4.gI.high
  have d282 : f7 ≤ pt76 := le_trans d2 hp76.1
  have d283 : pt76 < x 6 := lt_of_le_of_lt hp76.2 d4
  have d284 : pt76 < x 7 := lt_of_lt_of_le d283 d6.le
  have d285 : pt76 < x 8 := lt_of_lt_of_le d284 d1.le
  have d286 : pt76 < x 9 := lt_of_lt_of_le d285 d9.le
  have d287 : pt76 < F7 := lt_of_lt_of_le d286 d11
  have d288 : G4 ≤ H7 := I7.gf.boundR ep76 d282 d287.le
  have d289 : pt80 ≤ H7 := le_trans hp80.2 d288
  have d290 : pt80 ≤ x 8 := le_trans d289 d69
  have d291 : F7 < H4 := lt_of_lt_of_le d95 d169
  have d292 : pt80 < x 7 := I7.fI.escapeLR ep80 d290 d291
  have d293 : f6 < x 11 := lt_of_le_of_lt d203 d178
  have d294 : F6 < x 11 := I6.gf.escapeRL eg11 d293.le d197
  have d295 : F6 < H4 := lt_of_lt_of_le d294 d22
  have d296 : pt80 < x 6 := I6.fI.escapeLR ep80 d292.le d295
  have d297 : F5 < H4 := lt_of_lt_of_le d275 hp166.2
  have d298 : pt80 < x 5 := I5.fI.escapeLR ep80 d296.le d297
  have d299 : H4 ≤ F4 := I4.fI.boundR ep80 d281.le d298.le
  have d300 : pt91 < F4 := lt_of_lt_of_le d277 d299
  have d301 : h4 ≤ h5 := I4.gf.boundL ep91 d266.le d300.le
  have d302 : h7 < h5 := lt_of_lt_of_le d79 d301
  obtain ⟨pt53, hp53, ep53⟩ := I2.fI.low
  have d303 : g5 ≤ x 2 := I5.gI.boundL eg6 d4.le (le_refl (x 6))
  have d304 : g5 ≤ pt53 := le_trans d303 hp53.1
  have d305 : x 3 ≤ G5 := I5.gI.boundR eg5 (le_refl (x 5)) d4.le
  have d306 : pt53 ≤ G5 := le_trans hp53.2 d305
  have d307 : h5 ≤ f2 := I5.fg.boundL ep53 d304 d306
  have d308 : h7 < f2 := lt_of_lt_of_le d302 d307
  have d309 : pt109 < x 2 := I2.fI.escapeLL ep109 d127.le d308
  have d310 : pt109 < G6 := lt_of_lt_of_le d309 d193
  have d311 : pt109 < g6 := I6.fg.escapeLL ep109 d310.le d214
  have d312 : pt109 < pt100 := lt_of_lt_of_le d311 hp100.1
  have d313 : g7 < pt100 := lt_of_le_of_lt hp109.1 d312
  have d314 : H6 ≤ H7 := I7.fg.boundR ep100 d313.le d202.le
  have d315 : G9 ≤ H7 := le_trans d259 d314
  have d316 : G9 < H4 := lt_of_le_of_lt d315 d94
  have d317 : x 10 < pt82 := I9.gI.escapeRR ep82 d161.le d316
  have d318 : x 11 < pt82 := I10.gI.escapeRR ep82 d317.le d182
  have d319 : H4 ≤ Ga1 := Ia1.gI.boundR ep82 d318.le d169
  have d320 : Ga0 ≤ Ga1 := le_trans d256 d319
  have d321 : pt160 ≤ Ga1 := le_trans hp160.2 d320
  have d322 : Ha1 < H4 := Ia1.hI.strictDown sa1 (thin _ uH4 (Or.inr d221))
  have d323 : g8 ≤ G7 := le_trans d40 d199
  have d324 : g8 < pt80 := lt_of_le_of_lt d323 d280
  have d325 : pt80 < G8 := lt_of_lt_of_le d292 d152
  have d326 : H4 ≤ H8 := I8.fg.boundR ep80 d324.le d325.le
  obtain ⟨pt122, hp122, ep122⟩ := I8.gf.high
  obtain ⟨f1, F1, g1, G1, h1, H1, I1⟩ := c.frame ux1 ux2 d24.le
  have d327 : x 6 ≤ F1 := I1.fI.boundR ef2 d24.le (le_refl (x 2))
  have d328 : x 1 < F1 := lt_of_lt_of_le d212 d327
  have s1 : ∀ t ∈ Icc (x 1) (x 2), (f ∘ g) t ≤ t := c.sg 1 (by decide) (by decide)
  have d329 : H1 ≤ x 2 := I1.hI.down s1
  have d330 : H1 < x 3 := lt_of_le_of_lt d329 d25
  have d331 : H1 < x 4 := lt_of_lt_of_le d330 d15.le
  have d332 : H1 < x 5 := lt_of_lt_of_le d331 d3.le
  have d333 : H1 < x 6 := lt_of_lt_of_le d332 d4.le
  have d334 : H1 < x 7 := lt_of_lt_of_le d333 d6.le
  have d335 : H1 < x 8 := lt_of_lt_of_le d334 d1.le
  have d336 : H1 < x 9 := lt_of_lt_of_le d335 d9.le
  have d337 : x 1 < f1 := I1.gf.escapeLR eg1 d328.le d336
  have d338 : h7 < f1 := lt_of_le_of_lt d13 d337
  have d339 : pt109 < x 1 := I1.fI.escapeLL ep109 d309.le d338
  have d340 : fa0 ≤ h7 := Ia0.fI.boundL ep109 d64 d339.le
  obtain ⟨pt71, hp71, ep71⟩ := I3.gf.low
  have d341 : x 4 < F3 := lt_of_lt_of_le d3 d118
  have d342 : x 4 < f3 := I3.gf.escapeLR eg4 d341.le d123
  have d343 : f7 < f3 := lt_of_le_of_lt d2 d342
  have d344 : f7 < pt71 := lt_of_lt_of_le d343 hp71.1
  have d345 : f3 < x 9 := lt_of_le_of_lt d49 d108
  have d346 : F3 < x 9 := I3.gf.escapeRR eg9 d345.le d122
  have d347 : F3 < F7 := lt_of_lt_of_le d346 d11
  have d348 : pt71 < F7 := lt_of_le_of_lt hp71.2 d347
  have d349 : h7 ≤ h3 := I7.gf.boundL ep71 d344.le d348.le
  obtain ⟨pt113, hp113, ep113⟩ := I8.fI.low
  have d350 : g3 ≤ x 8 := I3.gI.boundL eg4 d15.le (le_refl (x 4))
  have d351 : g3 ≤ pt113 := le_trans d350 hp113.1
  have d352 : pt113 < x 10 := lt_of_le_of_lt hp113.2 d71
  have d353 : pt113 < x 11 := lt_of_lt_of_le d352 d73.le
  have d354 : x 11 ≤ G3 := I3.gI.boundR eg3 (le_refl (x 3)) d15.le
  have d355 : pt113 < G3 := lt_of_lt_of_le d353 d354
  have d356 : h3 ≤ f8 := I3.fg.boundL ep113 d351 d355.le
  have d357 : h3 ≤ pt122 := le_trans d356 hp122.1
  have d358 : h7 ≤ pt122 := le_trans d349 d357
  have d359 : fa0 ≤ pt122 := le_trans d340 d358
  have d360 : x 1 < x 7 := lt_of_lt_of_le d212 d6.le
  have d361 : f8 < x 7 := lt_of_le_of_lt d23 d360
  have d362 : x 1 < x 8 := lt_of_lt_of_le d360 d1.le
  have d363 : x 1 < h8 := lt_of_lt_of_le d362 d35
  have d364 : F8 < x 7 := I8.gf.escapeRL eg7 d361.le d363
  have d365 : pt122 < x 7 := lt_of_le_of_lt hp122.2 d364
  have d366 : x 7 ≤ Fa0 := Ia0.fI.boundR ef1 d13 (le_refl (x 1))
  have d367 : pt122 < Fa0 := lt_of_lt_of_le d365 d366
  have d368 : H8 ≤ Ha0 := Ia0.gf.boundR ep122 d359 d367.le
  have d369 : H4 ≤ Ha0 := le_trans d326 d368
  have d370 : Ha1 < Ha0 := lt_of_lt_of_le d322 d369
  have d371 : pt160 < ga1 := Ia1.fg.escapeLR ep160 d321 d370
  have d372 : ga0 < ga1 := lt_of_le_of_lt hp160.1 d371
  have d373 : ga1 ≤ x 5 := Ia1.gI.boundL eg11 (le_refl (x 11)) d22
  have d374 : ga1 < x 8 := lt_of_le_of_lt d373 d19
  have d375 : ga0 < x 8 := lt_of_lt_of_le d372 d374.le
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, et⟩ := Ia0.gI.low
    obtain ⟨z, hz, ez⟩ := I7.hI.low
    exact ⟨t, ht.2, et.trans_lt d375, z, hz, ez.trans_le ht.1⟩
  intro other
  have d376 : x 8 ≤ G3 := I3.gI.boundR eg4 d15.le (le_refl (x 4))
  have d377 : x 5 < G3 := lt_of_lt_of_le d19 d376
  have d378 : H3 < x 10 := lt_of_lt_of_le d124 d71.le
  have d379 : H3 < x 11 := lt_of_lt_of_le d378 d73.le
  have d380 : x 5 < g3 := I3.fg.escapeLR ef5 d377.le d379
  have d381 : x 5 < pt69 := lt_of_lt_of_le d380 hp69.1
  have d382 : ga1 < pt69 := lt_of_le_of_lt d373 d381
  have d383 : pt69 ≤ Ga1 := le_trans d48 d319
  have d384 : ha1 ≤ h3 := Ia1.fg.boundL ep69 d382.le d383
  have d385 : ha1 ≤ h7 := le_trans d384 d103
  obtain ⟨pt155, hp155, ep155⟩ := Ia0.gI.low
  have d386 : h3 ≤ pt155 := le_trans d103 hp155.1
  have d387 : pt155 < F8 := lt_of_le_of_lt hp155.2 d233
  have d388 : ga1 < h8 := lt_of_le_of_lt d373 d36
  have d389 : ga0 < h8 := lt_of_lt_of_le d372 d388.le
  have d390 : pt155 < f8 := I8.gf.escapeLL ep155 d387.le d389
  have d391 : h3 < f8 := lt_of_le_of_lt d386 d390
  have d392 : x 9 < pt69 := I8.fI.escapeRL ep69 d232 d391
  have d393 : pt155 < pt122 := lt_of_lt_of_le d390 hp122.1
  have d394 : h3 < pt122 := lt_of_le_of_lt d386 d393
  obtain ⟨pt114, hp114, ep114⟩ := I8.fI.high
  have d395 : g3 ≤ pt114 := le_trans d350 hp114.1
  have d396 : pt114 < x 10 := lt_of_le_of_lt hp114.2 d71
  have d397 : pt114 < x 11 := lt_of_lt_of_le d396 d73.le
  have d398 : pt114 < G3 := lt_of_lt_of_le d397 d354
  have d399 : F8 ≤ H3 := I3.fg.boundR ep114 d395 d398.le
  have d400 : F8 ≤ x 4 := le_trans d399 d115
  have d401 : pt122 ≤ x 4 := le_trans hp122.2 d400
  have eh9 : (f ∘ g) (x 9) = x 9 := by rw [Function.comp_apply, eg9, ef7]
  have d402 : x 9 ≤ H8 := I8.hI.boundR eh9 d9.le (le_refl (x 9))
  have d403 : x 8 < H8 := lt_of_lt_of_le d9 d402
  have d404 : pt122 < x 4 := (Band.point eg4).escapeLR ep122 d401 d403
  have d405 : x 4 < Fa1 := Turn.right c other I4.hI Ia1.fI
  have d406 : pt122 < Fa1 := lt_of_lt_of_le d404 d405.le
  have d407 : Ha1 < H8 := lt_of_lt_of_le d322 d326
  have d408 : pt122 < fa1 := Ia1.gf.escapeLR ep122 d406.le d407
  have d409 : h3 < fa1 := lt_of_lt_of_le d394 d408.le
  have d410 : pt69 < x 11 := Ia1.fI.escapeLL ep69 d48 d409
  have d411 : pt69 < x 10 := I10.fI.escapeLL ep69 d410.le d253
  have d412 : f9 ≤ h3 := I9.fI.boundL ep69 d392.le d411.le
  have d413 : f9 < pt122 := lt_of_le_of_lt d412 d394
  have d414 : f8 < x 3 := lt_of_le_of_lt d23 d26
  have d415 : x 3 < F8 := lt_of_lt_of_le d15 d29
  have d416 : x 11 ≤ H8 := I8.gf.boundR eg3 d414.le d415.le
  have d417 : H9 < H8 := lt_of_lt_of_le d188 d416
  have d418 : F9 < pt122 := I9.gf.escapeRR ep122 d413.le d417
  have d419 : F9 < fa1 := lt_of_lt_of_le d418 d408.le
  have d420 : x 2 < fa1 := lt_of_le_of_lt d239 d419
  obtain ⟨pt164, hp164, ep164⟩ := Ia1.fI.high
  have d421 : g2 ≤ x 10 := I2.gI.boundL eg2 (le_refl (x 2)) d25.le
  have d422 : g2 < x 11 := lt_of_le_of_lt d421 d73
  have d423 : g2 < pt164 := lt_of_lt_of_le d422 hp164.1
  have d424 : pt164 ≤ H8 := le_trans hp164.2 d326
  have d425 : x 2 < pt122 := lt_of_le_of_lt d239 d418
  have d426 : fa1 ≤ x 3 := Ia1.fI.boundL ef11 (le_refl (x 11)) d22
  have d427 : pt122 < x 3 := lt_of_lt_of_le d408 d426
  have d428 : H8 ≤ G2 := I2.gI.boundR ep122 d425.le d427.le
  have d429 : pt164 ≤ G2 := le_trans d424 d428
  have d430 : Fa1 ≤ H2 := I2.fg.boundR ep164 d423.le d429
  obtain ⟨pt62, hp62, ep62⟩ := I2.gf.high
  have d431 : f7 ≤ h4 := le_trans d2 d50
  have d432 : f7 ≤ h5 := le_trans d431 d301
  have d433 : h5 ≤ pt62 := le_trans d307 hp62.1
  have d434 : f7 ≤ pt62 := le_trans d432 d433
  have d435 : f2 ≤ x 5 := I2.fI.boundL ef3 d25.le (le_refl (x 3))
  have d436 : f2 < x 7 := lt_of_le_of_lt d435 d18
  have d437 : F2 < x 7 := I2.gf.escapeRL eg7 d436.le d138
  have d438 : F2 < F7 := lt_of_lt_of_le d437 d12.le
  have d439 : pt62 < F7 := lt_of_le_of_lt hp62.2 d438
  have d440 : H2 ≤ H7 := I7.gf.boundR ep62 d434 d439.le
  have d441 : H2 ≤ x 8 := le_trans d440 d69
  have d442 : Fa1 ≤ x 8 := le_trans d430 d441
  have d443 : x 8 ≤ f4 := le_trans d35 d154
  have d444 : x 9 ≤ F6 := I6.fI.boundR ef7 d6.le (le_refl (x 7))
  have d445 : x 8 < F6 := lt_of_lt_of_le d9 d444
  have d446 : x 4 < h6 := lt_of_lt_of_le d5 d196
  have d447 : x 8 < f6 := I6.gf.escapeLL eg8 d445.le d446
  obtain ⟨pt94, hp94, ep94⟩ := I6.fI.high
  have d448 : x 3 < pt94 := lt_of_lt_of_le d51 hp94.1
  have d449 : g4 < pt94 := lt_of_le_of_lt d14 d448
  have d450 : pt94 < x 8 := lt_of_le_of_lt hp94.2 d1
  have d451 : pt94 < G4 := lt_of_lt_of_le d450 d20
  have d452 : F6 ≤ H4 := I4.fg.boundR ep94 d449.le d451.le
  have d453 : G9 ≤ x 8 := le_trans d315 d69
  have d454 : g10 < x 8 := lt_of_le_of_lt d172 d19
  have d455 : x 4 < x 9 := lt_of_lt_of_le d41 d9.le
  have d456 : x 4 < x 10 := lt_of_lt_of_le d455 d71.le
  have d457 : x 4 < h10 := lt_of_lt_of_le d456 d174
  have d458 : G10 < x 8 := I10.fg.escapeRL ef8 d454.le d457
  have d459 : x 8 < g2 := lt_of_lt_of_le d9 d139.le
  have d460 : x 8 ≤ g3 := le_trans d35 d230
  have d461 : f4 ≤ x 11 := I4.fI.boundL ef5 d3.le (le_refl (x 5))
  have d462 : ga1 < x 7 := lt_of_le_of_lt d373 d18
  have d463 : x 8 < x 10 := lt_of_lt_of_le d9 d71.le
  have d464 : x 8 < x 11 := lt_of_lt_of_le d463 d73.le
  have d465 : x 8 < Ga1 := lt_of_lt_of_le d464 d218
  have d466 : x 5 < F7 := lt_of_lt_of_le d108 d11
  obtain ⟨pt153, hp153, ep153⟩ := Ia0.fI.low
  have d467 : x 4 < pt71 := lt_of_lt_of_le d342 hp71.1
  have d468 : x 5 < pt105 := lt_of_lt_of_le d18 hp105.1
  have d469 : f3 < pt105 := lt_of_le_of_lt d49 d468
  have d470 : pt105 ≤ F3 := le_trans hp105.2 d100
  have d471 : h3 ≤ g7 := I3.gf.boundL ep105 d469.le d470
  have d472 : h3 ≤ pt109 := le_trans d471 hp109.1
  have d473 : h3 < g4 := lt_of_le_of_lt d472 d80
  have d474 : x 5 < pt71 := I4.gI.escapeRL ep71 d467.le d473
  have d475 : x 2 ≤ G5 := I5.gI.boundR eg6 d4.le (le_refl (x 6))
  have d476 : x 1 < G5 := lt_of_lt_of_le d24 d475
  have d477 : x 1 < g5 := I5.fg.escapeLR ef1 d476.le d263
  have d478 : h3 < g5 := lt_of_le_of_lt d249 d477
  have d479 : x 6 < pt71 := I5.gI.escapeRL ep71 d474.le d478
  have d480 : h3 < g6 := lt_of_le_of_lt d472 d311
  have d481 : x 7 < pt71 := I6.gI.escapeRL ep71 d479.le d480
  obtain ⟨pt64, hp64, ep64⟩ := I3.fI.high
  have d482 : x 1 < pt64 := lt_of_lt_of_le d26 hp64.1
  have d483 : g7 < pt64 := lt_of_le_of_lt d65 d482
  have d484 : pt64 ≤ G7 := le_trans hp64.2 d199
  have d485 : F3 ≤ H7 := I7.fg.boundR ep64 d483.le d484
  have d486 : pt71 ≤ H7 := le_trans hp71.2 d485
  have d487 : pt71 ≤ x 8 := le_trans d486 d69
  have d488 : g7 ≤ h3 := I7.gI.boundL ep71 d481.le d487
  have d489 : h3 ≤ pt153 := le_trans d103 hp153.1
  have d490 : g7 ≤ pt153 := le_trans d488 d489
  have d491 : x 1 < G7 := lt_of_lt_of_le d66 d199
  have d492 : pt153 < G7 := lt_of_le_of_lt hp153.2 d491
  have d493 : h7 ≤ fa0 := I7.fg.boundL ep153 d490 d492.le
  obtain ⟨pt154, hp154, ep154⟩ := Ia0.fI.high
  have d494 : h3 ≤ pt154 := le_trans d103 hp154.1
  have d495 : g7 ≤ pt154 := le_trans d488 d494
  have d496 : pt154 < G7 := lt_of_le_of_lt hp154.2 d491
  have d497 : Fa0 ≤ H7 := I7.fg.boundR ep154 d495 d496.le
  have d498 : Fa0 ≤ x 8 := le_trans d497 d69
  have d499 : F3 ≤ x 8 := le_trans d485 d69
  have d500 : x 4 ≤ h5 := le_trans d50 d301
  have d501 : x 4 ≤ f2 := le_trans d500 d307
  have d502 : F2 < x 8 := lt_of_lt_of_le d437 d1.le
  have d503 : x 4 < F1 := lt_of_lt_of_le d5 d327
  have d504 : x 4 < f1 := I1.gf.escapeLR eg4 d503.le d335
  have d505 : f1 ≤ x 6 := I1.fI.boundL ef2 d24.le (le_refl (x 2))
  have d506 : f1 < x 8 := lt_of_le_of_lt d505 d132
  have d507 : F1 < x 8 := I1.gf.escapeRR eg8 d506.le d331
  obtain ⟨pt104, hp104, ep104⟩ := I7.fI.high
  have d508 : x 3 < pt104 := lt_of_lt_of_le d52 hp104.1
  have d509 : g4 < pt104 := lt_of_le_of_lt d14 d508
  have d510 : pt104 ≤ G4 := le_trans hp104.2 d20
  have d511 : F7 ≤ H4 := I4.fg.boundR ep104 d509.le d510
  have d512 : x 5 < F6 := lt_of_lt_of_le d108 d444
  have d513 : x 3 < h6 := lt_of_lt_of_le d51 d196
  have d514 : x 5 < f6 := I6.gf.escapeLL eg5 d512.le d513
  have d515 : x 4 < f6 := lt_of_lt_of_le d3 d514.le
  have d516 : x 4 < F5 := lt_of_lt_of_le d456 d260
  have d517 : x 4 < f5 := I5.gf.escapeLR eg4 d516.le d270
  obtain ⟨pt84, hp84, ep84⟩ := I5.fI.high
  have d518 : x 3 < pt84 := lt_of_lt_of_le d16 hp84.1
  have d519 : g4 < pt84 := lt_of_le_of_lt d14 d518
  have d520 : pt84 < x 7 := lt_of_le_of_lt hp84.2 d6
  have d521 : pt84 < x 8 := lt_of_lt_of_le d520 d1.le
  have d522 : pt84 < G4 := lt_of_lt_of_le d521 d20
  have d523 : F5 ≤ H4 := I4.fg.boundR ep84 d519.le d522.le
  have d524 : x 4 < f4 := lt_of_lt_of_le d3 d88.le
  have d525 : h7 < f10 := lt_of_le_of_lt d13 d252
  have d526 : f10 ≤ x 2 := I10.fI.boundL ef10 (le_refl (x 10)) d73.le
  have d527 : x 2 < x 4 := lt_of_lt_of_le d25 d15.le
  have d528 : f10 < x 4 := lt_of_le_of_lt d526 d527
  have d529 : x 8 < h10 := lt_of_lt_of_le d463 d174
  have d530 : F10 < x 4 := I10.gf.escapeRL eg4 d528.le d529
  obtain ⟨pt51, hp51, ep51⟩ := I1.gf.low
  have d531 : f7 < f1 := lt_of_le_of_lt d2 d504
  have d532 : f7 < pt51 := lt_of_lt_of_le d531 hp51.1
  have d533 : x 8 < F7 := lt_of_lt_of_le d9 d11
  have d534 : F1 < F7 := lt_of_lt_of_le d507 d533.le
  have d535 : pt51 < F7 := lt_of_le_of_lt hp51.2 d534
  have d536 : h7 ≤ h1 := I7.gf.boundL ep51 d532.le d535.le
  obtain ⟨pt123, hp123, ep123⟩ := I9.fI.low
  have d537 : g1 ≤ x 9 := I1.gI.boundL eg1 (le_refl (x 1)) d24.le
  have d538 : g1 ≤ pt123 := le_trans d537 hp123.1
  have d539 : x 10 ≤ G1 := I1.gI.boundR eg2 d24.le (le_refl (x 2))
  have d540 : pt123 ≤ G1 := le_trans hp123.2 d539
  have d541 : h1 ≤ f9 := I1.fg.boundL ep123 d538 d540
  have d542 : h7 ≤ f9 := le_trans d536 d541
  have d543 : f9 ≤ x 1 := I9.fI.boundL ef9 (le_refl (x 9)) d71.le
  have d544 : f9 < x 3 := lt_of_le_of_lt d543 d26
  have d545 : F9 < x 3 := I9.gf.escapeRR eg3 d544.le d188
  have d546 : F9 < x 4 := lt_of_lt_of_le d545 d15.le
  have d547 : h7 ≤ f8 := le_trans d349 d356
  have d548 : x 1 < fa1 := lt_of_lt_of_le d240 d419.le
  obtain ⟨pt129, hp129, ep129⟩ := I9.fg.low
  have d549 : x 6 ≤ G9 := I9.gI.boundR eg10 d71.le (le_refl (x 10))
  have d550 : x 5 < G9 := lt_of_lt_of_le d4 d549
  have d551 : x 5 < g9 := I9.fg.escapeLR ef5 d550.le d188
  have d552 : g4 < g9 := lt_of_lt_of_le d17 d551.le
  have d553 : g4 < pt129 := lt_of_lt_of_le d552 hp129.1
  have d554 : pt129 ≤ H6 := le_trans hp129.2 d259
  have d555 : pt129 ≤ H7 := le_trans d554 d314
  have d556 : H7 ≤ G4 := le_trans d69 d20
  have d557 : pt129 ≤ G4 := le_trans d555 d556
  have d558 : h4 ≤ h9 := I4.fg.boundL ep129 d553.le d557
  have d559 : x 4 ≤ h9 := le_trans d50 d558
  have d560 : f9 ≤ pt155 := le_trans d412 d386
  have d561 : pt155 < F9 := lt_of_le_of_lt hp155.2 d240
  have d562 : h9 ≤ ga0 := I9.gf.boundL ep155 d560 d561.le
  have d563 : x 4 ≤ ga0 := le_trans d559 d562
  have d564 : f9 ≤ pt156 := le_trans d412 d104
  have d565 : Ga0 ≤ H9 := I9.gf.boundR ep156 d564 d241.le
  have d566 : Ga0 < x 11 := lt_of_le_of_lt d565 d188
  have d567 : G3 ≤ H4 := le_trans d31 d47
  have d568 : G2 ≤ H4 := le_trans d146 d47
  have d569 : x 9 ≤ G1 := I1.gI.boundR eg1 (le_refl (x 1)) d24.le
  have d570 : x 8 < G1 := lt_of_lt_of_le d9 d569
  have d571 : x 8 < g1 := I1.fg.escapeLR ef8 d570.le d331
  have d572 : g1 < x 11 := lt_of_le_of_lt d537 d178
  have d573 : G1 < x 11 := I1.fg.escapeRR ef11 d572.le d330
  have d574 : G1 < H4 := lt_of_lt_of_le d573 d22
  have d575 : G7 < x 8 := lt_of_lt_of_le d75 d19.le
  obtain ⟨pt95, hp95, ep95⟩ := I6.gI.low
  have d576 : x 4 < pt95 := lt_of_lt_of_le d5 hp95.1
  have d577 : f7 < pt95 := lt_of_le_of_lt d2 d576
  have d578 : pt95 < x 8 := lt_of_le_of_lt hp95.2 d1
  have d579 : pt95 < x 9 := lt_of_lt_of_le d578 d9.le
  have d580 : pt95 < F7 := lt_of_lt_of_le d579 d11
  have d581 : h7 ≤ g6 := I7.gf.boundL ep95 d577.le d580.le
  have d582 : g6 < x 8 := lt_of_le_of_lt d194 d362
  have d583 : G6 < x 8 := I6.fg.escapeRL ef8 d582.le d446
  obtain ⟨pt85, hp85, ep85⟩ := I5.gI.low
  have d584 : x 4 < pt85 := lt_of_lt_of_le d3 hp85.1
  have d585 : f7 < pt85 := lt_of_le_of_lt d2 d584
  have d586 : pt85 < x 7 := lt_of_le_of_lt hp85.2 d6
  have d587 : pt85 < x 8 := lt_of_lt_of_le d586 d1.le
  have d588 : pt85 < x 9 := lt_of_lt_of_le d587 d9.le
  have d589 : pt85 < F7 := lt_of_lt_of_le d588 d11
  have d590 : h7 ≤ g5 := I7.gf.boundL ep85 d585.le d589.le
  have d591 : g5 < x 4 := lt_of_le_of_lt d303 d527
  have d592 : G5 < x 4 := I5.fg.escapeRR ef4 d591.le d270
  have d593 : G5 < x 8 := lt_of_lt_of_le d592 d41.le
  obtain ⟨pt75, hp75, ep75⟩ := I4.gI.low
  have d594 : f7 ≤ pt75 := le_trans d2 hp75.1
  have d595 : pt75 < x 6 := lt_of_le_of_lt hp75.2 d4
  have d596 : pt75 < x 7 := lt_of_lt_of_le d595 d6.le
  have d597 : pt75 < x 8 := lt_of_lt_of_le d596 d1.le
  have d598 : pt75 < x 9 := lt_of_lt_of_le d597 d9.le
  have d599 : pt75 < F7 := lt_of_lt_of_le d598 d11
  have d600 : h7 ≤ g4 := I7.gf.boundL ep75 d594 d599.le
  have d601 : G4 ≤ x 8 := le_trans d288 d69
  have d602 : x 5 ≤ G10 := I10.gI.boundR eg11 d73.le (le_refl (x 11))
  have d603 : x 4 < G10 := lt_of_lt_of_le d3 d602
  have d604 : x 4 < g10 := I10.fg.escapeLL ef4 d603.le d529
  have d605 : x 4 < g9 := lt_of_lt_of_le d3 d551.le
  obtain ⟨pt115, hp115, ep115⟩ := I8.gI.low
  have d606 : f4 ≤ pt115 := le_trans d99 hp115.1
  have d607 : pt115 < x 10 := lt_of_le_of_lt hp115.2 d71
  have d608 : pt115 < x 11 := lt_of_lt_of_le d607 d73.le
  have d609 : pt115 < F4 := lt_of_lt_of_le d608 d179
  have d610 : h4 ≤ g8 := I4.gf.boundL ep115 d606 d609.le
  have d611 : x 4 ≤ g8 := le_trans d50 d610
  obtain ⟨pt165, hp165, ep165⟩ := Ia1.gI.low
  have d612 : f4 < x 11 := lt_of_le_of_lt d99 d464
  have d613 : f4 < pt165 := lt_of_lt_of_le d612 hp165.1
  have d614 : pt165 ≤ F4 := le_trans hp165.2 d299
  have d615 : h4 ≤ ga1 := I4.gf.boundL ep165 d613.le d614
  have d616 : x 4 ≤ ga1 := le_trans d50 d615
  have d617 : f4 < pt166 := lt_of_lt_of_le d612 hp166.1
  have d618 : pt166 ≤ F4 := le_trans hp166.2 d299
  have d619 : Ga1 ≤ H4 := I4.gf.boundR ep166 d617.le d618
  refine ⟨?_, h7, H4, ?bounds, ?zones⟩
  case zones =>
    exact ⟨⟨uh7.1, d13⟩, ⟨d22, uH4.2⟩,
      Ia0.fI.forwards d493 d498,
      mapsJoin (I1.fI.forwards d504.le d507.le) (mapsJoin (I2.fI.forwards d501 d502.le) (I3.fI.forwards d342.le d499)),
      mapsJoin (I4.fI.forwards d524.le d168) (mapsJoin (I5.fI.forwards d517.le d523) (mapsJoin (I6.fI.forwards d515.le d452) (I7.fI.forwards d57 d511))),
      mapsJoin (I8.fI.forwards d547 d400) (mapsJoin (I9.fI.forwards d542 d546.le) (I10.fI.forwards d525.le d530.le)),
      Ia1.fI.forwards d548.le d442,
      Ia0.gI.forwards d563 d566.le,
      mapsJoin (I1.gI.forwards d571.le d574.le) (mapsJoin (I2.gI.forwards d459.le d568) (I3.gI.forwards d460 d567)),
      mapsJoin (I4.gI.forwards d600 d601) (mapsJoin (I5.gI.forwards d590 d593.le) (mapsJoin (I6.gI.forwards d581 d583.le) (I7.gI.forwards d63 d575.le))),
      mapsJoin (I8.gI.forwards d611 d44.le) (mapsJoin (I9.gI.forwards d605.le d453) (I10.gI.forwards d604.le d458.le)),
      Ia1.gI.forwards d616 d619⟩
  case bounds =>
    refine ⟨d221, uH4.2, Ia1.fI.forwards d420.le d442, I4.fI.forwards d443 d168,
      I6.fI.forwards d447.le d452, ?_, ?_, I4.fI.covers d461 d299,
      Ia1.gI.covers d462.le d465.le, I7.fI.covers d2 d466.le, I4.gI.covers d157.le d21.le⟩
    · intro y hy
      rcases le_total y (x 9) with low | high
      · exact (I8.gI.boundR rfl hy.1 low).trans d44.le
      rcases le_total y (x 10) with lo | hi
      · exact (I9.gI.boundR rfl high lo).trans d453
      · exact (I10.gI.boundR rfl hi hy.2).trans d458.le
    · intro y hy
      rcases le_total y (x 3) with low | high
      · exact d459.le.trans (I2.gI.boundL rfl hy.1 low)
      · exact d460.trans (I3.gI.boundL rfl high hy.2)
  refine c.outcome (u := h7) (v := H4) ⟨uh7.1, d13⟩ ⟨d22, uH4.2⟩
    ?_ ?_ I4.hI.high I7.hI.low ?_ ?_
  · obtain ⟨t, ht, et⟩ := Ia0.hI.high
    exact ⟨t, ht, d369.trans_eq et.symm⟩
  · obtain ⟨t, ht, et⟩ := I3.hI.low
    exact ⟨t, ht, et.trans_le d103⟩
  · obtain ⟨t, ht, et⟩ := I8.hI.high
    exact ⟨t, ht, d326.trans_eq et.symm⟩
  · obtain ⟨t, ht, et⟩ := Ia1.hI.low
    exact ⟨t, ht, et.trans_le d385⟩

theorem bridge17 {f g x} (c : Config f g x) (thin : Thin f g x)
    (ef1 : f (x 1) = x 7) (eg1 : g (x 1) = x 9)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 5) (eg3 : g (x 3) = x 11)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 11) (eg5 : g (x 5) = x 3)
    (ef6 : f (x 6) = x 10) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 1)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 1) (eg9 : g (x 9) = x 7)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 6)
    (ef11 : f (x 11) = x 3) (eg11 : g (x 11) = x 5) :
    Outcome f g x ∧ ∃ u v, TransientBounds f g x v ∧ ZoneBounds f g x u v := by
  have mirror := symmetric17 c.swap.reflect ((thin.swap c).reflect c.swap)
    (mirrorStep (i := 1) (j := 7) (by decide) (by decide) (by decide) (by decide) eg11)
    (mirrorStep (i := 1) (j := 9) (by decide) (by decide) (by decide) (by decide) ef11)
    (mirrorStep (i := 2) (j := 6) (by decide) (by decide) (by decide) (by decide) eg10)
    (mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) ef10)
    (mirrorStep (i := 3) (j := 5) (by decide) (by decide) (by decide) (by decide) eg9)
    (mirrorStep (i := 3) (j := 11) (by decide) (by decide) (by decide) (by decide) ef9)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) eg8)
    (mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) ef8)
    (mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) eg7)
    (mirrorStep (i := 5) (j := 3) (by decide) (by decide) (by decide) (by decide) ef7)
    (mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) eg6)
    (mirrorStep (i := 6) (j := 2) (by decide) (by decide) (by decide) (by decide) ef6)
    (mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) eg5)
    (mirrorStep (i := 7) (j := 1) (by decide) (by decide) (by decide) (by decide) ef5)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) eg4)
    (mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) ef4)
    (mirrorStep (i := 9) (j := 1) (by decide) (by decide) (by decide) (by decide) eg3)
    (mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) ef3)
    (mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) eg2)
    (mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) ef2)
    (mirrorStep (i := 11) (j := 3) (by decide) (by decide) (by decide) (by decide) eg1)
    (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) ef1)
  exact (symmetric17 c thin
    ef1 eg1 ef2 eg2 ef3 eg3 ef4 eg4 ef5 eg5 ef6 eg6 ef7 eg7 ef8 eg8 ef9 eg9 ef10 eg10 ef11 eg11).2 mirror.1

end ElevenCrossing
