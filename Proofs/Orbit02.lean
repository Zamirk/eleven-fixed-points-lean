import Turning
import ElevenFold
import Additional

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

/-- Order certificate for 3478BA96521. -/
theorem bridge2 {f g x} (c : Config f g x) (thin : Thin f g x)
    (ef1 : f (x 1) = x 3) (eg1 : g (x 1) = x 11)
    (ef2 : f (x 2) = x 4) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 7) (eg3 : g (x 3) = x 1)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 11) (eg5 : g (x 5) = x 9)
    (ef6 : f (x 6) = x 10) (eg6 : g (x 6) = x 8)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 3)
    (ef8 : f (x 8) = x 6) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 5) (eg9 : g (x 9) = x 7)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 6)
    (ef11 : f (x 11) = x 1) (eg11 : g (x 11) = x 5) : Outcome f g x ∧ Horseshoe (f ∘ g) 11 ∧ Growth (f ∘ g) := by
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d1 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d1.le
  have uh7 : h7 ∈ J := inJ ux7 ux8 (c.mf.comp c.mg) I7.hI.low
  have ux1 : x 1 ∈ J := c.unit 1 (by decide) (by decide)
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d2 : f7 ≤ x 6 := I7.fI.boundL ef8 d1.le (le_refl (x 8))
  have d3 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d4 : x 6 < pt105 := lt_of_lt_of_le d3 hp105.1
  have d5 : f7 < pt105 := lt_of_le_of_lt d2 d4
  have d6 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d7 : pt105 < x 9 := lt_of_le_of_lt hp105.2 d6
  have d8 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d1.le
  have d9 : pt105 < F7 := lt_of_lt_of_le d7 d8
  have d10 : h7 ≤ g7 := I7.gf.boundL ep105 d5.le d9.le
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d11 : h7 ≤ pt109 := le_trans d10 hp109.1
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  have d12 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  obtain ⟨f1, F1, g1, G1, h1, H1, I1⟩ := c.frame ux1 ux2 d12.le
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d13 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d13.le
  have d14 : g7 ≤ x 3 := I7.gI.boundL eg7 (le_refl (x 7)) d1.le
  have d15 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d16 : x 3 < x 5 := lt_of_lt_of_le d15 d13.le
  have d17 : g7 < x 5 := lt_of_le_of_lt d14 d16
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d18 : H7 ≤ x 8 := I7.hI.down s7
  have d19 : H7 < x 9 := lt_of_le_of_lt d18 d6
  have d20 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d21 : H7 < x 10 := lt_of_lt_of_le d19 d20.le
  have d22 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d23 : H7 < x 11 := lt_of_lt_of_le d21 d22.le
  have d24 : G7 < x 5 := I7.fg.escapeRR ef5 d17.le d23
  have d25 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d26 : x 5 < x 7 := lt_of_lt_of_le d25 d3.le
  have d27 : x 5 < x 8 := lt_of_lt_of_le d26 d1.le
  have d28 : x 5 < x 9 := lt_of_lt_of_le d27 d6.le
  have d29 : x 9 ≤ G4 := I4.gI.boundR eg5 d13.le (le_refl (x 5))
  have d30 : x 5 < G4 := lt_of_lt_of_le d28 d29
  have d31 : G7 < G4 := lt_of_lt_of_le d24 d30.le
  have d32 : pt109 < G4 := lt_of_le_of_lt hp109.2 d31
  have d33 : f7 < x 7 := lt_of_le_of_lt d2 d3
  have d34 : x 7 < x 9 := lt_of_lt_of_le d1 d6.le
  have d35 : x 7 < F7 := lt_of_lt_of_le d34 d8
  have d36 : h7 ≤ x 3 := I7.gf.boundL eg7 d33.le d35.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d37 : x 4 ≤ h4 := I4.hI.up s4
  have d38 : x 3 < h4 := lt_of_lt_of_le d15 d37
  have d39 : h7 < h4 := lt_of_le_of_lt d36 d38
  have d40 : pt109 < g4 := I4.fg.escapeLL ep109 d32.le d39
  have d41 : g4 ≤ x 2 := I4.gI.boundL eg4 (le_refl (x 4)) d13.le
  have d42 : pt109 < x 2 := lt_of_lt_of_le d40 d41
  have d43 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d44 : x 3 ≤ F1 := I1.fI.boundR ef1 (le_refl (x 1)) d12.le
  have d45 : x 2 < F1 := lt_of_lt_of_le d43 d44
  have s1 : ∀ t ∈ Icc (x 1) (x 2), (f ∘ g) t ≤ t := c.sg 1 (by decide) (by decide)
  have d46 : H1 ≤ x 2 := I1.hI.down s1
  have d47 : H1 < x 3 := lt_of_le_of_lt d46 d43
  have d48 : H1 < x 4 := lt_of_lt_of_le d47 d15.le
  have d49 : H1 < x 5 := lt_of_lt_of_le d48 d13.le
  have d50 : H1 < x 6 := lt_of_lt_of_le d49 d25.le
  have d51 : H1 < x 7 := lt_of_lt_of_le d50 d3.le
  have d52 : H1 < x 8 := lt_of_lt_of_le d51 d1.le
  have d53 : H1 < x 9 := lt_of_lt_of_le d52 d6.le
  have d54 : H1 < x 10 := lt_of_lt_of_le d53 d20.le
  have d55 : x 2 < f1 := I1.gf.escapeLR eg2 d45.le d54
  have d56 : g4 < f1 := lt_of_le_of_lt d41 d55
  have d57 : pt109 < f1 := lt_of_lt_of_le d40 d56.le
  have d58 : h7 < f1 := lt_of_le_of_lt d11 d57
  have d59 : pt109 < x 1 := I1.fI.escapeLL ep109 d42.le d58
  have d60 : h7 < x 1 := lt_of_le_of_lt d11 d59
  obtain ⟨fa0, Fa0, ga0, Ga0, ha0, Ha0, Ia0⟩ := c.frame uh7 ux1 d60.le
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  have ux11 : x 11 ∈ J := c.unit 11 (by decide) (by decide)
  obtain ⟨f10, F10, g10, G10, h10, H10, I10⟩ := c.frame ux10 ux11 d22.le
  obtain ⟨pt133, hp133, ep133⟩ := I10.fI.low
  obtain ⟨pt160, hp160, ep160⟩ := Ia0.fg.high
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d25.le
  obtain ⟨pt156, hp156, ep156⟩ := Ia0.gI.high
  have d61 : fa0 ≤ h7 := Ia0.fI.boundL ep109 d11 d59.le
  have d62 : fa0 ≤ pt156 := le_trans d61 hp156.1
  have d63 : x 1 < x 3 := lt_of_lt_of_le d12 d43.le
  have d64 : pt156 < x 3 := lt_of_le_of_lt hp156.2 d63
  have d65 : x 3 ≤ Fa0 := Ia0.fI.boundR ef1 d60.le (le_refl (x 1))
  have d66 : pt156 < Fa0 := lt_of_lt_of_le d64 d65
  have d67 : Ga0 ≤ Ha0 := Ia0.gf.boundR ep156 d62 d66.le
  have d68 : pt160 ≤ Ha0 := le_trans hp160.2 d67
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d6.le
  obtain ⟨pt80, hp80, ep80⟩ := I4.fg.high
  have d69 : g8 ≤ x 4 := I8.gI.boundL eg8 (le_refl (x 8)) d6.le
  have d70 : x 4 ≤ G7 := I7.gI.boundR eg8 d1.le (le_refl (x 8))
  have d71 : g8 ≤ G7 := le_trans d69 d70
  have d72 : pt109 < pt80 := lt_of_lt_of_le d40 hp80.1
  have d73 : g7 < pt80 := lt_of_le_of_lt hp109.1 d72
  have d74 : x 2 < x 4 := lt_of_lt_of_le d43 d15.le
  have d75 : x 2 < x 5 := lt_of_lt_of_le d74 d13.le
  have d76 : x 2 < x 6 := lt_of_lt_of_le d75 d25.le
  have d77 : x 2 < x 7 := lt_of_lt_of_le d76 d3.le
  have d78 : g4 < x 7 := lt_of_le_of_lt d41 d77
  have d79 : x 7 < G4 := lt_of_lt_of_le d34 d29
  have d80 : x 9 ≤ H4 := I4.fg.boundR ef7 d78.le d79.le
  have d81 : H7 < H4 := lt_of_lt_of_le d19 d80
  have d82 : G7 < pt80 := I7.fg.escapeRR ep80 d73.le d81
  have d83 : g8 < pt80 := lt_of_le_of_lt d71 d82
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d20.le
  have d84 : x 2 < x 8 := lt_of_lt_of_le d77 d1.le
  have d85 : x 2 < x 9 := lt_of_lt_of_le d84 d6.le
  have d86 : x 2 < x 10 := lt_of_lt_of_le d85 d20.le
  have d87 : g4 < x 10 := lt_of_le_of_lt d41 d86
  have d88 : x 2 < h4 := lt_of_lt_of_le d74 d37
  have d89 : G4 < x 10 := I4.fg.escapeRL ef10 d87.le d88
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d3.le
  have d90 : g6 ≤ x 3 := I6.gI.boundL eg7 d3.le (le_refl (x 7))
  have d91 : x 3 < x 6 := lt_of_lt_of_le d16 d25.le
  have d92 : g6 < x 6 := lt_of_le_of_lt d90 d91
  have d93 : x 6 < x 8 := lt_of_lt_of_le d3 d1.le
  have d94 : x 8 ≤ G6 := I6.gI.boundR eg6 (le_refl (x 6)) d3.le
  have d95 : x 6 < G6 := lt_of_lt_of_le d93 d94
  have d96 : x 10 ≤ H6 := I6.fg.boundR ef6 d92.le d95.le
  have d97 : G4 < H6 := lt_of_lt_of_le d89 d96
  have d98 : pt80 < H6 := lt_of_le_of_lt hp80.2 d97
  obtain ⟨pt102, hp102, ep102⟩ := I6.gf.high
  have d99 : x 9 ≤ F6 := I6.fI.boundR ef7 d3.le (le_refl (x 7))
  have d100 : x 8 < F6 := lt_of_lt_of_le d6 d99
  have d101 : x 4 < x 6 := lt_of_lt_of_le d13 d25.le
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d102 : x 6 ≤ h6 := I6.hI.up s6
  have d103 : x 4 < h6 := lt_of_lt_of_le d101 d102
  have d104 : x 8 < f6 := I6.gf.escapeLL eg8 d100.le d103
  have d105 : x 8 < pt102 := lt_of_lt_of_le d104 hp102.1
  have d106 : x 4 < x 7 := lt_of_lt_of_le d101 d3.le
  have d107 : x 4 < x 8 := lt_of_lt_of_le d106 d1.le
  have d108 : g8 < x 8 := lt_of_le_of_lt d69 d107
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d109 : x 8 ≤ h8 := I8.hI.up s8
  have d110 : x 6 < h8 := lt_of_lt_of_le d93 d109
  have d111 : G8 < x 8 := I8.fg.escapeRL ef8 d108.le d110
  have d112 : g6 < x 4 := lt_of_le_of_lt d90 d15
  have d113 : x 4 < G6 := lt_of_lt_of_le d107 d94
  have d114 : x 8 ≤ H6 := I6.fg.boundR ef4 d112.le d113.le
  have d115 : G8 < H6 := lt_of_lt_of_le d111 d114
  have d116 : x 9 < pt102 := I8.gI.escapeRR ep102 d105.le d115
  obtain ⟨pt94, hp94, ep94⟩ := I6.fI.high
  have d117 : g9 ≤ x 6 := I9.gI.boundL eg10 d20.le (le_refl (x 10))
  have d118 : g9 ≤ pt94 := le_trans d117 hp94.1
  have d119 : x 7 ≤ G9 := I9.gI.boundR eg9 (le_refl (x 9)) d20.le
  have d120 : pt94 ≤ G9 := le_trans hp94.2 d119
  have d121 : F6 ≤ H9 := I9.fg.boundR ep94 d118 d120
  have d122 : pt102 ≤ H9 := le_trans hp102.2 d121
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d123 : H9 ≤ x 10 := I9.hI.down s9
  have d124 : pt102 ≤ x 10 := le_trans d122 d123
  have d125 : H6 ≤ G9 := I9.gI.boundR ep102 d116.le d124
  have d126 : pt80 < G9 := lt_of_lt_of_le d98 d125
  have d127 : H9 < x 11 := lt_of_le_of_lt d123 d22
  have d128 : g4 < x 5 := lt_of_le_of_lt d41 d75
  have d129 : x 11 ≤ H4 := I4.fg.boundR ef5 d128.le d30.le
  have d130 : H9 < H4 := lt_of_lt_of_le d127 d129
  have d131 : pt80 < g9 := I9.fg.escapeLR ep80 d126.le d130
  have d132 : g9 < x 7 := lt_of_le_of_lt d117 d3
  have d133 : x 7 ≤ G8 := I8.gI.boundR eg9 d6.le (le_refl (x 9))
  have d134 : g9 < G8 := lt_of_lt_of_le d132 d133
  have d135 : pt80 < G8 := lt_of_lt_of_le d131 d134.le
  have d136 : H4 ≤ H8 := I8.fg.boundR ep80 d83.le d135.le
  obtain ⟨pt122, hp122, ep122⟩ := I8.gf.high
  have d137 : x 5 ≤ F8 := I8.fI.boundR ef9 d6.le (le_refl (x 9))
  have d138 : x 4 < F8 := lt_of_lt_of_le d13 d137
  have d139 : x 2 < h8 := lt_of_lt_of_le d84 d109
  have d140 : x 4 < f8 := I8.gf.escapeLL eg4 d138.le d139
  have d141 : x 4 < pt122 := lt_of_lt_of_le d140 hp122.1
  have d142 : g8 < x 6 := lt_of_le_of_lt d69 d101
  have d143 : x 6 < G8 := lt_of_lt_of_le d3 d133
  have d144 : x 10 ≤ H8 := I8.fg.boundR ef6 d142.le d143.le
  have d145 : G4 < H8 := lt_of_lt_of_le d89 d144
  have d146 : x 5 < pt122 := I4.gI.escapeRR ep122 d141.le d145
  obtain ⟨pt114, hp114, ep114⟩ := I8.fI.high
  have d147 : g5 ≤ x 8 := I5.gI.boundL eg6 d25.le (le_refl (x 6))
  have d148 : g5 ≤ pt114 := le_trans d147 hp114.1
  have d149 : x 9 ≤ G5 := I5.gI.boundR eg5 (le_refl (x 5)) d25.le
  have d150 : pt114 ≤ G5 := le_trans hp114.2 d149
  have d151 : F8 ≤ H5 := I5.fg.boundR ep114 d148 d150
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d152 : H5 ≤ x 6 := I5.hI.down s5
  have d153 : F8 ≤ x 6 := le_trans d151 d152
  have d154 : pt122 ≤ x 6 := le_trans hp122.2 d153
  have d155 : H8 ≤ G5 := I5.gI.boundR ep122 d146.le d154
  have d156 : H4 ≤ G5 := le_trans d136 d155
  have d159 : H5 < x 7 := lt_of_le_of_lt d152 d3
  have d160 : H5 < x 8 := lt_of_lt_of_le d159 d1.le
  have d161 : H5 < x 9 := lt_of_lt_of_le d160 d6.le
  have d162 : H5 < x 10 := lt_of_lt_of_le d161 d20.le
  have d163 : h7 < x 2 := lt_of_le_of_lt d11 d42
  have d164 : fa0 < x 2 := lt_of_le_of_lt d61 d163
  have d165 : x 2 < Fa0 := lt_of_lt_of_le d43 d65
  have d166 : x 10 ≤ Ha0 := Ia0.gf.boundR eg2 d164.le d165.le
  have d167 : H5 < Ha0 := lt_of_lt_of_le d162 d166
  have d169 : x 8 < x 10 := lt_of_lt_of_le d6 d20.le
  have d170 : x 8 < pt133 := lt_of_lt_of_le d169 hp133.1
  have d171 : g5 < pt133 := lt_of_le_of_lt d147 d170
  have d174 : x 11 ≤ Ga0 := Ia0.gI.boundR eg1 d60.le (le_refl (x 1))
  have d175 : pt133 ≤ Ga0 := le_trans hp133.2 d174
  obtain ⟨pt142, hp142, ep142⟩ := I10.gf.high
  obtain ⟨pt134, hp134, ep134⟩ := I10.fI.high
  have d177 : g1 ≤ x 10 := I1.gI.boundL eg2 d12.le (le_refl (x 2))
  have d178 : g1 ≤ pt134 := le_trans d177 hp134.1
  have d179 : x 11 ≤ G1 := I1.gI.boundR eg1 (le_refl (x 1)) d12.le
  have d180 : pt134 ≤ G1 := le_trans hp134.2 d179
  have d181 : F10 ≤ H1 := I1.fg.boundR ep134 d178 d180
  have d182 : F10 ≤ x 2 := le_trans d181 d46
  have d183 : pt142 ≤ x 2 := le_trans hp142.2 d182
  obtain ⟨pt46, hp46, ep46⟩ := I1.gI.high
  have d184 : pt109 < pt46 := lt_of_lt_of_le d59 hp46.1
  have d185 : h7 < pt46 := lt_of_le_of_lt d11 d184
  have d186 : fa0 < pt46 := lt_of_le_of_lt d61 d185
  have d187 : pt46 < x 3 := lt_of_le_of_lt hp46.2 d43
  have d188 : pt46 < Fa0 := lt_of_lt_of_le d187 d65
  have d189 : G1 ≤ Ha0 := Ia0.gf.boundR ep46 d186.le d188.le
  have d190 : x 4 < pt80 := lt_of_le_of_lt d70 d82
  obtain ⟨pt91, hp91, ep91⟩ := I5.gf.low
  have d191 : f4 ≤ x 8 := I4.fI.boundL ef4 (le_refl (x 4)) d13.le
  have d192 : f4 < x 9 := lt_of_le_of_lt d191 d6
  have d193 : x 10 ≤ F5 := I5.fI.boundR ef6 d25.le (le_refl (x 6))
  have d194 : x 9 < F5 := lt_of_lt_of_le d20 d193
  have d195 : x 9 < f5 := I5.gf.escapeLR eg9 d194.le d159
  have d196 : f4 < f5 := lt_of_lt_of_le d192 d195.le
  have d197 : f4 < pt91 := lt_of_lt_of_le d196 hp91.1
  have d198 : x 8 < x 11 := lt_of_lt_of_le d169 d22.le
  have d199 : g5 < x 11 := lt_of_le_of_lt d147 d198
  have d200 : g8 < x 5 := lt_of_le_of_lt d69 d13
  have d201 : x 5 < G8 := lt_of_lt_of_le d26 d133
  have d202 : x 11 ≤ H8 := I8.fg.boundR ef5 d200.le d201.le
  have d203 : x 11 ≤ G5 := le_trans d202 d155
  have d204 : h5 ≤ x 1 := I5.fg.boundL ef11 d199.le d203
  have d205 : x 1 < x 4 := lt_of_lt_of_le d63 d15.le
  have d206 : x 1 < h4 := lt_of_lt_of_le d205 d37
  have d207 : h5 < h4 := lt_of_le_of_lt d204 d206
  have d208 : F4 < pt91 := I4.gf.escapeRL ep91 d197.le d207
  obtain ⟨pt84, hp84, ep84⟩ := I5.fI.high
  have d209 : x 2 < pt84 := lt_of_lt_of_le d75 hp84.1
  have d210 : g4 < pt84 := lt_of_le_of_lt d41 d209
  have d211 : pt84 < x 7 := lt_of_le_of_lt hp84.2 d3
  have d212 : pt84 < x 8 := lt_of_lt_of_le d211 d1.le
  have d213 : pt84 < x 9 := lt_of_lt_of_le d212 d6.le
  have d214 : pt84 < G4 := lt_of_lt_of_le d213 d29
  have d215 : F5 ≤ H4 := I4.fg.boundR ep84 d210.le d214.le
  have d216 : pt91 ≤ H4 := le_trans hp91.2 d215
  have d217 : F4 < H4 := lt_of_lt_of_le d208 d216
  have d218 : x 5 < pt80 := I4.fI.escapeRR ep80 d190.le d217
  have d219 : pt80 < x 6 := lt_of_lt_of_le d131 d117
  have d220 : H4 ≤ F5 := I5.fI.boundR ep80 d218.le d219.le
  have d221 : g10 ≤ x 5 := I10.gI.boundL eg11 d22.le (le_refl (x 11))
  have d222 : g10 ≤ pt84 := le_trans d221 hp84.1
  have d223 : x 6 ≤ G10 := I10.gI.boundR eg10 (le_refl (x 10)) d22.le
  have d224 : pt84 ≤ G10 := le_trans hp84.2 d223
  have d225 : F5 ≤ H10 := I10.fg.boundR ep84 d222 d224
  have d226 : H4 ≤ H10 := le_trans d220 d225
  have sa0 : ∀ t ∈ Icc h7 (x 1), t ≤ (f ∘ g) t := fun t ht => c.left t ⟨uh7.1.trans ht.1, ht.2⟩
  have d232 : h7 < ha0 := Ia0.hI.strictUp sa0 (thin _ uh7 (Or.inl d60))
  have d236 : H4 ≤ Ha0 := by
    apply le_of_not_gt
    intro opp
    have d157 : Ha0 < G5 := lt_of_lt_of_le opp d156
    have d158 : pt160 < G5 := lt_of_le_of_lt d68 d157
    have d168 : pt160 < g5 := I5.fg.escapeLR ep160 d158.le d167
    have d172 : pt160 < pt133 := lt_of_lt_of_le d168 d171.le
    have d173 : ga0 < pt133 := lt_of_le_of_lt hp160.1 d172
    have d176 : ha0 ≤ f10 := Ia0.fg.boundL ep133 d173.le d175
    have d227 : Ha0 < H10 := lt_of_lt_of_le opp d226
    have d228 : G1 < H10 := lt_of_le_of_lt d189 d227
    have d229 : pt142 < x 1 := I1.gI.escapeLR ep142 d183 d228
    have d230 : Ga0 < H10 := lt_of_le_of_lt d67 d227
    have d231 : pt142 < h7 := Ia0.gI.escapeLR ep142 d229.le d230
    have d233 : pt142 < ha0 := lt_of_lt_of_le d231 d232.le
    have d234 : f10 < ha0 := lt_of_le_of_lt hp142.1 d233
    have d235 : ha0 < ha0 := lt_of_le_of_lt d176 d234
    exact (lt_irrefl _) d235
  have uH4 : H4 ∈ J := inJ ux4 ux5 (c.mf.comp c.mg) I4.hI.high
  obtain ⟨fa1, Fa1, ga1, Ga1, ha1, Ha1, Ia1⟩ := c.frame ux11 uH4 d129
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  obtain ⟨f3, F3, g3, G3, h3, H3, I3⟩ := c.frame ux3 ux4 d15.le
  obtain ⟨pt69, hp69, ep69⟩ := I3.fg.low
  have s10 : ∀ t ∈ Icc (x 10) (x 11), t ≤ (f ∘ g) t := c.sg 10 (by decide) (by decide)
  have d237 : x 10 ≤ h10 := I10.hI.up s10
  obtain ⟨pt83, hp83, ep83⟩ := I5.fI.low
  have d238 : g10 ≤ pt83 := le_trans d221 hp83.1
  have d239 : pt83 ≤ G10 := le_trans hp83.2 d223
  have d240 : h10 ≤ f5 := I10.fg.boundL ep83 d238 d239
  have d241 : h10 ≤ pt91 := le_trans d240 hp91.1
  have d242 : x 10 ≤ pt91 := le_trans d237 d241
  have d243 : x 1 < x 5 := lt_of_lt_of_le d205 d13.le
  have d244 : x 5 ≤ G10 := I10.gI.boundR eg11 d22.le (le_refl (x 11))
  have d245 : x 1 < G10 := lt_of_lt_of_le d243 d244
  have d246 : x 3 < x 7 := lt_of_lt_of_le d91 d3.le
  have d247 : x 3 < x 8 := lt_of_lt_of_le d246 d1.le
  have d248 : x 3 < x 9 := lt_of_lt_of_le d247 d6.le
  have d249 : x 3 < x 10 := lt_of_lt_of_le d248 d20.le
  have d250 : x 3 < h10 := lt_of_lt_of_le d249 d237
  have d251 : x 1 < g10 := I10.fg.escapeLL ef1 d245.le d250
  have d252 : h5 < g10 := lt_of_le_of_lt d204 d251
  have d253 : x 11 < pt91 := I10.gI.escapeRL ep91 d242 d252
  have d254 : ga1 ≤ h5 := Ia1.gI.boundL ep91 d253.le d216
  obtain ⟨pt49, hp49, ep49⟩ := I1.fg.low
  have d255 : x 10 ≤ G1 := I1.gI.boundR eg2 d12.le (le_refl (x 2))
  have d256 : x 8 < G1 := lt_of_lt_of_le d169 d255
  have d257 : x 8 < g1 := I1.fg.escapeLR ef8 d256.le d50
  have d258 : g5 < g1 := lt_of_le_of_lt d147 d257
  have d259 : g5 < pt49 := lt_of_lt_of_le d258 hp49.1
  have d260 : f10 ≤ x 1 := I10.fI.boundL ef11 d22.le (le_refl (x 11))
  have d261 : f10 ≤ pt46 := le_trans d260 hp46.1
  have d262 : x 2 ≤ F10 := I10.fI.boundR ef10 (le_refl (x 10)) d22.le
  have d263 : pt46 ≤ F10 := le_trans hp46.2 d262
  have d264 : G1 ≤ H10 := I10.gf.boundR ep46 d261 d263
  have d265 : pt49 ≤ H10 := le_trans hp49.2 d264
  obtain ⟨pt140, hp140, ep140⟩ := I10.fg.high
  have d266 : x 4 < G10 := lt_of_lt_of_le d13 d244
  have d267 : x 8 < h10 := lt_of_lt_of_le d169 d237
  have d268 : x 4 < g10 := I10.fg.escapeLL ef4 d266.le d267
  have d269 : g8 < g10 := lt_of_le_of_lt d69 d268
  have d270 : g8 < pt140 := lt_of_lt_of_le d269 hp140.1
  have d271 : g10 < x 7 := lt_of_le_of_lt d221 d26
  have d272 : x 9 < h10 := lt_of_lt_of_le d20 d237
  have d273 : G10 < x 7 := I10.fg.escapeRL ef7 d271.le d272
  have d274 : G10 < G8 := lt_of_lt_of_le d273 d133
  have d275 : pt140 < G8 := lt_of_le_of_lt hp140.2 d274
  have d276 : H10 ≤ H8 := I8.fg.boundR ep140 d270.le d275.le
  have d277 : H10 ≤ G5 := le_trans d276 d155
  have d278 : pt49 ≤ G5 := le_trans d265 d277
  have d279 : h5 ≤ h1 := I5.fg.boundL ep49 d259.le d278
  obtain ⟨pt65, hp65, ep65⟩ := I3.gI.low
  have d280 : f1 ≤ x 3 := I1.fI.boundL ef1 (le_refl (x 1)) d12.le
  have d281 : f1 ≤ pt65 := le_trans d280 hp65.1
  have d282 : x 4 ≤ F1 := I1.fI.boundR ef2 d12.le (le_refl (x 2))
  have d283 : pt65 ≤ F1 := le_trans hp65.2 d282
  have d284 : h1 ≤ g3 := I1.gf.boundL ep65 d281 d283
  have d285 : h1 ≤ pt69 := le_trans d284 hp69.1
  have d286 : h5 ≤ pt69 := le_trans d279 d285
  have d287 : ga1 ≤ pt69 := le_trans d254 d286
  have d288 : g3 ≤ x 1 := I3.gI.boundL eg3 (le_refl (x 3)) d15.le
  have d289 : g3 < x 5 := lt_of_le_of_lt d288 d243
  have s3 : ∀ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ t := c.sg 3 (by decide) (by decide)
  have d290 : H3 ≤ x 4 := I3.hI.down s3
  have d291 : H3 < x 5 := lt_of_le_of_lt d290 d13
  have d292 : H3 < x 6 := lt_of_lt_of_le d291 d25.le
  have d293 : H3 < x 7 := lt_of_lt_of_le d292 d3.le
  have d294 : H3 < x 8 := lt_of_lt_of_le d293 d1.le
  have d295 : H3 < x 9 := lt_of_lt_of_le d294 d6.le
  have d296 : H3 < x 10 := lt_of_lt_of_le d295 d20.le
  have d297 : H3 < x 11 := lt_of_lt_of_le d296 d22.le
  have d298 : G3 < x 5 := I3.fg.escapeRR ef5 d289.le d297
  have d299 : pt69 < x 5 := lt_of_le_of_lt hp69.2 d298
  have d300 : x 5 ≤ Ga1 := Ia1.gI.boundR eg11 (le_refl (x 11)) d129
  have d301 : pt69 < Ga1 := lt_of_lt_of_le d299 d300
  have d302 : ha1 ≤ h3 := Ia1.fg.boundL ep69 d287 d301.le
  obtain ⟨pt111, hp111, ep111⟩ := I7.gf.low
  have d303 : f3 ≤ x 7 := I3.fI.boundL ef3 (le_refl (x 3)) d15.le
  obtain ⟨pt103, hp103, ep103⟩ := I7.fI.low
  have d304 : x 3 < pt103 := lt_of_lt_of_le d246 hp103.1
  have d305 : g6 < pt103 := lt_of_le_of_lt d90 d304
  have d306 : pt103 ≤ G6 := le_trans hp103.2 d94
  have d307 : h6 ≤ f7 := I6.fg.boundL ep103 d305.le d306
  have d308 : x 6 ≤ f7 := le_trans d102 d307
  have d309 : x 6 ≤ pt111 := le_trans d308 hp111.1
  have d310 : x 5 < G6 := lt_of_lt_of_le d27 d94
  have d311 : G7 < G6 := lt_of_lt_of_le d24 d310.le
  have d312 : pt109 < G6 := lt_of_le_of_lt hp109.2 d311
  have d313 : x 3 < h6 := lt_of_lt_of_le d91 d102
  have d314 : h7 < h6 := lt_of_le_of_lt d36 d313
  have d315 : pt109 < g6 := I6.fg.escapeLL ep109 d312.le d314
  have d316 : h7 < g6 := lt_of_le_of_lt d11 d315
  have d317 : x 7 < pt111 := I6.gI.escapeRL ep111 d309 d316
  have d318 : f3 < pt111 := lt_of_le_of_lt d303 d317
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have d319 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d13.le
  have d320 : x 7 < F4 := lt_of_lt_of_le d1 d319
  have d321 : x 7 < f4 := I4.gf.escapeLL eg7 d320.le d38
  have d322 : f7 < f4 := lt_of_lt_of_le d33 d321.le
  have d323 : f7 < pt82 := lt_of_lt_of_le d322 hp82.1
  have d324 : F7 < pt82 := I7.gf.escapeRR ep82 d323.le d81
  have d325 : F7 < F4 := lt_of_lt_of_le d324 hp82.2
  have d326 : pt111 < F4 := lt_of_le_of_lt hp111.2 d325
  have d327 : pt111 < f4 := I4.gf.escapeLL ep111 d326.le d39
  have d328 : x 8 ≤ F3 := I3.fI.boundR ef4 d15.le (le_refl (x 4))
  have d329 : f4 ≤ F3 := le_trans d191 d328
  have d330 : pt111 < F3 := lt_of_lt_of_le d327 d329
  have d331 : h3 ≤ h7 := I3.gf.boundL ep111 d318.le d330.le
  have d332 : ha1 ≤ h7 := le_trans d302 d331
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d43.le
  have d333 : g2 ≤ x 1 := I2.gI.boundL eg3 d43.le (le_refl (x 3))
  have d334 : x 2 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d13.le
  have d335 : x 1 < G4 := lt_of_lt_of_le d12 d334
  have d336 : x 1 < g4 := I4.fg.escapeLL ef1 d335.le d38
  have d337 : g2 < g4 := lt_of_le_of_lt d333 d336
  have d338 : g2 < pt80 := lt_of_lt_of_le d337 hp80.1
  have d339 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d43.le
  have d340 : G4 < G2 := lt_of_lt_of_le d89 d339
  have d341 : pt80 < G2 := lt_of_le_of_lt hp80.2 d340
  have d342 : H4 ≤ H2 := I2.fg.boundR ep80 d338.le d341.le
  have d343 : g6 < G7 := lt_of_lt_of_le d112 d70
  have d344 : g6 < pt80 := lt_of_lt_of_le d343 d82.le
  have d345 : pt80 < H8 := lt_of_le_of_lt hp80.2 d145
  have d346 : pt80 < G5 := lt_of_lt_of_le d345 d155
  have d347 : g4 < x 3 := lt_of_le_of_lt d41 d43
  have d348 : x 3 < G4 := lt_of_lt_of_le d248 d29
  have d349 : x 7 ≤ H4 := I4.fg.boundR ef3 d347.le d348.le
  have d350 : H5 < H4 := lt_of_lt_of_le d159 d349
  have d351 : pt80 < g5 := I5.fg.escapeLR ep80 d346.le d350
  have d352 : g5 ≤ G6 := le_trans d147 d94
  have d353 : pt80 < G6 := lt_of_lt_of_le d351 d352
  have d354 : H4 ≤ H6 := I6.fg.boundR ep80 d344.le d353.le
  obtain ⟨pt51, hp51, ep51⟩ := I1.gf.low
  have d355 : f9 ≤ x 2 := I9.fI.boundL ef10 d20.le (le_refl (x 10))
  have d356 : f9 < f1 := lt_of_le_of_lt d355 d55
  have d357 : f9 < pt51 := lt_of_lt_of_le d356 hp51.1
  have d358 : f1 < x 5 := lt_of_le_of_lt d280 d16
  have d359 : F1 < x 5 := I1.gf.escapeRR eg5 d358.le d53
  have d360 : x 5 ≤ F9 := I9.fI.boundR ef9 (le_refl (x 9)) d20.le
  have d361 : F1 < F9 := lt_of_lt_of_le d359 d360
  have d362 : pt51 < F9 := lt_of_le_of_lt hp51.2 d361
  have d363 : h9 ≤ h1 := I9.gf.boundL ep51 d357.le d362.le
  have uh1 : h1 ∈ J := inJ ux1 ux2 (c.mf.comp c.mg) I1.hI.low
  obtain ⟨pt131, hp131, ep131⟩ := I9.gf.low
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d364 : x 2 ≤ h2 := I2.hI.up s2
  obtain ⟨pt123, hp123, ep123⟩ := I9.fI.low
  have d365 : x 1 < x 6 := lt_of_lt_of_le d243 d25.le
  have d366 : x 1 < x 7 := lt_of_lt_of_le d365 d3.le
  have d367 : x 1 < x 8 := lt_of_lt_of_le d366 d1.le
  have d368 : x 1 < x 9 := lt_of_lt_of_le d367 d6.le
  have d369 : x 1 < pt123 := lt_of_lt_of_le d368 hp123.1
  have d370 : g2 < pt123 := lt_of_le_of_lt d333 d369
  have d371 : pt123 ≤ G2 := le_trans hp123.2 d339
  have d372 : h2 ≤ f9 := I2.fg.boundL ep123 d370.le d371
  have d373 : x 2 ≤ f9 := le_trans d364 d372
  have d374 : x 2 ≤ pt131 := le_trans d373 hp131.1
  have d375 : x 2 < pt65 := lt_of_lt_of_le d43 hp65.1
  have d376 : f9 < pt65 := lt_of_le_of_lt d355 d375
  have d377 : pt65 < x 5 := lt_of_le_of_lt hp65.2 d13
  have d378 : pt65 < F9 := lt_of_lt_of_le d377 d360
  have d379 : h9 ≤ g3 := I9.gf.boundL ep65 d376.le d378.le
  have d380 : h9 ≤ pt69 := le_trans d379 hp69.1
  have d381 : g3 < x 3 := lt_of_le_of_lt d288 d63
  have d382 : G3 < x 3 := I3.fg.escapeRR ef3 d381.le d293
  have d383 : x 3 < G2 := lt_of_lt_of_le d249 d339
  have d384 : G3 < G2 := lt_of_lt_of_le d382 d383.le
  have d385 : pt69 < G2 := lt_of_le_of_lt hp69.2 d384
  have d386 : f3 ≤ pt105 := le_trans d303 hp105.1
  have d387 : pt105 ≤ F3 := le_trans hp105.2 d328
  have d388 : h3 ≤ g7 := I3.gf.boundL ep105 d386 d387
  have d389 : h3 ≤ pt109 := le_trans d388 hp109.1
  have d390 : g4 ≤ h2 := le_trans d41 d364
  have d391 : pt109 < h2 := lt_of_lt_of_le d40 d390
  have d392 : h3 < h2 := lt_of_le_of_lt d389 d391
  have d393 : pt69 < g2 := I2.fg.escapeLL ep69 d385.le d392
  have d394 : h9 < g2 := lt_of_le_of_lt d380 d393
  have d395 : x 3 < pt131 := I2.gI.escapeRL ep131 d374 d394
  obtain ⟨pt62, hp62, ep62⟩ := I2.gf.high
  have d396 : f9 < x 3 := lt_of_le_of_lt d355 d43
  have d397 : x 4 ≤ F2 := I2.fI.boundR ef2 (le_refl (x 2)) d43.le
  have d398 : x 3 < F2 := lt_of_lt_of_le d15 d397
  have d399 : x 1 < h2 := lt_of_lt_of_le d12 d364
  have d400 : x 3 < f2 := I2.gf.escapeLL eg3 d398.le d399
  have d401 : f9 < f2 := lt_of_lt_of_le d396 d400.le
  have d402 : f9 < pt62 := lt_of_lt_of_le d401 hp62.1
  have d403 : g2 < x 5 := lt_of_le_of_lt d333 d243
  have d404 : x 5 < x 10 := lt_of_lt_of_le d28 d20.le
  have d405 : x 5 < G2 := lt_of_lt_of_le d404 d339
  have d406 : x 11 ≤ H2 := I2.fg.boundR ef5 d403.le d405.le
  have d407 : H9 < H2 := lt_of_lt_of_le d127 d406
  have d408 : F9 < pt62 := I9.gf.escapeRR ep62 d402.le d407
  have d409 : F9 < F2 := lt_of_lt_of_le d408 hp62.2
  have d410 : pt131 < F2 := lt_of_le_of_lt hp131.2 d409
  have d411 : x 3 < F9 := lt_of_lt_of_le d16 d360
  have d412 : h9 ≤ x 1 := I9.gf.boundL eg3 d396.le d411.le
  have d413 : h9 < h2 := lt_of_le_of_lt d412 d399
  have d414 : pt131 < f2 := I2.gf.escapeLL ep131 d410.le d413
  have d415 : f2 ≤ x 4 := I2.fI.boundL ef2 (le_refl (x 2)) d43.le
  have d416 : pt131 < x 4 := lt_of_lt_of_le d414 d415
  have d417 : g3 ≤ h9 := I3.gI.boundL ep131 d395.le d416.le
  have d418 : h1 ≤ h9 := le_trans d284 d417
  obtain ⟨pt89, hp89, ep89⟩ := I5.fg.low
  have d419 : x 8 ≤ G5 := I5.gI.boundR eg6 d25.le (le_refl (x 6))
  have d420 : x 6 < G5 := lt_of_lt_of_le d93 d419
  have d421 : x 6 < g5 := I5.fg.escapeLR ef6 d420.le d162
  have d422 : g9 < g5 := lt_of_le_of_lt d117 d421
  have d423 : g9 < pt89 := lt_of_lt_of_le d422 hp89.1
  obtain ⟨pt86, hp86, ep86⟩ := I5.gI.high
  have d424 : f8 ≤ x 5 := I8.fI.boundL ef9 d6.le (le_refl (x 9))
  have d425 : f8 ≤ pt86 := le_trans d424 hp86.1
  have d426 : x 6 ≤ F8 := I8.fI.boundR ef8 (le_refl (x 8)) d6.le
  have d427 : pt86 ≤ F8 := le_trans hp86.2 d426
  have d428 : G5 ≤ H8 := I8.gf.boundR ep86 d425 d427
  have d429 : pt89 ≤ H8 := le_trans hp89.2 d428
  obtain ⟨pt120, hp120, ep120⟩ := I8.fg.high
  have d430 : x 4 ≤ G8 := I8.gI.boundR eg8 (le_refl (x 8)) d6.le
  have d431 : x 3 < G8 := lt_of_lt_of_le d15 d430
  have d432 : x 7 < h8 := lt_of_lt_of_le d1 d109
  have d433 : x 3 < g8 := I8.fg.escapeLL ef3 d431.le d432
  have d434 : g6 < g8 := lt_of_le_of_lt d90 d433
  have d435 : g6 < pt120 := lt_of_lt_of_le d434 hp120.1
  have d436 : G8 < G6 := lt_of_lt_of_le d111 d94
  have d437 : pt120 < G6 := lt_of_le_of_lt hp120.2 d436
  have d438 : H8 ≤ H6 := I6.fg.boundR ep120 d435.le d437.le
  have d439 : H8 ≤ G9 := le_trans d438 d125
  have d440 : pt89 ≤ G9 := le_trans d429 d439
  have d441 : h9 ≤ h5 := I9.fg.boundL ep89 d423.le d440
  have d442 : h1 ≤ h5 := le_trans d418 d441
  obtain ⟨pt171, hp171, ep171⟩ := Ia1.gf.low
  obtain ⟨pt164, hp164, ep164⟩ := Ia1.fI.high
  have d443 : g5 < pt164 := lt_of_lt_of_le d199 hp164.1
  have d444 : pt164 ≤ G5 := le_trans hp164.2 d156
  have d445 : Fa1 ≤ H5 := I5.fg.boundR ep164 d443.le d444
  have d446 : x 7 ≤ F2 := I2.fI.boundR ef3 d43.le (le_refl (x 3))
  have d447 : H5 < F2 := lt_of_lt_of_le d159 d446
  have d448 : Fa1 < F2 := lt_of_le_of_lt d445 d447
  have d449 : pt171 < F2 := lt_of_le_of_lt hp171.2 d448
  have d450 : ha1 < h2 := lt_of_le_of_lt d302 d392
  have d451 : pt171 < f2 := I2.gf.escapeLL ep171 d449.le d450
  have d452 : pt171 < x 4 := lt_of_lt_of_le d451 d415
  have d453 : h5 ≤ g3 := le_trans d279 d284
  obtain ⟨pt163, hp163, ep163⟩ := Ia1.fI.low
  have d458 : g5 < pt163 := lt_of_lt_of_le d199 hp163.1
  have d459 : pt163 ≤ G5 := le_trans hp163.2 d156
  have d460 : h5 ≤ fa1 := I5.fg.boundL ep163 d458.le d459
  have d461 : h5 ≤ pt171 := le_trans d460 hp171.1
  have d464 : h3 < ha0 := lt_of_le_of_lt d331 d232
  have d465 : ha1 < ha0 := lt_of_le_of_lt d302 d464
  have d468 : h5 ≤ h7 := by
    apply le_of_not_gt
    intro opp
    have d454 : h7 < g3 := lt_of_lt_of_le opp d453
    have d455 : ha1 < g3 := lt_of_le_of_lt d332 d454
    have d456 : pt171 < x 3 := I3.gI.escapeLL ep171 d452.le d455
    have d457 : pt171 < Fa0 := lt_of_lt_of_le d456 d65
    have d462 : h7 < pt171 := lt_of_lt_of_le opp d461
    have d463 : fa0 < pt171 := lt_of_le_of_lt d61 d462
    have d466 : Fa0 < pt171 := Ia0.gf.escapeRL ep171 d463.le d465
    have d467 : pt171 < pt171 := lt_of_lt_of_le d457 d466.le
    exact (lt_irrefl _) d467
  have d469 : h1 ≤ h7 := le_trans d442 d468
  have d470 : h1 ≤ fa1 := le_trans d442 d460
  obtain ⟨pt45, hp45, ep45⟩ := I1.gI.low
  have d471 : f10 ≤ pt45 := le_trans d260 hp45.1
  have d472 : pt45 ≤ F10 := le_trans hp45.2 d262
  have d473 : h10 ≤ g1 := I10.gf.boundL ep45 d471 d472
  have d474 : h10 ≤ pt49 := le_trans d473 hp49.1
  have d475 : x 10 ≤ pt49 := le_trans d237 d474
  have d476 : x 2 < G10 := lt_of_lt_of_le d75 d244
  have d477 : x 4 < x 9 := lt_of_lt_of_le d107 d6.le
  have d478 : x 4 < x 10 := lt_of_lt_of_le d477 d20.le
  have d479 : x 4 < h10 := lt_of_lt_of_le d478 d237
  have d480 : x 2 < g10 := I10.fg.escapeLL ef2 d476.le d479
  have d481 : g4 < g10 := lt_of_le_of_lt d41 d480
  have d482 : g4 < pt140 := lt_of_lt_of_le d481 hp140.1
  have d483 : G10 < G4 := lt_of_lt_of_le d273 d79.le
  have d484 : pt140 < G4 := lt_of_le_of_lt hp140.2 d483
  have d485 : H10 ≤ H4 := I4.fg.boundR ep140 d482.le d484.le
  have d486 : pt49 ≤ H4 := le_trans d265 d485
  have d487 : g1 ≤ pt133 := le_trans d177 hp133.1
  have d488 : pt133 ≤ G1 := le_trans hp133.2 d179
  have d489 : h1 ≤ f10 := I1.fg.boundL ep133 d487 d488
  have d490 : h1 ≤ pt142 := le_trans d489 hp142.1
  have eh11 : (f ∘ g) (x 11) = x 11 := by rw [Function.comp_apply, eg11, ef5]
  have d491 : x 11 ≤ H10 := I10.hI.boundR eh11 d22.le (le_refl (x 11))
  have d492 : x 10 < H10 := lt_of_lt_of_le d22 d491
  have d493 : pt142 < x 2 := (Band.point eg2).escapeLR ep142 d183 d492
  have sa1 : ∀ t ∈ Icc (x 11) H4, (f ∘ g) t ≤ t := fun t ht => c.right t ⟨ht.1, ht.2.trans uH4.2⟩
  have d495 : x 11 < H4 := lt_of_lt_of_le d253 d216
  have d496 : Ha1 < H4 := Ia1.hI.strictDown sa1 (thin _ uH4 (Or.inr d495))
  have d497 : Ha1 < H10 := lt_of_lt_of_le d496 d226
  have d502 : h1 ≤ pt156 := le_trans d469 hp156.1
  have d504 : x 1 < F10 := lt_of_lt_of_le d12 d262
  have d505 : pt156 < F10 := lt_of_le_of_lt hp156.2 d504
  have eh1 : (f ∘ g) (x 1) = x 1 := by rw [Function.comp_apply, eg1, ef11]
  have d507 : h1 ≤ x 1 := I1.hI.boundL eh1 (le_refl (x 1)) d12.le
  have d508 : h1 < x 2 := lt_of_le_of_lt d507 d12
  have d509 : x 10 < pt49 := (Band.point ef10).escapeRL ep49 d475 d508
  have d511 : h1 < ha0 := lt_of_le_of_lt d469 d232
  have d515 : x 1 < x 10 := lt_of_lt_of_le d368 d20.le
  have d516 : f10 < x 10 := lt_of_le_of_lt d260 d515
  have d517 : x 6 < x 9 := lt_of_lt_of_le d93 d6.le
  have d518 : x 6 < x 10 := lt_of_lt_of_le d517 d20.le
  have d519 : x 6 < h10 := lt_of_lt_of_le d518 d237
  have d520 : F10 < x 10 := I10.gf.escapeRL eg10 d516.le d519
  have d521 : F10 < Ha0 := lt_of_lt_of_le d520 d166
  have d523 : Fa1 < Ha0 := lt_of_le_of_lt d445 d167
  have d528 : Fa1 ≤ x 2 := by
    apply le_of_not_gt
    intro opp
    have d494 : pt142 < Fa1 := lt_of_lt_of_le d493 opp.le
    have d498 : pt142 < fa1 := Ia1.gf.escapeLR ep142 d494.le d497
    have d499 : h1 < fa1 := lt_of_le_of_lt d490 d498
    have d500 : pt49 < x 11 := Ia1.fI.escapeLL ep49 d486 d499
    have d501 : f10 ≤ h1 := I10.fI.boundL ep49 d475 d500.le
    have d503 : f10 ≤ pt156 := le_trans d501 d502
    have d506 : Ga0 ≤ H10 := I10.gf.boundR ep156 d503 d505.le
    have d510 : pt49 < Ga0 := lt_of_lt_of_le d500 d174
    have d512 : pt49 < ga0 := Ia0.fg.escapeLL ep49 d510.le d511
    have d513 : x 10 < ga0 := lt_of_lt_of_le d509 d512.le
    have d514 : x 10 < pt160 := lt_of_lt_of_le d513 hp160.1
    have d522 : x 11 < pt160 := I10.fI.escapeRR ep160 d514.le d521
    have d524 : H4 < pt160 := Ia1.fI.escapeRR ep160 d522.le d523
    have d525 : H10 < pt160 := lt_of_le_of_lt d485 d524
    have d526 : Ga0 < pt160 := lt_of_le_of_lt d506 d525
    have d527 : pt160 < pt160 := lt_of_le_of_lt hp160.2 d526
    exact (lt_irrefl _) d527
  have d529 : x 1 < G1 := lt_of_lt_of_le d515 d255
  have d530 : x 1 < g1 := I1.fg.escapeLR ef1 d529.le d47
  have aux := c.additional uh1 d60 eg1 Ia1.gf d470 d528 d332
    I1.gI d530 Ia0.fI d61 Ia0.hI d232
  refine ⟨?_, ?horse⟩
  case horse =>
    refine c.elevenFold (u := h7) (v := H4) uh1.1 aux ⟨uh7.1, d60.le⟩ ⟨d129, uH4.2⟩
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨t, ht, et⟩ := Ia0.hI.high
      exact ⟨t, ht, (d236).trans_eq et.symm⟩
    · obtain ⟨t, ht, et⟩ := I1.hI.low
      exact ⟨t, ht, et.trans_le (le_refl h1)⟩
    · obtain ⟨t, ht, et⟩ := I2.hI.high
      exact ⟨t, ht, (d342).trans_eq et.symm⟩
    · obtain ⟨t, ht, et⟩ := I3.hI.low
      exact ⟨t, ht, et.trans_le d331⟩
    · obtain ⟨t, ht, et⟩ := I4.hI.high
      exact ⟨t, ht, ((le_refl H4)).trans_eq et.symm⟩
    · obtain ⟨t, ht, et⟩ := I5.hI.low
      exact ⟨t, ht, et.trans_le d279⟩
    · obtain ⟨t, ht, et⟩ := I6.hI.high
      exact ⟨t, ht, (d354).trans_eq et.symm⟩
    · obtain ⟨t, ht, et⟩ := I7.hI.low
      exact ⟨t, ht, et.trans_le (le_refl h7)⟩
    · obtain ⟨t, ht, et⟩ := I8.hI.high
      exact ⟨t, ht, (d136).trans_eq et.symm⟩
    · obtain ⟨t, ht, et⟩ := I9.hI.low
      exact ⟨t, ht, et.trans_le d363⟩
    · obtain ⟨t, ht, et⟩ := I10.hI.high
      exact ⟨t, ht, (d226).trans_eq et.symm⟩
    · obtain ⟨t, ht, et⟩ := Ia1.hI.low
      exact ⟨t, ht, et.trans_le d332⟩
  refine c.outcome (u := h7) (v := H4) ⟨uh7.1, d60.le⟩ ⟨d129, uH4.2⟩
    ?_ ?_ I4.hI.high I7.hI.low ?_ ?_
  · obtain ⟨t, ht, et⟩ := Ia0.hI.high
    exact ⟨t, ht, d236.trans_eq et.symm⟩
  · obtain ⟨t, ht, et⟩ := I3.hI.low
    exact ⟨t, ht, et.trans_le d331⟩
  · obtain ⟨t, ht, et⟩ := I8.hI.high
    exact ⟨t, ht, d136.trans_eq et.symm⟩
  · obtain ⟨t, ht, et⟩ := Ia1.hI.low
    exact ⟨t, ht, et.trans_le d332⟩

end ElevenCrossing
