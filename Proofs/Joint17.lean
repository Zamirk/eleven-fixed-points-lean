import Joint

/-!
Interval comparison certificate for [7, 6, 5, 8, 11, 10, 9, 4, 1, 2, 3].
The interval proof format uses the attributed Band and Frame lemmas.
Each final step applies the simultaneous return lemma from Joint.lean.
-/
namespace ElevenCrossing.Joint
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem row17 {f g x} (c : Config f g x) (_thin : Thin f g x)
    (r : Realizes f g x [7, 6, 5, 8, 11, 10, 9, 4, 1, 2, 3]) :
    Repeat f g x 2 3 ∧
    Repeat f g x 10 8 := by
  have ef1 : f (x 1) = x 7 := (r 1 (by decide) (by decide)).1
  have eg1 : g (x 1) = x 9 := (r 1 (by decide) (by decide)).2
  have ef2 : f (x 2) = x 6 := (r 2 (by decide) (by decide)).1
  have eg2 : g (x 2) = x 10 := (r 2 (by decide) (by decide)).2
  have ef3 : f (x 3) = x 5 := (r 3 (by decide) (by decide)).1
  have eg3 : g (x 3) = x 11 := (r 3 (by decide) (by decide)).2
  have ef4 : f (x 4) = x 8 := (r 4 (by decide) (by decide)).1
  have eg4 : g (x 4) = x 8 := (r 4 (by decide) (by decide)).2
  have ef5 : f (x 5) = x 11 := (r 5 (by decide) (by decide)).1
  have eg5 : g (x 5) = x 3 := (r 5 (by decide) (by decide)).2
  have ef6 : f (x 6) = x 10 := (r 6 (by decide) (by decide)).1
  have eg6 : g (x 6) = x 2 := (r 6 (by decide) (by decide)).2
  have ef7 : f (x 7) = x 9 := (r 7 (by decide) (by decide)).1
  have eg7 : g (x 7) = x 1 := (r 7 (by decide) (by decide)).2
  have ef8 : f (x 8) = x 4 := (r 8 (by decide) (by decide)).1
  have eg8 : g (x 8) = x 4 := (r 8 (by decide) (by decide)).2
  have ef9 : f (x 9) = x 1 := (r 9 (by decide) (by decide)).1
  have eg9 : g (x 9) = x 7 := (r 9 (by decide) (by decide)).2
  have ef10 : f (x 10) = x 2 := (r 10 (by decide) (by decide)).1
  have eg10 : g (x 10) = x 6 := (r 10 (by decide) (by decide)).2
  have ef11 : f (x 11) = x 3 := (r 11 (by decide) (by decide)).1
  have eg11 : g (x 11) = x 5 := (r 11 (by decide) (by decide)).2
  have other := (symmetric17 c.swap.reflect ((_thin.swap c).reflect c.swap)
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
    (mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) ef1)).1
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  have d1 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d1.le
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have d2 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  obtain ⟨f3, F3, g3, G3, h3, H3, I3⟩ := c.frame ux3 ux4 d2.le
  obtain ⟨pt62, hp62, ep62⟩ := I2.gf.high
  have d3 : f2 ≤ x 5 := I2.fI.boundL ef3 d1.le (le_refl (x 3))
  have d4 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d5 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d6 : x 5 < x 7 := lt_of_lt_of_le d4 d5.le
  have d7 : f2 < x 7 := lt_of_le_of_lt d3 d6
  have d8 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d9 : x 2 ≤ h2 := I2.hI.up s2
  have d10 : x 1 < h2 := lt_of_lt_of_le d8 d9
  have d11 : F2 < x 7 := I2.gf.escapeRL eg7 d7.le d10
  have d12 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  have d13 : x 8 ≤ F3 := I3.fI.boundR ef4 d2.le (le_refl (x 4))
  have d14 : x 7 < F3 := lt_of_lt_of_le d12 d13
  have d15 : F2 < F3 := lt_of_lt_of_le d11 d14.le
  have d16 : pt62 < F3 := lt_of_le_of_lt hp62.2 d15
  have s3 : ∀ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ t := c.sg 3 (by decide) (by decide)
  have d17 : H3 ≤ x 4 := I3.hI.down s3
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d18 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d18.le
  have ux11 : x 11 ∈ J := c.unit 11 (by decide) (by decide)
  have uH4 : H4 ∈ J := inJ ux4 ux5 (c.mf.comp c.mg) I4.hI.high
  have d19 : g4 ≤ x 3 := I4.gI.boundL eg5 d18.le (le_refl (x 5))
  have d20 : x 3 < x 5 := lt_of_lt_of_le d2 d18.le
  have d21 : g4 < x 5 := lt_of_le_of_lt d19 d20
  have d22 : x 5 < x 8 := lt_of_lt_of_le d6 d12.le
  have d23 : x 8 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d18.le
  have d24 : x 5 < G4 := lt_of_lt_of_le d22 d23
  have d25 : x 11 ≤ H4 := I4.fg.boundR ef5 d21.le d24.le
  obtain ⟨fa1, Fa1, ga1, Ga1, ha1, Ha1, Ia1⟩ := c.frame ux11 uH4 d25
  have d26 : x 4 < Fa1 := Turn.right c other I4.hI Ia1.fI
  have d27 : H3 < Fa1 := lt_of_le_of_lt d17 d26
  obtain ⟨pt164, hp164, ep164⟩ := Ia1.fI.high
  have d28 : g2 ≤ x 10 := I2.gI.boundL eg2 (le_refl (x 2)) d1.le
  have d29 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d30 : g2 < x 11 := lt_of_le_of_lt d28 d29
  have d31 : g2 < pt164 := lt_of_lt_of_le d30 hp164.1
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have d32 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d32.le
  obtain ⟨pt80, hp80, ep80⟩ := I4.fg.high
  have d33 : g8 ≤ x 4 := I8.gI.boundL eg8 (le_refl (x 8)) d32.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d12.le
  have d34 : x 4 ≤ G7 := I7.gI.boundR eg8 d12.le (le_refl (x 8))
  have d35 : g8 ≤ G7 := le_trans d33 d34
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d36 : g7 ≤ x 1 := I7.gI.boundL eg7 (le_refl (x 7)) d12.le
  have d37 : x 1 < x 3 := lt_of_lt_of_le d8 d1.le
  have d38 : x 1 < x 4 := lt_of_lt_of_le d37 d2.le
  have d39 : x 1 < x 5 := lt_of_lt_of_le d38 d18.le
  have d40 : g7 < x 5 := lt_of_le_of_lt d36 d39
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d41 : H7 ≤ x 8 := I7.hI.down s7
  have d42 : H7 < x 9 := lt_of_le_of_lt d41 d32
  have d43 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d44 : H7 < x 10 := lt_of_lt_of_le d42 d43.le
  have d45 : H7 < x 11 := lt_of_lt_of_le d44 d29.le
  have d46 : G7 < x 5 := I7.fg.escapeRR ef5 d40.le d45
  have d47 : G7 < G4 := lt_of_lt_of_le d46 d24.le
  have d48 : pt109 < G4 := lt_of_le_of_lt hp109.2 d47
  have d49 : f7 ≤ x 4 := I7.fI.boundL ef8 d12.le (le_refl (x 8))
  have d50 : x 4 < x 6 := lt_of_lt_of_le d18 d4.le
  have d51 : x 4 < x 7 := lt_of_lt_of_le d50 d5.le
  have d52 : f7 < x 7 := lt_of_le_of_lt d49 d51
  have d53 : x 7 < x 9 := lt_of_lt_of_le d12 d32.le
  have d54 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d12.le
  have d55 : x 7 < F7 := lt_of_lt_of_le d53 d54
  have d56 : h7 ≤ x 1 := I7.gf.boundL eg7 d52.le d55.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d57 : x 4 ≤ h4 := I4.hI.up s4
  have d58 : x 1 < h4 := lt_of_lt_of_le d38 d57
  have d59 : h7 < h4 := lt_of_le_of_lt d56 d58
  have d60 : pt109 < g4 := I4.fg.escapeLL ep109 d48.le d59
  have d61 : pt109 < pt80 := lt_of_lt_of_le d60 hp80.1
  have d62 : g7 < pt80 := lt_of_le_of_lt hp109.1 d61
  have d63 : x 3 < x 6 := lt_of_lt_of_le d20 d4.le
  have d64 : x 3 < x 7 := lt_of_lt_of_le d63 d5.le
  have d65 : g4 < x 7 := lt_of_le_of_lt d19 d64
  have d66 : x 7 < G4 := lt_of_lt_of_le d12 d23
  have d67 : x 9 ≤ H4 := I4.fg.boundR ef7 d65.le d66.le
  have d68 : H7 < H4 := lt_of_lt_of_le d42 d67
  have d69 : G7 < pt80 := I7.fg.escapeRR ep80 d62.le d68
  have d70 : g8 < pt80 := lt_of_le_of_lt d35 d69
  obtain ⟨pt76, hp76, ep76⟩ := I4.gI.high
  have d71 : f7 ≤ pt76 := le_trans d49 hp76.1
  have d72 : pt76 < x 6 := lt_of_le_of_lt hp76.2 d4
  have d73 : pt76 < x 7 := lt_of_lt_of_le d72 d5.le
  have d74 : pt76 < x 8 := lt_of_lt_of_le d73 d12.le
  have d75 : pt76 < x 9 := lt_of_lt_of_le d74 d32.le
  have d76 : pt76 < F7 := lt_of_lt_of_le d75 d54
  have d77 : G4 ≤ H7 := I7.gf.boundR ep76 d71 d76.le
  have d78 : pt80 ≤ H7 := le_trans hp80.2 d77
  have d79 : pt80 ≤ x 8 := le_trans d78 d41
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have d80 : f7 < x 5 := lt_of_le_of_lt d49 d18
  have d81 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d18.le
  have d82 : x 5 < F4 := lt_of_lt_of_le d22 d81
  have d83 : x 3 < h4 := lt_of_lt_of_le d2 d57
  have d84 : x 5 < f4 := I4.gf.escapeLL eg5 d82.le d83
  have d85 : f7 < f4 := lt_of_lt_of_le d80 d84.le
  have d86 : f7 < pt82 := lt_of_lt_of_le d85 hp82.1
  have d87 : F7 < pt82 := I7.gf.escapeRR ep82 d86.le d68
  obtain ⟨pt74, hp74, ep74⟩ := I4.fI.high
  have d88 : x 3 < pt74 := lt_of_lt_of_le d2 hp74.1
  have d89 : g4 < pt74 := lt_of_le_of_lt d19 d88
  have d90 : pt74 < x 6 := lt_of_le_of_lt hp74.2 d4
  have d91 : pt74 < x 7 := lt_of_lt_of_le d90 d5.le
  have d92 : pt74 < x 8 := lt_of_lt_of_le d91 d12.le
  have d93 : pt74 < G4 := lt_of_lt_of_le d92 d23
  have d94 : F4 ≤ H4 := I4.fg.boundR ep74 d89.le d93.le
  have d95 : pt82 ≤ H4 := le_trans hp82.2 d94
  have d96 : F7 < H4 := lt_of_lt_of_le d87 d95
  have d97 : pt80 < x 7 := I7.fI.escapeLR ep80 d79 d96
  have d98 : x 7 ≤ G8 := I8.gI.boundR eg9 d32.le (le_refl (x 9))
  have d99 : pt80 < G8 := lt_of_lt_of_le d97 d98
  have d100 : H4 ≤ H8 := I8.fg.boundR ep80 d70.le d99.le
  have d101 : pt164 ≤ H8 := le_trans hp164.2 d100
  obtain ⟨pt122, hp122, ep122⟩ := I8.gf.high
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d43.le
  have d102 : x 2 ≤ F9 := I9.fI.boundR ef10 d43.le (le_refl (x 10))
  obtain ⟨pt69, hp69, ep69⟩ := I3.fg.low
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d103 : x 8 ≤ h8 := I8.hI.up s8
  obtain ⟨pt65, hp65, ep65⟩ := I3.gI.low
  have d104 : f8 ≤ x 1 := I8.fI.boundL ef9 d32.le (le_refl (x 9))
  have d105 : x 1 < pt65 := lt_of_lt_of_le d37 hp65.1
  have d106 : f8 < pt65 := lt_of_le_of_lt d104 d105
  have d107 : x 4 ≤ F8 := I8.fI.boundR ef8 (le_refl (x 8)) d32.le
  have d108 : pt65 ≤ F8 := le_trans hp65.2 d107
  have d109 : h8 ≤ g3 := I8.gf.boundL ep65 d106.le d108
  have d110 : h8 ≤ pt69 := le_trans d109 hp69.1
  have d111 : x 8 ≤ pt69 := le_trans d103 d110
  obtain ⟨pt111, hp111, ep111⟩ := I7.gf.low
  have d112 : f3 ≤ x 5 := I3.fI.boundL ef3 (le_refl (x 3)) d2.le
  obtain ⟨pt103, hp103, ep103⟩ := I7.fI.low
  have d113 : x 3 < pt103 := lt_of_lt_of_le d64 hp103.1
  have d114 : g4 < pt103 := lt_of_le_of_lt d19 d113
  have d115 : pt103 ≤ G4 := le_trans hp103.2 d23
  have d116 : h4 ≤ f7 := I4.fg.boundL ep103 d114.le d115
  have d117 : x 4 ≤ f7 := le_trans d57 d116
  have d118 : x 4 ≤ pt111 := le_trans d117 hp111.1
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d119 : x 4 < pt105 := lt_of_lt_of_le d51 hp105.1
  have d120 : f7 < pt105 := lt_of_le_of_lt d49 d119
  have d121 : pt105 < x 9 := lt_of_le_of_lt hp105.2 d32
  have d122 : pt105 < F7 := lt_of_lt_of_le d121 d54
  have d123 : h7 ≤ g7 := I7.gf.boundL ep105 d120.le d122.le
  have d124 : h7 ≤ pt109 := le_trans d123 hp109.1
  have d125 : h7 < g4 := lt_of_le_of_lt d124 d60
  have d126 : x 5 < pt111 := I4.gI.escapeRL ep111 d118 d125
  have d127 : f3 < pt111 := lt_of_le_of_lt d112 d126
  have d128 : F7 < F4 := lt_of_lt_of_le d87 hp82.2
  have d129 : pt111 < F4 := lt_of_le_of_lt hp111.2 d128
  have d130 : pt111 < f4 := I4.gf.escapeLL ep111 d129.le d59
  have d131 : f4 ≤ x 8 := I4.fI.boundL ef4 (le_refl (x 4)) d18.le
  have d132 : f4 ≤ F3 := le_trans d131 d13
  have d133 : pt111 < F3 := lt_of_lt_of_le d130 d132
  have d134 : h3 ≤ h7 := I3.gf.boundL ep111 d127.le d133.le
  have uh7 : h7 ∈ J := inJ ux7 ux8 (c.mf.comp c.mg) I7.hI.low
  have ux1 : x 1 ∈ J := c.unit 1 (by decide) (by decide)
  obtain ⟨fa0, Fa0, ga0, Ga0, ha0, Ha0, Ia0⟩ := c.frame uh7 ux1 d56
  obtain ⟨pt155, hp155, ep155⟩ := Ia0.gI.low
  have d135 : h3 ≤ pt155 := le_trans d134 hp155.1
  have d136 : x 1 < F8 := lt_of_lt_of_le d38 d107
  have d137 : pt155 < F8 := lt_of_le_of_lt hp155.2 d136
  obtain ⟨pt160, hp160, ep160⟩ := Ia0.fg.high
  obtain ⟨pt66, hp66, ep66⟩ := I3.gI.high
  have d138 : x 1 < pt66 := lt_of_lt_of_le d37 hp66.1
  have d139 : f8 < pt66 := lt_of_le_of_lt d104 d138
  have d140 : pt66 ≤ F8 := le_trans hp66.2 d107
  have d141 : G3 ≤ H8 := I8.gf.boundR ep66 d139.le d140
  have d142 : pt69 ≤ H8 := le_trans hp69.2 d141
  obtain ⟨pt120, hp120, ep120⟩ := I8.fg.high
  have d143 : x 4 ≤ G8 := I8.gI.boundR eg8 (le_refl (x 8)) d32.le
  have d144 : x 3 < G8 := lt_of_lt_of_le d2 d143
  have d145 : x 5 < h8 := lt_of_lt_of_le d22 d103
  have d146 : x 3 < g8 := I8.fg.escapeLL ef3 d144.le d145
  have d147 : g4 < g8 := lt_of_le_of_lt d19 d146
  have d148 : g4 < pt120 := lt_of_lt_of_le d147 hp120.1
  have d149 : x 4 < x 8 := lt_of_lt_of_le d51 d12.le
  have d150 : g8 < x 8 := lt_of_le_of_lt d33 d149
  have d151 : x 4 < h8 := lt_of_lt_of_le d149 d103
  have d152 : G8 < x 8 := I8.fg.escapeRL ef8 d150.le d151
  have d153 : G8 < G4 := lt_of_lt_of_le d152 d23
  have d154 : pt120 < G4 := lt_of_le_of_lt hp120.2 d153
  have d155 : H8 ≤ H4 := I4.fg.boundR ep120 d148.le d154.le
  have d156 : pt69 ≤ H4 := le_trans d142 d155
  obtain ⟨pt156, hp156, ep156⟩ := Ia0.gI.high
  have d157 : h3 ≤ pt156 := le_trans d134 hp156.1
  have d158 : pt156 < x 3 := lt_of_le_of_lt hp156.2 d37
  have d159 : x 3 ≤ Fa1 := Ia1.fI.boundR ef11 (le_refl (x 11)) d25
  have d160 : pt156 < Fa1 := lt_of_lt_of_le d158 d159
  have sa1 : ∀ t ∈ Icc (x 11) H4, (f ∘ g) t ≤ t := fun t ht => c.right t ⟨ht.1, ht.2.trans uH4.2⟩
  obtain ⟨pt166, hp166, ep166⟩ := Ia1.gI.high
  have d161 : x 5 < x 9 := lt_of_lt_of_le d22 d32.le
  have d162 : x 5 < x 10 := lt_of_lt_of_le d161 d43.le
  have d163 : x 5 < x 11 := lt_of_lt_of_le d162 d29.le
  obtain ⟨pt106, hp106, ep106⟩ := I7.gI.high
  have d164 : x 5 < pt106 := lt_of_lt_of_le d6 hp106.1
  have d165 : f3 < pt106 := lt_of_le_of_lt d112 d164
  have d166 : pt106 ≤ F3 := le_trans hp106.2 d13
  have d167 : G7 ≤ H3 := I3.gf.boundR ep106 d165.le d166
  have d168 : G7 ≤ x 4 := le_trans d167 d17
  have d169 : pt109 ≤ x 4 := le_trans hp109.2 d168
  have d170 : x 5 ≤ F3 := I3.fI.boundR ef3 (le_refl (x 3)) d2.le
  have d171 : x 1 < F3 := lt_of_lt_of_le d39 d170
  have d172 : H3 < x 5 := lt_of_le_of_lt d17 d18
  have d173 : H3 < x 6 := lt_of_lt_of_le d172 d4.le
  have d174 : H3 < x 7 := lt_of_lt_of_le d173 d5.le
  have d175 : H3 < x 8 := lt_of_lt_of_le d174 d12.le
  have d176 : H3 < x 9 := lt_of_lt_of_le d175 d32.le
  have d177 : x 1 < f3 := I3.gf.escapeLR eg1 d171.le d176
  have d178 : h7 < f3 := lt_of_le_of_lt d56 d177
  have d179 : pt109 < x 3 := I3.fI.escapeLL ep109 d169 d178
  have d180 : h7 < x 3 := lt_of_le_of_lt d56 d37
  have d181 : x 5 ≤ F2 := I2.fI.boundR ef3 d1.le (le_refl (x 3))
  have d182 : x 3 < F2 := lt_of_lt_of_le d20 d181
  obtain ⟨pt60, hp60, ep60⟩ := I2.fg.high
  have d183 : g9 ≤ x 6 := I9.gI.boundL eg10 d43.le (le_refl (x 10))
  have d184 : x 6 < x 8 := lt_of_lt_of_le d5 d12.le
  have d185 : x 6 < x 9 := lt_of_lt_of_le d184 d32.le
  have d186 : g9 < x 9 := lt_of_le_of_lt d183 d185
  have d187 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d1.le
  have d188 : x 9 < G2 := lt_of_lt_of_le d43 d187
  have d189 : x 9 < g2 := I2.fg.escapeLL ef9 d188.le d10
  have d190 : g9 < g2 := lt_of_lt_of_le d186 d189.le
  have d191 : g9 < pt60 := lt_of_lt_of_le d190 hp60.1
  obtain ⟨pt56, hp56, ep56⟩ := I2.gI.high
  have d192 : x 1 < pt56 := lt_of_lt_of_le d8 hp56.1
  have d193 : f8 < pt56 := lt_of_le_of_lt d104 d192
  have d194 : pt56 < x 4 := lt_of_le_of_lt hp56.2 d2
  have d195 : pt56 < F8 := lt_of_lt_of_le d194 d107
  have d196 : G2 ≤ H8 := I8.gf.boundR ep56 d193.le d195.le
  have d197 : pt60 ≤ H8 := le_trans hp60.2 d196
  have d198 : pt60 ≤ H4 := le_trans d197 d155
  obtain ⟨pt73, hp73, ep73⟩ := I4.fI.low
  have d199 : g8 ≤ pt73 := le_trans d33 hp73.1
  have d200 : pt73 < x 6 := lt_of_le_of_lt hp73.2 d4
  have d201 : pt73 < x 7 := lt_of_lt_of_le d200 d5.le
  have d202 : pt73 < G8 := lt_of_lt_of_le d201 d98
  have d203 : h8 ≤ f4 := I8.fg.boundL ep73 d199 d202.le
  have d204 : h8 ≤ pt82 := le_trans d203 hp82.1
  have d205 : x 8 ≤ pt82 := le_trans d103 d204
  have d206 : g4 < x 4 := lt_of_le_of_lt d19 d2
  have d207 : x 4 < G4 := lt_of_lt_of_le d149 d23
  have d208 : x 8 ≤ H4 := I4.fg.boundR ef4 d206.le d207.le
  have d209 : G8 < H4 := lt_of_lt_of_le d152 d208
  have d210 : x 9 < pt82 := I8.gI.escapeRR ep82 d205 d209
  obtain ⟨f10, F10, g10, G10, h10, H10, I10⟩ := c.frame ux10 ux11 d29.le
  have d213 : g10 ≤ x 5 := I10.gI.boundL eg11 d29.le (le_refl (x 11))
  have d214 : g10 < x 7 := lt_of_le_of_lt d213 d6
  have s10 : ∀ t ∈ Icc (x 10) (x 11), t ≤ (f ∘ g) t := c.sg 10 (by decide) (by decide)
  have d215 : x 10 ≤ h10 := I10.hI.up s10
  have d216 : x 9 < h10 := lt_of_lt_of_le d43 d215
  have d217 : G10 < x 7 := I10.fg.escapeRL ef7 d214.le d216
  have d218 : f4 < x 9 := lt_of_le_of_lt d131 d32
  have d219 : x 9 < x 11 := lt_of_lt_of_le d43 d29.le
  have d220 : x 11 ≤ F4 := I4.fI.boundR ef5 d18.le (le_refl (x 5))
  have d221 : x 9 < F4 := lt_of_lt_of_le d219 d220
  have d222 : x 7 ≤ H4 := I4.gf.boundR eg9 d218.le d221.le
  have d223 : G10 < H4 := lt_of_lt_of_le d217 d222
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d228 : H9 ≤ x 10 := I9.hI.down s9
  have d229 : H9 < x 11 := lt_of_le_of_lt d228 d29
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d5.le
  have d234 : x 2 ≤ G6 := I6.gI.boundR eg6 (le_refl (x 6)) d5.le
  obtain ⟨pt100, hp100, ep100⟩ := I6.fg.high
  have d235 : g6 ≤ x 1 := I6.gI.boundL eg7 d5.le (le_refl (x 7))
  have d236 : g6 < x 3 := lt_of_le_of_lt d235 d37
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d237 : x 6 ≤ h6 := I6.hI.up s6
  have d238 : x 5 < h6 := lt_of_lt_of_le d4 d237
  have d239 : G6 < x 3 := I6.fg.escapeRL ef3 d236.le d238
  have d240 : x 3 < G7 := lt_of_lt_of_le d2 d34
  have d241 : G6 < G7 := lt_of_lt_of_le d239 d240.le
  have d242 : pt100 < G7 := lt_of_le_of_lt hp100.2 d241
  have d243 : f6 ≤ x 9 := I6.fI.boundL ef7 d5.le (le_refl (x 7))
  have d244 : f6 < pt82 := lt_of_le_of_lt d243 d210
  have d245 : x 10 ≤ F6 := I6.fI.boundR ef6 (le_refl (x 6)) d5.le
  have d252 : x 1 < x 6 := lt_of_lt_of_le d39 d4.le
  have d253 : x 1 < h6 := lt_of_lt_of_le d252 d237
  have d254 : h7 < h6 := lt_of_le_of_lt d56 d253
  have d258 : x 11 ≤ Ga1 := by
    apply le_of_not_gt
    intro opp
    have d211 : Ga1 < H4 := lt_of_lt_of_le opp d25
    have d212 : pt82 < x 11 := Ia1.gI.escapeLR ep82 d95 d211
    have d224 : pt82 < x 10 := I10.gI.escapeLR ep82 d212.le d223
    have d225 : H4 ≤ G9 := I9.gI.boundR ep82 d210.le d224.le
    have d226 : pt60 ≤ G9 := le_trans d198 d225
    have d227 : H2 ≤ H9 := I9.fg.boundR ep60 d191.le d226
    have d230 : H2 < x 11 := lt_of_le_of_lt d227 d229
    have d231 : x 3 < f2 := I2.gf.escapeLR eg3 d182.le d230
    have d232 : h7 < f2 := lt_of_lt_of_le d180 d231.le
    have d233 : pt109 < x 2 := I2.fI.escapeLL ep109 d179.le d232
    have d246 : pt82 < F6 := lt_of_lt_of_le d224 d245
    have d247 : H4 ≤ H6 := I6.gf.boundR ep82 d244.le d246.le
    have d248 : H7 < H6 := lt_of_lt_of_le d68 d247
    have d249 : pt100 < g7 := I7.fg.escapeLR ep100 d242.le d248
    have d250 : g6 < g7 := lt_of_le_of_lt hp100.1 d249
    have d251 : g6 < pt109 := lt_of_lt_of_le d250 hp109.1
    have d255 : G6 < pt109 := I6.fg.escapeRL ep109 d251.le d254
    have d256 : x 2 < pt109 := lt_of_le_of_lt d234 d255
    have d257 : pt109 < pt109 := lt_of_lt_of_le d233 d256.le
    exact (lt_irrefl _) d257
  have d259 : x 5 < Ga1 := lt_of_lt_of_le d163 d258
  have d260 : x 11 < pt166 := (Band.point eg11).escapeRR ep166 hp166.1 d259
  have d261 : x 11 < H4 := lt_of_lt_of_le d260 hp166.2
  have d267 : pt156 < F8 := lt_of_le_of_lt hp156.2 d136
  have d272 : x 1 < F9 := lt_of_lt_of_le d8 d102
  have d273 : pt156 < F9 := lt_of_le_of_lt hp156.2 d272
  have d274 : H9 < H4 := lt_of_lt_of_le d229 d25
  have d279 : f3 < x 7 := lt_of_le_of_lt d112 d6
  have d280 : h3 ≤ x 1 := I3.gf.boundL eg7 d279.le d14.le
  have d281 : x 2 ≤ F10 := I10.fI.boundR ef10 (le_refl (x 10)) d29.le
  have d282 : x 1 < F10 := lt_of_lt_of_le d8 d281
  have d283 : x 1 < f10 := I10.gf.escapeLL eg1 d282.le d216
  have d284 : h3 < f10 := lt_of_le_of_lt d280 d283
  have d287 : Ga0 ≤ H4 := by
    apply le_of_not_gt
    intro opp
    have d262 : Ha1 < H4 := Ia1.hI.strictDown sa1 (_thin _ uH4 (Or.inr d261))
    have d263 : Ha1 < Ga0 := lt_of_lt_of_le d262 opp.le
    have d264 : pt156 < fa1 := Ia1.gf.escapeLR ep156 d160.le d263
    have d265 : h3 < fa1 := lt_of_le_of_lt d157 d264
    have d266 : pt69 < x 11 := Ia1.fI.escapeLL ep69 d156 d265
    have d268 : H8 < Ga0 := lt_of_le_of_lt d155 opp
    have d269 : pt156 < f8 := I8.gf.escapeLR ep156 d267.le d268
    have d270 : h3 < f8 := lt_of_le_of_lt d157 d269
    have d271 : x 9 < pt69 := I8.fI.escapeRL ep69 d111 d270
    have d275 : H9 < Ga0 := lt_of_lt_of_le d274 opp.le
    have d276 : pt156 < f9 := I9.gf.escapeLR ep156 d273.le d275
    have d277 : h3 < f9 := lt_of_le_of_lt d157 d276
    have d278 : x 10 < pt69 := I9.fI.escapeRL ep69 d271.le d277
    have d285 : x 11 < pt69 := I10.fI.escapeRL ep69 d278.le d284
    have d286 : pt69 < pt69 := lt_of_lt_of_le d266 d285.le
    exact (lt_irrefl _) d286
  obtain ⟨pt126, hp126, ep126⟩ := I9.gI.high
  have d288 : f6 ≤ pt126 := le_trans d243 hp126.1
  have d289 : pt126 ≤ F6 := le_trans hp126.2 d245
  have d290 : G9 ≤ H6 := I6.gf.boundR ep126 d288 d289
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d4.le
  obtain ⟨pt91, hp91, ep91⟩ := I5.gf.low
  have d291 : x 10 ≤ F5 := I5.fI.boundR ef6 d4.le (le_refl (x 6))
  have d292 : x 9 < F5 := lt_of_lt_of_le d43 d291
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d293 : H5 ≤ x 6 := I5.hI.down s5
  have d294 : H5 < x 7 := lt_of_le_of_lt d293 d5
  have d295 : x 9 < f5 := I5.gf.escapeLR eg9 d292.le d294
  have d296 : f4 < f5 := lt_of_lt_of_le d218 d295.le
  have d297 : f4 < pt91 := lt_of_lt_of_le d296 hp91.1
  have d298 : f5 ≤ x 10 := I5.fI.boundL ef6 d4.le (le_refl (x 6))
  have d299 : f5 < x 11 := lt_of_le_of_lt d298 d29
  have d300 : f5 < pt166 := lt_of_lt_of_le d299 hp166.1
  have d301 : H5 < x 8 := lt_of_lt_of_le d294 d12.le
  have d302 : H5 < x 9 := lt_of_lt_of_le d301 d32.le
  have d303 : H5 < x 10 := lt_of_lt_of_le d302 d43.le
  have d304 : H5 < x 11 := lt_of_lt_of_le d303 d29.le
  have d305 : H5 < Ga1 := lt_of_lt_of_le d304 d258
  have d306 : F5 < pt166 := I5.gf.escapeRR ep166 d300.le d305
  have d307 : pt91 < pt166 := lt_of_le_of_lt hp91.2 d306
  have d308 : pt91 < H4 := lt_of_lt_of_le d307 hp166.2
  have d309 : x 4 < pt80 := lt_of_le_of_lt d34 d69
  have d310 : f6 < x 11 := lt_of_le_of_lt d243 d219
  have d311 : F6 < x 11 := I6.gf.escapeRL eg11 d310.le d238
  have d312 : F6 < H4 := lt_of_lt_of_le d311 d25
  have d313 : pt80 < x 6 := I6.fI.escapeLR ep80 d97.le d312
  have d314 : F5 < H4 := lt_of_lt_of_le d306 hp166.2
  have d315 : pt80 < x 5 := I5.fI.escapeLR ep80 d313.le d314
  have d316 : H4 ≤ F4 := I4.fI.boundR ep80 d309.le d315.le
  have d317 : pt91 < F4 := lt_of_lt_of_le d308 d316
  have d318 : h4 ≤ h5 := I4.gf.boundL ep91 d297.le d317.le
  have d319 : h7 < h5 := lt_of_lt_of_le d59 d318
  obtain ⟨pt53, hp53, ep53⟩ := I2.fI.low
  have d320 : g5 ≤ x 2 := I5.gI.boundL eg6 d4.le (le_refl (x 6))
  have d321 : g5 ≤ pt53 := le_trans d320 hp53.1
  have d322 : x 3 ≤ G5 := I5.gI.boundR eg5 (le_refl (x 5)) d4.le
  have d323 : pt53 ≤ G5 := le_trans hp53.2 d322
  have d324 : h5 ≤ f2 := I5.fg.boundL ep53 d321 d323
  have d325 : h7 < f2 := lt_of_lt_of_le d319 d324
  have d326 : pt109 < x 2 := I2.fI.escapeLL ep109 d179.le d325
  have d327 : pt109 < G6 := lt_of_lt_of_le d326 d234
  have d328 : pt109 < g6 := I6.fg.escapeLL ep109 d327.le d254
  have d329 : pt109 < pt100 := lt_of_lt_of_le d328 hp100.1
  have d330 : g7 < pt100 := lt_of_le_of_lt hp109.1 d329
  have d331 : H6 ≤ H7 := I7.fg.boundR ep100 d330.le d242.le
  have d332 : G9 ≤ H7 := le_trans d290 d331
  have d333 : G9 < H4 := lt_of_le_of_lt d332 d68
  have d334 : x 10 < pt82 := I9.gI.escapeRR ep82 d210.le d333
  have d335 : x 11 < pt82 := I10.gI.escapeRR ep82 d334.le d223
  have d336 : H4 ≤ Ga1 := Ia1.gI.boundR ep82 d335.le d95
  have d337 : Ga0 ≤ Ga1 := le_trans d287 d336
  have d338 : pt160 ≤ Ga1 := le_trans hp160.2 d337
  have d339 : Ha1 < H4 := Ia1.hI.strictDown sa1 (_thin _ uH4 (Or.inr d261))
  obtain ⟨f1, F1, g1, G1, h1, H1, I1⟩ := c.frame ux1 ux2 d8.le
  have d340 : x 6 ≤ F1 := I1.fI.boundR ef2 d8.le (le_refl (x 2))
  have d341 : x 1 < F1 := lt_of_lt_of_le d252 d340
  have s1 : ∀ t ∈ Icc (x 1) (x 2), (f ∘ g) t ≤ t := c.sg 1 (by decide) (by decide)
  have d342 : H1 ≤ x 2 := I1.hI.down s1
  have d343 : H1 < x 3 := lt_of_le_of_lt d342 d1
  have d344 : H1 < x 4 := lt_of_lt_of_le d343 d2.le
  have d345 : H1 < x 5 := lt_of_lt_of_le d344 d18.le
  have d346 : H1 < x 6 := lt_of_lt_of_le d345 d4.le
  have d347 : H1 < x 7 := lt_of_lt_of_le d346 d5.le
  have d348 : H1 < x 8 := lt_of_lt_of_le d347 d12.le
  have d349 : H1 < x 9 := lt_of_lt_of_le d348 d32.le
  have d350 : x 1 < f1 := I1.gf.escapeLR eg1 d341.le d349
  have d351 : h7 < f1 := lt_of_le_of_lt d56 d350
  have d352 : pt109 < x 1 := I1.fI.escapeLL ep109 d326.le d351
  have d353 : fa0 ≤ h7 := Ia0.fI.boundL ep109 d124 d352.le
  obtain ⟨pt71, hp71, ep71⟩ := I3.gf.low
  have d354 : x 4 < F3 := lt_of_lt_of_le d18 d170
  have d355 : x 4 < f3 := I3.gf.escapeLR eg4 d354.le d175
  have d356 : f7 < f3 := lt_of_le_of_lt d49 d355
  have d357 : f7 < pt71 := lt_of_lt_of_le d356 hp71.1
  have d358 : f3 < x 9 := lt_of_le_of_lt d112 d161
  have d359 : F3 < x 9 := I3.gf.escapeRR eg9 d358.le d174
  have d360 : F3 < F7 := lt_of_lt_of_le d359 d54
  have d361 : pt71 < F7 := lt_of_le_of_lt hp71.2 d360
  have d362 : h7 ≤ h3 := I7.gf.boundL ep71 d357.le d361.le
  obtain ⟨pt113, hp113, ep113⟩ := I8.fI.low
  have d363 : g3 ≤ x 8 := I3.gI.boundL eg4 d2.le (le_refl (x 4))
  have d364 : g3 ≤ pt113 := le_trans d363 hp113.1
  have d365 : pt113 < x 10 := lt_of_le_of_lt hp113.2 d43
  have d366 : pt113 < x 11 := lt_of_lt_of_le d365 d29.le
  have d367 : x 11 ≤ G3 := I3.gI.boundR eg3 (le_refl (x 3)) d2.le
  have d368 : pt113 < G3 := lt_of_lt_of_le d366 d367
  have d369 : h3 ≤ f8 := I3.fg.boundL ep113 d364 d368.le
  have d370 : h3 ≤ pt122 := le_trans d369 hp122.1
  have d371 : h7 ≤ pt122 := le_trans d362 d370
  have d372 : fa0 ≤ pt122 := le_trans d353 d371
  have d373 : x 1 < x 7 := lt_of_lt_of_le d252 d5.le
  have d374 : f8 < x 7 := lt_of_le_of_lt d104 d373
  have d375 : x 1 < x 8 := lt_of_lt_of_le d373 d12.le
  have d376 : x 1 < h8 := lt_of_lt_of_le d375 d103
  have d377 : F8 < x 7 := I8.gf.escapeRL eg7 d374.le d376
  have d378 : pt122 < x 7 := lt_of_le_of_lt hp122.2 d377
  have d379 : x 7 ≤ Fa0 := Ia0.fI.boundR ef1 d56 (le_refl (x 1))
  have d380 : pt122 < Fa0 := lt_of_lt_of_le d378 d379
  have d381 : H8 ≤ Ha0 := Ia0.gf.boundR ep122 d372 d380.le
  have d382 : H4 ≤ Ha0 := le_trans d100 d381
  have d383 : Ha1 < Ha0 := lt_of_lt_of_le d339 d382
  have d384 : pt160 < ga1 := Ia1.fg.escapeLR ep160 d338 d383
  have d385 : ga0 < ga1 := lt_of_le_of_lt hp160.1 d384
  have d386 : ga1 ≤ x 5 := Ia1.gI.boundL eg11 (le_refl (x 11)) d25
  have d387 : ga1 < h8 := lt_of_le_of_lt d386 d145
  have d388 : ga0 < h8 := lt_of_lt_of_le d385 d387.le
  have d389 : pt155 < f8 := I8.gf.escapeLL ep155 d137.le d388
  have d390 : h3 < f8 := lt_of_le_of_lt d135 d389
  have d391 : x 9 < pt69 := I8.fI.escapeRL ep69 d111 d390
  have d392 : pt155 < pt122 := lt_of_lt_of_le d389 hp122.1
  have d393 : h3 < pt122 := lt_of_le_of_lt d135 d392
  obtain ⟨pt114, hp114, ep114⟩ := I8.fI.high
  have d394 : g3 ≤ pt114 := le_trans d363 hp114.1
  have d395 : pt114 < x 10 := lt_of_le_of_lt hp114.2 d43
  have d396 : pt114 < x 11 := lt_of_lt_of_le d395 d29.le
  have d397 : pt114 < G3 := lt_of_lt_of_le d396 d367
  have d398 : F8 ≤ H3 := I3.fg.boundR ep114 d394 d397.le
  have d399 : F8 ≤ x 4 := le_trans d398 d17
  have d400 : pt122 ≤ x 4 := le_trans hp122.2 d399
  have eh9 : (f ∘ g) (x 9) = x 9 := by rw [Function.comp_apply, eg9, ef7]
  have d401 : x 9 ≤ H8 := I8.hI.boundR eh9 d32.le (le_refl (x 9))
  have d402 : x 8 < H8 := lt_of_lt_of_le d32 d401
  have d403 : pt122 < x 4 := (Band.point eg4).escapeLR ep122 d400 d402
  have d404 : pt122 < Fa1 := lt_of_lt_of_le d403 d26.le
  have d405 : Ha1 < H8 := lt_of_lt_of_le d339 d100
  have d406 : pt122 < fa1 := Ia1.gf.escapeLR ep122 d404.le d405
  have d407 : h3 < fa1 := lt_of_lt_of_le d393 d406.le
  have d408 : pt69 < x 11 := Ia1.fI.escapeLL ep69 d156 d407
  have d409 : pt69 < x 10 := I10.fI.escapeLL ep69 d408.le d284
  have d410 : f9 ≤ h3 := I9.fI.boundL ep69 d391.le d409.le
  have d411 : f9 < pt122 := lt_of_le_of_lt d410 d393
  have d412 : f8 < x 3 := lt_of_le_of_lt d104 d37
  have d413 : x 3 < F8 := lt_of_lt_of_le d2 d107
  have d414 : x 11 ≤ H8 := I8.gf.boundR eg3 d412.le d413.le
  have d415 : H9 < H8 := lt_of_lt_of_le d229 d414
  have d416 : F9 < pt122 := I9.gf.escapeRR ep122 d411.le d415
  have d417 : x 2 < pt122 := lt_of_le_of_lt d102 d416
  have d418 : fa1 ≤ x 3 := Ia1.fI.boundL ef11 (le_refl (x 11)) d25
  have d419 : pt122 < x 3 := lt_of_lt_of_le d406 d418
  have d420 : H8 ≤ G2 := I2.gI.boundR ep122 d417.le d419.le
  have d421 : pt164 ≤ G2 := le_trans d101 d420
  have d422 : Fa1 ≤ H2 := I2.fg.boundR ep164 d31.le d421
  have d423 : H3 < H2 := lt_of_lt_of_le d27 d422
  have d424 : pt62 < f3 := I3.gf.escapeLR ep62 d16.le d423
  have d425 : f2 < f3 := lt_of_le_of_lt hp62.1 d424
  have d426 : fa1 ≤ pt66 := le_trans d418 hp66.1
  have d427 : x 8 < x 10 := lt_of_lt_of_le d32 d43.le
  have d428 : x 8 < x 11 := lt_of_lt_of_le d427 d29.le
  have d429 : x 8 < G3 := lt_of_lt_of_le d428 d367
  have d430 : pt66 < x 4 := (Band.point eg4).escapeLR ep66 hp66.2 d429
  have d431 : pt66 < Fa1 := lt_of_lt_of_le d430 d26.le
  have d432 : G3 ≤ Ha1 := Ia1.gf.boundR ep66 d426 d431.le
  have d433 : G3 < H8 := lt_of_le_of_lt d432 d405
  have d434 : G3 < G2 := lt_of_lt_of_le d433 d420
  have d435 : f9 < f8 := lt_of_le_of_lt d410 d390
  obtain ⟨pt129, hp129, ep129⟩ := I9.fg.low
  have d436 : g8 < x 5 := lt_of_le_of_lt d33 d18
  have d437 : x 6 ≤ G9 := I9.gI.boundR eg10 d43.le (le_refl (x 10))
  have d438 : x 5 < G9 := lt_of_lt_of_le d4 d437
  have d439 : x 5 < g9 := I9.fg.escapeLR ef5 d438.le d229
  have d440 : g8 < g9 := lt_of_lt_of_le d436 d439.le
  have d441 : g8 < pt129 := lt_of_lt_of_le d440 hp129.1
  have d442 : f9 ≤ pt155 := le_trans d410 d135
  have d443 : pt155 < F9 := lt_of_le_of_lt hp155.2 d272
  have d444 : h9 ≤ ga0 := I9.gf.boundL ep155 d442 d443.le
  have d445 : h9 < h8 := lt_of_le_of_lt d444 d388
  have d446 : G8 < pt129 := I8.fg.escapeRL ep129 d441.le d445
  have d447 : G8 < G9 := lt_of_lt_of_le d446 hp129.2
  refine ⟨?_,?_⟩
  · apply joint c (Icc_subset_Icc ux2.1 ux3.2) (Icc_subset_Icc ux3.1 ux4.2) (c.xs (show 3 < 4 by decide)).le ⟨le_rfl, (c.xs (show 2 < 3 by decide)).le⟩ _ (lower I2.fI I3.fI (d := x 2) ⟨le_rfl, (c.xs (show 2 < 3 by decide)).le⟩ d425.le) (upper I2.gI I3.gI (d := x 2) ⟨le_rfl, (c.xs (show 2 < 3 by decide)).le⟩ d434.le)
    · apply Or.inr
      simp only [level, side, Bool.false_eq_true, if_false, if_true, ef2, ef3, ef4, eg2, eg3, eg4]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr (c.xs (show 6 < 8 by decide))), lt_min (sub_pos.mpr (c.xs (show 5 < 6 by decide))) (sub_pos.mpr (c.xs (show 10 < 11 by decide)))⟩
    · intro t ht hs
      rw [c.marks 2 (by decide) (by decide)] at hs
      have sign : t ≤ f (g t) := c.sg 2 (by decide) (by decide) t ht
      exact le_antisymm (by rw [← hs]; exact sign) ht.1
  · apply joint c (Icc_subset_Icc ux9.1 ux10.2) (Icc_subset_Icc ux8.1 ux9.2) (c.xs (show 8 < 9 by decide)).le ⟨(c.xs (show 9 < 10 by decide)).le, le_rfl⟩ _ (lower I9.fI I8.fI (d := x 10) ⟨(c.xs (show 9 < 10 by decide)).le, le_rfl⟩ d435.le) (upper I9.gI I8.gI (d := x 10) ⟨(c.xs (show 9 < 10 by decide)).le, le_rfl⟩ d447.le)
    · apply Or.inl
      simp only [level, side, Bool.false_eq_true, if_false, if_true, ef10, ef9, ef8, eg10, eg9, eg8]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) (sub_neg.mpr (c.xs (show 2 < 4 by decide))), lt_min (sub_pos.mpr (c.xs (show 1 < 2 by decide))) (sub_pos.mpr (c.xs (show 6 < 7 by decide)))⟩
    · intro t ht hs
      rw [c.marks 10 (by decide) (by decide)] at hs
      have sign : f (g t) ≤ t := c.sg 9 (by decide) (by decide) t ht
      exact le_antisymm ht.2 (by rw [← hs]; exact sign)

end ElevenCrossing.Joint
