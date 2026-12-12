import Bands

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

/-- Order certificate for 3456789AB21. -/
theorem exclude0 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 3) (_eg1 : g (x 1) = x 11)
    (ef2 : f (x 2) = x 4) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 5) (eg3 : g (x 3) = x 1)
    (_ef4 : f (x 4) = x 6) (eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 3)
    (_ef6 : f (x 6) = x 8) (eg6 : g (x 6) = x 4)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 10) (eg8 : g (x 8) = x 6)
    (ef9 : f (x 9) = x 11) (eg9 : g (x 9) = x 7)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 8)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 9) : False := by
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  have d1 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d1.le
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  have d2 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d2.le
  obtain ⟨pt125, hp125, ep125⟩ := I9.gI.low
  have d3 : g9 ≤ x 7 := I9.gI.boundL eg9 (le_refl (x 9)) d2.le
  have d4 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  have d5 : g9 < x 8 := lt_of_le_of_lt d3 d4
  have d6 : pt125 < x 10 := (Band.point eg10).escapeLL ep125 hp125.2 d5
  obtain ⟨pt62, hp62, ep62⟩ := I2.gf.high
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d7 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d7.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d4.le
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d8 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d8.le
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d9 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d9.le
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have d10 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d10.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d11 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt53, hp53, ep53⟩ := I2.fI.low
  have d12 : g4 ≤ x 2 := I4.gI.boundL eg4 (le_refl (x 4)) d10.le
  have d13 : g4 ≤ pt53 := le_trans d12 hp53.1
  have d14 : x 3 ≤ G4 := I4.gI.boundR eg5 d10.le (le_refl (x 5))
  have d15 : pt53 ≤ G4 := le_trans hp53.2 d14
  have d16 : h4 ≤ f2 := I4.fg.boundL ep53 d13 d15
  have d17 : h4 ≤ pt62 := le_trans d16 hp62.1
  have d18 : x 4 ≤ pt62 := le_trans d11 d17
  have d19 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d20 : x 2 < x 4 := lt_of_lt_of_le d1 d19.le
  have d21 : x 2 < x 5 := lt_of_lt_of_le d20 d10.le
  have d22 : x 2 < x 6 := lt_of_lt_of_le d21 d9.le
  have d23 : x 2 < x 7 := lt_of_lt_of_le d22 d8.le
  have d24 : x 2 < x 8 := lt_of_lt_of_le d23 d4.le
  have d25 : x 2 < x 9 := lt_of_lt_of_le d24 d7.le
  have d26 : x 2 < x 10 := lt_of_lt_of_le d25 d2.le
  have d27 : g4 < x 10 := lt_of_le_of_lt d12 d26
  have d28 : x 2 < h4 := lt_of_lt_of_le d20 d11
  have d29 : G4 < x 10 := I4.fg.escapeRL ef10 d27.le d28
  have d30 : g2 ≤ x 1 := I2.gI.boundL eg3 d1.le (le_refl (x 3))
  have d31 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d32 : x 1 < x 3 := lt_of_lt_of_le d31 d1.le
  have d33 : x 1 < x 4 := lt_of_lt_of_le d32 d19.le
  have d34 : x 1 < x 5 := lt_of_lt_of_le d33 d10.le
  have d35 : x 1 < x 6 := lt_of_lt_of_le d34 d9.le
  have d36 : x 1 < x 7 := lt_of_lt_of_le d35 d8.le
  have d37 : x 1 < x 8 := lt_of_lt_of_le d36 d4.le
  have d38 : g2 < x 8 := lt_of_le_of_lt d30 d37
  have d39 : x 8 < x 10 := lt_of_lt_of_le d7 d2.le
  have d40 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d1.le
  have d41 : x 8 < G2 := lt_of_lt_of_le d39 d40
  have d42 : x 10 ≤ H2 := I2.fg.boundR ef8 d38.le d41.le
  have d43 : G4 < H2 := lt_of_lt_of_le d29 d42
  have d44 : x 5 < pt62 := I4.gI.escapeRR ep62 d18 d43
  have d45 : g5 ≤ x 3 := I5.gI.boundL eg5 (le_refl (x 5)) d9.le
  have d46 : x 3 < x 5 := lt_of_lt_of_le d19 d10.le
  have d47 : g5 < x 5 := lt_of_le_of_lt d45 d46
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d48 : H5 ≤ x 6 := I5.hI.down s5
  have d49 : H5 < x 7 := lt_of_le_of_lt d48 d8
  have d50 : G5 < x 5 := I5.fg.escapeRR ef5 d47.le d49
  have d51 : g2 < x 3 := lt_of_le_of_lt d30 d32
  have d52 : x 3 < x 6 := lt_of_lt_of_le d46 d9.le
  have d53 : x 3 < x 7 := lt_of_lt_of_le d52 d8.le
  have d54 : x 3 < x 8 := lt_of_lt_of_le d53 d4.le
  have d55 : x 3 < x 9 := lt_of_lt_of_le d54 d7.le
  have d56 : x 3 < x 10 := lt_of_lt_of_le d55 d2.le
  have d57 : x 3 < G2 := lt_of_lt_of_le d56 d40
  have d58 : x 5 ≤ H2 := I2.fg.boundR ef3 d51.le d57.le
  have d59 : G5 < H2 := lt_of_lt_of_le d50 d58
  have d60 : x 6 < pt62 := I5.gI.escapeRR ep62 d44.le d59
  have d61 : g6 ≤ x 4 := I6.gI.boundL eg6 (le_refl (x 6)) d8.le
  have d62 : x 4 < x 6 := lt_of_lt_of_le d10 d9.le
  have d63 : x 4 < x 7 := lt_of_lt_of_le d62 d8.le
  have d64 : x 4 < x 8 := lt_of_lt_of_le d63 d4.le
  have d65 : x 4 < x 9 := lt_of_lt_of_le d64 d7.le
  have d66 : x 4 < x 10 := lt_of_lt_of_le d65 d2.le
  have d67 : g6 < x 10 := lt_of_le_of_lt d61 d66
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d68 : x 6 ≤ h6 := I6.hI.up s6
  have d69 : x 2 < h6 := lt_of_lt_of_le d22 d68
  have d70 : G6 < x 10 := I6.fg.escapeRL ef10 d67.le d69
  have d71 : G6 < H2 := lt_of_lt_of_le d70 d42
  have d72 : x 7 < pt62 := I6.gI.escapeRR ep62 d60.le d71
  have d73 : g7 ≤ x 5 := I7.gI.boundL eg7 (le_refl (x 7)) d4.le
  have d74 : x 5 < x 7 := lt_of_lt_of_le d9 d8.le
  have d75 : g7 < x 7 := lt_of_le_of_lt d73 d74
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d76 : H7 ≤ x 8 := I7.hI.down s7
  have d77 : H7 < x 9 := lt_of_le_of_lt d76 d7
  have d78 : G7 < x 7 := I7.fg.escapeRR ef7 d75.le d77
  have d79 : g2 < x 5 := lt_of_le_of_lt d30 d34
  have d80 : x 5 < x 8 := lt_of_lt_of_le d74 d4.le
  have d81 : x 5 < x 9 := lt_of_lt_of_le d80 d7.le
  have d82 : x 5 < x 10 := lt_of_lt_of_le d81 d2.le
  have d83 : x 5 < G2 := lt_of_lt_of_le d82 d40
  have d84 : x 7 ≤ H2 := I2.fg.boundR ef5 d79.le d83.le
  have d85 : G7 < H2 := lt_of_lt_of_le d78 d84
  have d86 : x 8 < pt62 := I7.gI.escapeRR ep62 d72.le d85
  have d87 : g8 ≤ x 6 := I8.gI.boundL eg8 (le_refl (x 8)) d7.le
  have d88 : x 6 < x 8 := lt_of_lt_of_le d8 d4.le
  have d89 : x 6 < x 9 := lt_of_lt_of_le d88 d7.le
  have d90 : x 6 < x 10 := lt_of_lt_of_le d89 d2.le
  have d91 : g8 < x 10 := lt_of_le_of_lt d87 d90
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d92 : x 8 ≤ h8 := I8.hI.up s8
  have d93 : x 2 < h8 := lt_of_lt_of_le d24 d92
  have d94 : G8 < x 10 := I8.fg.escapeRL ef10 d91.le d93
  have d95 : G8 < H2 := lt_of_lt_of_le d94 d42
  have d96 : x 9 < pt62 := I8.gI.escapeRR ep62 d86.le d95
  have d97 : x 7 < x 9 := lt_of_lt_of_le d4 d7.le
  have d98 : g9 < x 9 := lt_of_le_of_lt d3 d97
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d99 : H9 ≤ x 10 := I9.hI.down s9
  have d100 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d101 : H9 < x 11 := lt_of_le_of_lt d99 d100
  have d102 : G9 < x 9 := I9.fg.escapeRR ef9 d98.le d101
  have d103 : g2 < x 7 := lt_of_le_of_lt d30 d36
  have d104 : x 7 < x 10 := lt_of_lt_of_le d97 d2.le
  have d105 : x 7 < G2 := lt_of_lt_of_le d104 d40
  have d106 : x 9 ≤ H2 := I2.fg.boundR ef7 d103.le d105.le
  have d107 : G9 < H2 := lt_of_lt_of_le d102 d106
  have d108 : x 10 < pt62 := I9.gI.escapeRR ep62 d96.le d107
  have d109 : pt125 < pt62 := lt_of_lt_of_le d6 d108.le
  have d110 : pt125 < F2 := lt_of_lt_of_le d109 hp62.2
  obtain ⟨pt129, hp129, ep129⟩ := I9.fg.low
  have d111 : x 9 < G2 := lt_of_lt_of_le d2 d40
  have d112 : G9 < G2 := lt_of_lt_of_le d102 d111.le
  have d113 : pt129 < G2 := lt_of_le_of_lt hp129.2 d112
  have d114 : f9 ≤ x 2 := I9.fI.boundL ef10 d2.le (le_refl (x 10))
  have d115 : f9 < x 3 := lt_of_le_of_lt d114 d1
  have d116 : x 3 < x 11 := lt_of_lt_of_le d56 d100.le
  have d117 : x 11 ≤ F9 := I9.fI.boundR ef9 (le_refl (x 9)) d2.le
  have d118 : x 3 < F9 := lt_of_lt_of_le d116 d117
  have d119 : h9 ≤ x 1 := I9.gf.boundL eg3 d115.le d118.le
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d120 : x 2 ≤ h2 := I2.hI.up s2
  have d121 : x 1 < h2 := lt_of_lt_of_le d31 d120
  have d122 : h9 < h2 := lt_of_le_of_lt d119 d121
  have d123 : pt129 < g2 := I2.fg.escapeLL ep129 d113.le d122
  have d124 : g2 < h2 := lt_of_le_of_lt d30 d121
  have d125 : pt129 < h2 := lt_of_lt_of_le d123 d124.le
  have d126 : g9 < h2 := lt_of_le_of_lt hp129.1 d125
  have d127 : pt125 < f2 := I2.gf.escapeLL ep125 d110.le d126
  have d128 : f2 ≤ x 4 := I2.fI.boundL ef2 (le_refl (x 2)) d1.le
  have d129 : x 4 < pt125 := lt_of_lt_of_le d65 hp125.1
  have d130 : f2 < pt125 := lt_of_le_of_lt d128 d129
  have d131 : pt125 < pt125 := lt_of_lt_of_le d127 d130.le
  exact (lt_irrefl _) d131

/-- Order certificate for 34789AB6521. -/
theorem exclude1 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 3) (_eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 4) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 7) (eg3 : g (x 3) = x 1)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 2)
    (_ef5 : f (x 5) = x 9) (eg5 : g (x 5) = x 9)
    (_ef6 : f (x 6) = x 10) (_eg6 : g (x 6) = x 8)
    (ef7 : f (x 7) = x 11) (_eg7 : g (x 7) = x 3)
    (ef8 : f (x 8) = x 6) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 5) (eg9 : g (x 9) = x 5)
    (ef10 : f (x 10) = x 2) (eg10 : g (x 10) = x 6)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 7) : False := by
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d1 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d1.le
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  have d2 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d2.le
  obtain ⟨pt125, hp125, ep125⟩ := I9.gI.low
  have d3 : g9 ≤ x 5 := I9.gI.boundL eg9 (le_refl (x 9)) d2.le
  have d4 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d5 : g9 < x 6 := lt_of_le_of_lt d3 d4
  have d6 : pt125 < x 10 := (Band.point eg10).escapeLL ep125 hp125.2 d5
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d7 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d7.le
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d8 : x 8 ≤ h8 := I8.hI.up s8
  obtain ⟨pt73, hp73, ep73⟩ := I4.fI.low
  have d9 : g8 ≤ x 4 := I8.gI.boundL eg8 (le_refl (x 8)) d7.le
  have d10 : g8 ≤ pt73 := le_trans d9 hp73.1
  have d11 : x 5 ≤ G8 := I8.gI.boundR eg9 d7.le (le_refl (x 9))
  have d12 : pt73 ≤ G8 := le_trans hp73.2 d11
  have d13 : h8 ≤ f4 := I8.fg.boundL ep73 d10 d12
  have d14 : h8 ≤ pt82 := le_trans d13 hp82.1
  have d15 : x 8 ≤ pt82 := le_trans d8 d14
  have d16 : x 4 < x 6 := lt_of_lt_of_le d1 d4.le
  have d17 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d18 : x 4 < x 7 := lt_of_lt_of_le d16 d17.le
  have d19 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  have d20 : x 4 < x 8 := lt_of_lt_of_le d18 d19.le
  have d21 : g8 < x 8 := lt_of_le_of_lt d9 d20
  have d22 : x 6 < x 8 := lt_of_lt_of_le d17 d19.le
  have d23 : x 6 < h8 := lt_of_lt_of_le d22 d8
  have d24 : G8 < x 8 := I8.fg.escapeRL ef8 d21.le d23
  have d25 : g4 ≤ x 2 := I4.gI.boundL eg4 (le_refl (x 4)) d1.le
  have d26 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d27 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d28 : x 2 < x 4 := lt_of_lt_of_le d26 d27.le
  have d29 : g4 < x 4 := lt_of_le_of_lt d25 d28
  have d30 : x 4 < x 9 := lt_of_lt_of_le d20 d7.le
  have d31 : x 9 ≤ G4 := I4.gI.boundR eg5 d1.le (le_refl (x 5))
  have d32 : x 4 < G4 := lt_of_lt_of_le d30 d31
  have d33 : x 8 ≤ H4 := I4.fg.boundR ef4 d29.le d32.le
  have d34 : G8 < H4 := lt_of_lt_of_le d24 d33
  have d35 : x 9 < pt82 := I8.gI.escapeRR ep82 d15 d34
  have d36 : x 5 < x 7 := lt_of_lt_of_le d4 d17.le
  have d37 : g9 < x 7 := lt_of_le_of_lt d3 d36
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d38 : H9 ≤ x 10 := I9.hI.down s9
  have d39 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d40 : H9 < x 11 := lt_of_le_of_lt d38 d39
  have d41 : G9 < x 7 := I9.fg.escapeRR ef7 d37.le d40
  have d42 : g4 < x 3 := lt_of_le_of_lt d25 d26
  have d43 : x 3 < x 5 := lt_of_lt_of_le d27 d1.le
  have d44 : x 3 < x 6 := lt_of_lt_of_le d43 d4.le
  have d45 : x 3 < x 7 := lt_of_lt_of_le d44 d17.le
  have d46 : x 3 < x 8 := lt_of_lt_of_le d45 d19.le
  have d47 : x 3 < x 9 := lt_of_lt_of_le d46 d7.le
  have d48 : x 3 < G4 := lt_of_lt_of_le d47 d31
  have d49 : x 7 ≤ H4 := I4.fg.boundR ef3 d42.le d48.le
  have d50 : G9 < H4 := lt_of_lt_of_le d41 d49
  have d51 : x 10 < pt82 := I9.gI.escapeRR ep82 d35.le d50
  have d52 : pt125 < pt82 := lt_of_lt_of_le d6 d51.le
  have d53 : pt125 < F4 := lt_of_lt_of_le d52 hp82.2
  obtain ⟨pt129, hp129, ep129⟩ := I9.fg.low
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d26.le
  have d54 : x 7 < x 9 := lt_of_lt_of_le d19 d7.le
  have d55 : x 7 < x 10 := lt_of_lt_of_le d54 d2.le
  have d56 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d26.le
  have d57 : x 7 < G2 := lt_of_lt_of_le d55 d56
  have d58 : G9 < G2 := lt_of_lt_of_le d41 d57.le
  have d59 : pt129 < G2 := lt_of_le_of_lt hp129.2 d58
  have d60 : f9 ≤ x 2 := I9.fI.boundL ef10 d2.le (le_refl (x 10))
  have d61 : f9 < x 3 := lt_of_le_of_lt d60 d26
  have d62 : x 5 ≤ F9 := I9.fI.boundR ef9 (le_refl (x 9)) d2.le
  have d63 : x 3 < F9 := lt_of_lt_of_le d43 d62
  have d64 : h9 ≤ x 1 := I9.gf.boundL eg3 d61.le d63.le
  have d65 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d66 : x 2 ≤ h2 := I2.hI.up s2
  have d67 : x 1 < h2 := lt_of_lt_of_le d65 d66
  have d68 : h9 < h2 := lt_of_le_of_lt d64 d67
  have d69 : pt129 < g2 := I2.fg.escapeLL ep129 d59.le d68
  have d70 : g2 ≤ x 1 := I2.gI.boundL eg3 d26.le (le_refl (x 3))
  have d71 : x 1 < x 3 := lt_of_lt_of_le d65 d26.le
  have d72 : x 1 < x 4 := lt_of_lt_of_le d71 d27.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d73 : x 4 ≤ h4 := I4.hI.up s4
  have d74 : x 1 < h4 := lt_of_lt_of_le d72 d73
  have d75 : g2 < h4 := lt_of_le_of_lt d70 d74
  have d76 : pt129 < h4 := lt_of_lt_of_le d69 d75.le
  have d77 : g9 < h4 := lt_of_le_of_lt hp129.1 d76
  have d78 : pt125 < f4 := I4.gf.escapeLL ep125 d53.le d77
  have d79 : f4 ≤ x 8 := I4.fI.boundL ef4 (le_refl (x 4)) d1.le
  have d80 : x 8 < pt125 := lt_of_lt_of_le d7 hp125.1
  have d81 : f4 < pt125 := lt_of_le_of_lt d79 d80
  have d82 : pt125 < pt125 := lt_of_lt_of_le d78 d81.le
  exact (lt_irrefl _) d82

/-- Order certificate for 34987AB6521. -/
theorem exclude3 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 3) (_eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 4) (_eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 9) (eg3 : g (x 3) = x 1)
    (ef4 : f (x 4) = x 8) (_eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 9)
    (ef6 : f (x 6) = x 10) (_eg6 : g (x 6) = x 8)
    (ef7 : f (x 7) = x 11) (_eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 6) (eg8 : g (x 8) = x 4)
    (_ef9 : f (x 9) = x 5) (eg9 : g (x 9) = x 3)
    (_ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 6)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 7) : False := by
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d1 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d1.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d2 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d2.le
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d3 : g7 ≤ x 4 := I7.gI.boundL eg8 d2.le (le_refl (x 8))
  have d4 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d5 : x 4 < x 6 := lt_of_lt_of_le d4 d1.le
  have d6 : g7 < x 6 := lt_of_le_of_lt d3 d5
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d7 : H7 ≤ x 8 := I7.hI.down s7
  have d8 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d9 : H7 < x 9 := lt_of_le_of_lt d7 d8
  have d10 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d11 : H7 < x 10 := lt_of_lt_of_le d9 d10.le
  have d12 : G7 < x 6 := I7.fg.escapeRR ef6 d6.le d11
  have d13 : pt109 < x 6 := lt_of_le_of_lt hp109.2 d12
  have d14 : f7 ≤ x 6 := I7.fI.boundL ef8 d2.le (le_refl (x 8))
  have d15 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d16 : x 6 < x 8 := lt_of_lt_of_le d15 d2.le
  have d17 : x 6 < x 9 := lt_of_lt_of_le d16 d8.le
  have d18 : f7 < x 9 := lt_of_le_of_lt d14 d17
  have d19 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d20 : x 9 < x 11 := lt_of_lt_of_le d10 d19.le
  have d21 : x 11 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d2.le
  have d22 : x 9 < F7 := lt_of_lt_of_le d20 d21
  have d23 : h7 ≤ x 3 := I7.gf.boundL eg9 d18.le d22.le
  have d24 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d25 : x 3 < x 5 := lt_of_lt_of_le d24 d4.le
  have d26 : h7 < x 5 := lt_of_le_of_lt d23 d25
  have d27 : x 5 < x 7 := lt_of_lt_of_le d1 d15.le
  have d28 : x 7 ≤ F5 := I5.fI.boundR ef5 (le_refl (x 5)) d1.le
  have d29 : x 5 < F5 := lt_of_lt_of_le d27 d28
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d30 : H5 ≤ x 6 := I5.hI.down s5
  have d31 : H5 < x 7 := lt_of_le_of_lt d30 d15
  have d32 : H5 < x 8 := lt_of_lt_of_le d31 d2.le
  have d33 : H5 < x 9 := lt_of_lt_of_le d32 d8.le
  have d34 : x 5 < f5 := I5.gf.escapeLR eg5 d29.le d33
  have d35 : h7 < f5 := lt_of_lt_of_le d26 d34.le
  have d36 : pt109 < x 5 := I5.fI.escapeLL ep109 d13.le d35
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d4.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d37 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d38 : f4 ≤ x 7 := I4.fI.boundL ef5 d4.le (le_refl (x 5))
  have d39 : f4 ≤ pt105 := le_trans d38 hp105.1
  have d40 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d4.le
  have d41 : pt105 ≤ F4 := le_trans hp105.2 d40
  have d42 : h4 ≤ g7 := I4.gf.boundL ep105 d39 d41
  have d43 : x 4 ≤ g7 := le_trans d37 d42
  have d44 : x 4 ≤ pt109 := le_trans d43 hp109.1
  have d45 : x 3 < x 6 := lt_of_lt_of_le d25 d1.le
  have d46 : x 3 < x 7 := lt_of_lt_of_le d45 d15.le
  have d47 : x 7 ≤ F4 := I4.fI.boundR ef5 d4.le (le_refl (x 5))
  have d48 : x 3 < F4 := lt_of_lt_of_le d46 d47
  have d49 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d50 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d51 : x 1 < x 3 := lt_of_lt_of_le d49 d50.le
  have d52 : x 1 < x 4 := lt_of_lt_of_le d51 d24.le
  have d53 : x 1 < h4 := lt_of_lt_of_le d52 d37
  have d54 : x 3 < f4 := I4.gf.escapeLL eg3 d48.le d53
  have d55 : h7 < f4 := lt_of_le_of_lt d23 d54
  have d56 : x 5 < pt109 := I4.fI.escapeRL ep109 d44 d55
  have d57 : pt109 < pt109 := lt_of_lt_of_le d36 d56.le
  exact (lt_irrefl _) d57

/-- Order certificate for 349AB852167. -/
theorem exclude4 {f g x} (c : Config f g x) (thin : Thin f g x)
    (_ef1 : f (x 1) = x 3) (_eg1 : g (x 1) = x 9)
    (ef2 : f (x 2) = x 4) (_eg2 : g (x 2) = x 8)
    (_ef3 : f (x 3) = x 9) (_eg3 : g (x 3) = x 1)
    (ef4 : f (x 4) = x 10) (eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 11) (eg5 : g (x 5) = x 7)
    (ef6 : f (x 6) = x 8) (eg6 : g (x 6) = x 10)
    (ef7 : f (x 7) = x 5) (_eg7 : g (x 7) = x 11)
    (ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 6)
    (_ef9 : f (x 9) = x 1) (eg9 : g (x 9) = x 3)
    (ef10 : f (x 10) = x 6) (eg10 : g (x 10) = x 4)
    (ef11 : f (x 11) = x 7) (eg11 : g (x 11) = x 5) : False := by
  have ux11 : x 11 ∈ J := c.unit 11 (by decide) (by decide)
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d1 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d1.le
  have uH4 : H4 ∈ J := inJ ux4 ux5 (c.mf.comp c.mg) I4.hI.high
  have d2 : g4 ≤ x 2 := I4.gI.boundL eg4 (le_refl (x 4)) d1.le
  have d3 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d4 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d5 : x 2 < x 4 := lt_of_lt_of_le d3 d4.le
  have d6 : x 2 < x 5 := lt_of_lt_of_le d5 d1.le
  have d7 : g4 < x 5 := lt_of_le_of_lt d2 d6
  have d8 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d9 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d10 : x 5 < x 7 := lt_of_lt_of_le d8 d9.le
  have d11 : x 7 ≤ G4 := I4.gI.boundR eg5 d1.le (le_refl (x 5))
  have d12 : x 5 < G4 := lt_of_lt_of_le d10 d11
  have d13 : x 11 ≤ H4 := I4.fg.boundR ef5 d7.le d12.le
  obtain ⟨fa1, Fa1, ga1, Ga1, ha1, Ha1, Ia1⟩ := c.frame ux11 uH4 d13
  have sa1 : ∀ t ∈ Icc (x 11) H4, (f ∘ g) t ≤ t := fun t ht => c.right t ⟨ht.1, ht.2.trans uH4.2⟩
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  have d14 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  obtain ⟨f10, F10, g10, G10, h10, H10, I10⟩ := c.frame ux10 ux11 d14.le
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have s10 : ∀ t ∈ Icc (x 10) (x 11), t ≤ (f ∘ g) t := c.sg 10 (by decide) (by decide)
  have d15 : x 10 ≤ h10 := I10.hI.up s10
  obtain ⟨pt73, hp73, ep73⟩ := I4.fI.low
  have d16 : g10 ≤ x 4 := I10.gI.boundL eg10 (le_refl (x 10)) d14.le
  have d17 : g10 ≤ pt73 := le_trans d16 hp73.1
  have d18 : x 5 ≤ G10 := I10.gI.boundR eg11 d14.le (le_refl (x 11))
  have d19 : pt73 ≤ G10 := le_trans hp73.2 d18
  have d20 : h10 ≤ f4 := I10.fg.boundL ep73 d17 d19
  have d21 : h10 ≤ pt82 := le_trans d20 hp82.1
  have d22 : x 10 ≤ pt82 := le_trans d15 d21
  have d23 : x 4 < x 6 := lt_of_lt_of_le d1 d8.le
  have d24 : x 4 < x 7 := lt_of_lt_of_le d23 d9.le
  have d25 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  have d26 : x 4 < x 8 := lt_of_lt_of_le d24 d25.le
  have d27 : g10 < x 8 := lt_of_le_of_lt d16 d26
  have d28 : x 2 < x 6 := lt_of_lt_of_le d6 d8.le
  have d29 : x 2 < x 7 := lt_of_lt_of_le d28 d9.le
  have d30 : x 2 < x 8 := lt_of_lt_of_le d29 d25.le
  have d31 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d32 : x 2 < x 9 := lt_of_lt_of_le d30 d31.le
  have d33 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d34 : x 2 < x 10 := lt_of_lt_of_le d32 d33.le
  have d35 : x 2 < h10 := lt_of_lt_of_le d34 d15
  have d36 : G10 < x 8 := I10.fg.escapeRL ef8 d27.le d35
  have d37 : g4 < x 6 := lt_of_le_of_lt d2 d28
  have d38 : x 6 < G4 := lt_of_lt_of_le d9 d11
  have d39 : x 8 ≤ H4 := I4.fg.boundR ef6 d37.le d38.le
  have d40 : G10 < H4 := lt_of_lt_of_le d36 d39
  have d41 : x 11 < pt82 := I10.gI.escapeRR ep82 d22 d40
  obtain ⟨pt74, hp74, ep74⟩ := I4.fI.high
  have d42 : x 2 < pt74 := lt_of_lt_of_le d5 hp74.1
  have d43 : g4 < pt74 := lt_of_le_of_lt d2 d42
  have d44 : pt74 < x 6 := lt_of_le_of_lt hp74.2 d8
  have d45 : pt74 < x 7 := lt_of_lt_of_le d44 d9.le
  have d46 : pt74 < G4 := lt_of_lt_of_le d45 d11
  have d47 : F4 ≤ H4 := I4.fg.boundR ep74 d43.le d46.le
  have d48 : pt82 ≤ H4 := le_trans hp82.2 d47
  have d49 : x 11 < H4 := lt_of_lt_of_le d41 d48
  have d50 : Ha1 < H4 := Ia1.hI.strictDown sa1 (thin _ uH4 (Or.inr d49))
  have d51 : fa1 ≤ x 7 := Ia1.fI.boundL ef11 (le_refl (x 11)) d13
  have d52 : x 7 < x 9 := lt_of_lt_of_le d25 d31.le
  have d53 : x 10 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d1.le
  have d54 : x 9 < F4 := lt_of_lt_of_le d33 d53
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d55 : x 4 ≤ h4 := I4.hI.up s4
  have d56 : x 3 < h4 := lt_of_lt_of_le d4 d55
  have d57 : x 9 < f4 := I4.gf.escapeLL eg9 d54.le d56
  have d58 : x 7 < f4 := lt_of_lt_of_le d52 d57.le
  have d59 : x 7 < pt82 := lt_of_lt_of_le d58 hp82.1
  have d60 : fa1 < pt82 := lt_of_le_of_lt d51 d59
  have d61 : g10 ≤ pt74 := le_trans d16 hp74.1
  have d62 : pt74 ≤ G10 := le_trans hp74.2 d18
  have d63 : F4 ≤ H10 := I10.fg.boundR ep74 d61 d62
  have d64 : pt82 ≤ H10 := le_trans hp82.2 d63
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d9.le
  obtain ⟨pt142, hp142, ep142⟩ := I10.gf.high
  have d65 : f6 ≤ x 5 := I6.fI.boundL ef7 d9.le (le_refl (x 7))
  have d66 : x 6 ≤ F10 := I10.fI.boundR ef10 (le_refl (x 10)) d14.le
  have d67 : x 5 < F10 := lt_of_lt_of_le d8 d66
  have d68 : x 7 < x 10 := lt_of_lt_of_le d52 d33.le
  have d69 : x 7 < h10 := lt_of_lt_of_le d68 d15
  have d70 : x 5 < f10 := I10.gf.escapeLL eg5 d67.le d69
  have d71 : f6 < f10 := lt_of_le_of_lt d65 d70
  have d72 : f6 < pt142 := lt_of_lt_of_le d71 hp142.1
  have d73 : f10 ≤ x 6 := I10.fI.boundL ef10 (le_refl (x 10)) d14.le
  have d74 : x 6 < x 8 := lt_of_lt_of_le d9 d25.le
  have d75 : f10 < x 8 := lt_of_le_of_lt d73 d74
  have d76 : x 6 < x 9 := lt_of_lt_of_le d74 d31.le
  have d77 : x 6 < x 10 := lt_of_lt_of_le d76 d33.le
  have d78 : x 6 < h10 := lt_of_lt_of_le d77 d15
  have d79 : F10 < x 8 := I10.gf.escapeRL eg8 d75.le d78
  have d80 : x 8 ≤ F6 := I6.fI.boundR ef6 (le_refl (x 6)) d9.le
  have d81 : F10 < F6 := lt_of_lt_of_le d79 d80
  have d82 : pt142 < F6 := lt_of_le_of_lt hp142.2 d81
  have d83 : H10 ≤ H6 := I6.gf.boundR ep142 d72.le d82.le
  have d84 : pt82 ≤ H6 := le_trans d64 d83
  obtain ⟨pt100, hp100, ep100⟩ := I6.fg.high
  obtain ⟨pt95, hp95, ep95⟩ := I6.gI.low
  have d85 : f10 ≤ pt95 := le_trans d73 hp95.1
  have d86 : x 7 ≤ F10 := I10.fI.boundR ef11 d14.le (le_refl (x 11))
  have d87 : pt95 ≤ F10 := le_trans hp95.2 d86
  have d88 : h10 ≤ g6 := I10.gf.boundL ep95 d85 d87
  have d89 : h10 ≤ pt100 := le_trans d88 hp100.1
  have d90 : x 10 ≤ pt100 := le_trans d15 d89
  have d91 : f10 < x 10 := lt_of_le_of_lt d73 d77
  have d92 : x 4 < x 9 := lt_of_lt_of_le d26 d31.le
  have d93 : x 4 < x 10 := lt_of_lt_of_le d92 d33.le
  have d94 : x 4 < h10 := lt_of_lt_of_le d93 d15
  have d95 : F10 < x 10 := I10.gf.escapeRL eg10 d91.le d94
  have d96 : f6 < x 6 := lt_of_le_of_lt d65 d8
  have d97 : x 6 < F6 := lt_of_lt_of_le d74 d80
  have d98 : x 10 ≤ H6 := I6.gf.boundR eg6 d96.le d97.le
  have d99 : F10 < H6 := lt_of_lt_of_le d95 d98
  have d100 : x 11 < pt100 := I10.fI.escapeRR ep100 d90 d99
  obtain ⟨pt96, hp96, ep96⟩ := I6.gI.high
  have d101 : f10 ≤ pt96 := le_trans d73 hp96.1
  have d102 : pt96 ≤ F10 := le_trans hp96.2 d86
  have d103 : G6 ≤ H10 := I10.gf.boundR ep96 d101 d102
  have d104 : pt100 ≤ H10 := le_trans hp100.2 d103
  obtain ⟨pt140, hp140, ep140⟩ := I10.fg.high
  have d105 : x 4 ≤ G10 := I10.gI.boundR eg10 (le_refl (x 10)) d14.le
  have d106 : x 2 < G10 := lt_of_lt_of_le d5 d105
  have d107 : x 2 < g10 := I10.fg.escapeLL ef2 d106.le d94
  have d108 : g4 < g10 := lt_of_le_of_lt d2 d107
  have d109 : g4 < pt140 := lt_of_lt_of_le d108 hp140.1
  have d110 : g10 < x 6 := lt_of_le_of_lt d16 d23
  have d111 : x 8 < x 10 := lt_of_lt_of_le d31 d33.le
  have d112 : x 8 < h10 := lt_of_lt_of_le d111 d15
  have d113 : G10 < x 6 := I10.fg.escapeRL ef6 d110.le d112
  have d114 : G10 < G4 := lt_of_lt_of_le d113 d38.le
  have d115 : pt140 < G4 := lt_of_le_of_lt hp140.2 d114
  have d116 : H10 ≤ H4 := I4.fg.boundR ep140 d109.le d115.le
  have d117 : pt100 ≤ H4 := le_trans d104 d116
  have d118 : H6 ≤ Fa1 := Ia1.fI.boundR ep100 d100.le d117
  have d119 : pt82 ≤ Fa1 := le_trans d84 d118
  have d120 : H4 ≤ Ha1 := Ia1.gf.boundR ep82 d60.le d119
  have d121 : Ha1 < Ha1 := lt_of_lt_of_le d50 d120
  exact (lt_irrefl _) d121

/-- Order certificate for 349AB856721. -/
theorem exclude5 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 3) (_eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 4) (eg2 : g (x 2) = x 10)
    (ef3 : f (x 3) = x 9) (eg3 : g (x 3) = x 1)
    (_ef4 : f (x 4) = x 10) (_eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 11) (eg5 : g (x 5) = x 7)
    (ef6 : f (x 6) = x 8) (_eg6 : g (x 6) = x 8)
    (_ef7 : f (x 7) = x 5) (_eg7 : g (x 7) = x 9)
    (_ef8 : f (x 8) = x 6) (_eg8 : g (x 8) = x 6)
    (ef9 : f (x 9) = x 7) (eg9 : g (x 9) = x 3)
    (ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 4)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 5) : False := by
  have ux2 : x 2 ∈ J := c.unit 2 (by decide) (by decide)
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  have d1 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  obtain ⟨f2, F2, g2, G2, h2, H2, I2⟩ := c.frame ux2 ux3 d1.le
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  have d2 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d2.le
  obtain ⟨pt129, hp129, ep129⟩ := I9.fg.low
  have d3 : g9 ≤ x 3 := I9.gI.boundL eg9 (le_refl (x 9)) d2.le
  have d4 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d5 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d6 : x 3 < x 5 := lt_of_lt_of_le d4 d5.le
  have d7 : g9 < x 5 := lt_of_le_of_lt d3 d6
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d8 : H9 ≤ x 10 := I9.hI.down s9
  have d9 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d10 : H9 < x 11 := lt_of_le_of_lt d8 d9
  have d11 : G9 < x 5 := I9.fg.escapeRR ef5 d7.le d10
  have d12 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d13 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d14 : x 5 < x 7 := lt_of_lt_of_le d12 d13.le
  have d15 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  have d16 : x 5 < x 8 := lt_of_lt_of_le d14 d15.le
  have d17 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d18 : x 5 < x 9 := lt_of_lt_of_le d16 d17.le
  have d19 : x 5 < x 10 := lt_of_lt_of_le d18 d2.le
  have d20 : x 10 ≤ G2 := I2.gI.boundR eg2 (le_refl (x 2)) d1.le
  have d21 : x 5 < G2 := lt_of_lt_of_le d19 d20
  have d22 : G9 < G2 := lt_of_lt_of_le d11 d21.le
  have d23 : pt129 < G2 := lt_of_le_of_lt hp129.2 d22
  have d24 : f9 ≤ x 2 := I9.fI.boundL ef10 d2.le (le_refl (x 10))
  have d25 : f9 < x 3 := lt_of_le_of_lt d24 d1
  have d26 : x 3 < x 6 := lt_of_lt_of_le d6 d12.le
  have d27 : x 3 < x 7 := lt_of_lt_of_le d26 d13.le
  have d28 : x 7 ≤ F9 := I9.fI.boundR ef9 (le_refl (x 9)) d2.le
  have d29 : x 3 < F9 := lt_of_lt_of_le d27 d28
  have d30 : h9 ≤ x 1 := I9.gf.boundL eg3 d25.le d29.le
  have d31 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have s2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ (f ∘ g) t := c.sg 2 (by decide) (by decide)
  have d32 : x 2 ≤ h2 := I2.hI.up s2
  have d33 : x 1 < h2 := lt_of_lt_of_le d31 d32
  have d34 : h9 < h2 := lt_of_le_of_lt d30 d33
  have d35 : pt129 < g2 := I2.fg.escapeLL ep129 d23.le d34
  have d36 : g2 ≤ x 1 := I2.gI.boundL eg3 d1.le (le_refl (x 3))
  have d37 : g2 < h2 := lt_of_le_of_lt d36 d33
  have d38 : pt129 < h2 := lt_of_lt_of_le d35 d37.le
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d12.le
  obtain ⟨pt89, hp89, ep89⟩ := I5.fg.low
  have d39 : x 1 < x 3 := lt_of_lt_of_le d31 d1.le
  have d40 : g2 < x 3 := lt_of_le_of_lt d36 d39
  have d41 : x 7 ≤ G5 := I5.gI.boundR eg5 (le_refl (x 5)) d12.le
  have d42 : x 3 < G5 := lt_of_lt_of_le d27 d41
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d43 : H5 ≤ x 6 := I5.hI.down s5
  have d44 : H5 < x 7 := lt_of_le_of_lt d43 d13
  have d45 : H5 < x 8 := lt_of_lt_of_le d44 d15.le
  have d46 : H5 < x 9 := lt_of_lt_of_le d45 d17.le
  have d47 : x 3 < g5 := I5.fg.escapeLR ef3 d42.le d46
  have d48 : g2 < g5 := lt_of_lt_of_le d40 d47.le
  have d49 : g2 < pt89 := lt_of_lt_of_le d48 hp89.1
  have d50 : g5 ≤ x 7 := I5.gI.boundL eg5 (le_refl (x 5)) d12.le
  have d51 : x 7 < x 9 := lt_of_lt_of_le d15 d17.le
  have d52 : g5 < x 9 := lt_of_le_of_lt d50 d51
  have d53 : G5 < x 9 := I5.fg.escapeRR ef9 d52.le d44
  have d54 : x 9 < G2 := lt_of_lt_of_le d2 d20
  have d55 : G5 < G2 := lt_of_lt_of_le d53 d54.le
  have d56 : pt89 < G2 := lt_of_le_of_lt hp89.2 d55
  have d57 : h2 ≤ h5 := I2.fg.boundL ep89 d49.le d56.le
  have d58 : pt129 < h5 := lt_of_lt_of_le d38 d57
  obtain ⟨pt125, hp125, ep125⟩ := I9.gI.low
  have d59 : f5 ≤ x 8 := I5.fI.boundL ef6 d12.le (le_refl (x 6))
  have d60 : x 8 < pt125 := lt_of_lt_of_le d17 hp125.1
  have d61 : f5 < pt125 := lt_of_le_of_lt d59 d60
  have d62 : pt125 < x 11 := lt_of_le_of_lt hp125.2 d9
  have d63 : x 11 ≤ F5 := I5.fI.boundR ef5 (le_refl (x 5)) d12.le
  have d64 : pt125 < F5 := lt_of_lt_of_le d62 d63
  have d65 : h5 ≤ g9 := I5.gf.boundL ep125 d61.le d64.le
  have d66 : h5 ≤ pt129 := le_trans d65 hp129.1
  have d67 : pt129 < pt129 := lt_of_lt_of_le d58 d66
  exact (lt_irrefl _) d67

/-- Order certificate for 34BA9852167. -/
theorem exclude7 {f g x} (c : Config f g x)
    (ef1 : f (x 1) = x 3) (eg1 : g (x 1) = x 9)
    (_ef2 : f (x 2) = x 4) (_eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 11) (eg3 : g (x 3) = x 1)
    (ef4 : f (x 4) = x 10) (_eg4 : g (x 4) = x 2)
    (ef5 : f (x 5) = x 9) (eg5 : g (x 5) = x 7)
    (ef6 : f (x 6) = x 8) (eg6 : g (x 6) = x 10)
    (_ef7 : f (x 7) = x 5) (_eg7 : g (x 7) = x 11)
    (_ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 6)
    (ef9 : f (x 9) = x 1) (eg9 : g (x 9) = x 5)
    (ef10 : f (x 10) = x 6) (eg10 : g (x 10) = x 4)
    (_ef11 : f (x 11) = x 7) (_eg11 : g (x 11) = x 3) : False := by
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d1 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d1.le
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have ux10 : x 10 ∈ J := c.unit 10 (by decide) (by decide)
  have d2 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  obtain ⟨f9, F9, g9, G9, h9, H9, I9⟩ := c.frame ux9 ux10 d2.le
  obtain ⟨pt126, hp126, ep126⟩ := I9.gI.high
  have d3 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d4 : x 5 ≤ G9 := I9.gI.boundR eg9 (le_refl (x 9)) d2.le
  have d5 : x 4 < G9 := lt_of_lt_of_le d3 d4
  have d6 : pt126 < x 10 := (Band.point eg10).escapeLR ep126 hp126.2 d5
  obtain ⟨pt91, hp91, ep91⟩ := I5.gf.low
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d7 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d7.le
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d8 : x 8 ≤ h8 := I8.hI.up s8
  obtain ⟨pt83, hp83, ep83⟩ := I5.fI.low
  have d9 : g8 ≤ x 5 := I8.gI.boundL eg9 d7.le (le_refl (x 9))
  have d10 : g8 ≤ pt83 := le_trans d9 hp83.1
  have d11 : x 6 ≤ G8 := I8.gI.boundR eg8 (le_refl (x 8)) d7.le
  have d12 : pt83 ≤ G8 := le_trans hp83.2 d11
  have d13 : h8 ≤ f5 := I8.fg.boundL ep83 d10 d12
  have d14 : h8 ≤ pt91 := le_trans d13 hp91.1
  have d15 : x 8 ≤ pt91 := le_trans d8 d14
  have d16 : g5 ≤ x 7 := I5.gI.boundL eg5 (le_refl (x 5)) d1.le
  have d17 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  have d18 : x 7 < x 9 := lt_of_lt_of_le d17 d7.le
  have d19 : g5 < x 9 := lt_of_le_of_lt d16 d18
  have d20 : x 10 ≤ G5 := I5.gI.boundR eg6 d1.le (le_refl (x 6))
  have d21 : x 9 < G5 := lt_of_lt_of_le d2 d20
  have d22 : h5 ≤ x 1 := I5.fg.boundL ef9 d19.le d21.le
  have d23 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d24 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d25 : x 1 < x 3 := lt_of_lt_of_le d23 d24.le
  have d26 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d27 : x 1 < x 4 := lt_of_lt_of_le d25 d26.le
  have d28 : x 1 < x 5 := lt_of_lt_of_le d27 d3.le
  have d29 : x 5 ≤ G8 := I8.gI.boundR eg9 d7.le (le_refl (x 9))
  have d30 : x 1 < G8 := lt_of_lt_of_le d28 d29
  have d31 : x 3 < x 5 := lt_of_lt_of_le d26 d3.le
  have d32 : x 3 < x 6 := lt_of_lt_of_le d31 d1.le
  have d33 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d34 : x 3 < x 7 := lt_of_lt_of_le d32 d33.le
  have d35 : x 3 < x 8 := lt_of_lt_of_le d34 d17.le
  have d36 : x 3 < h8 := lt_of_lt_of_le d35 d8
  have d37 : x 1 < g8 := I8.fg.escapeLL ef1 d30.le d36
  have d38 : h5 < g8 := lt_of_le_of_lt d22 d37
  have d39 : x 9 < pt91 := I8.gI.escapeRL ep91 d15 d38
  have d40 : h5 < x 3 := lt_of_le_of_lt d22 d25
  have d41 : x 4 ≤ G9 := I9.gI.boundR eg10 d2.le (le_refl (x 10))
  have d42 : x 3 < G9 := lt_of_lt_of_le d26 d41
  have s9 : ∀ t ∈ Icc (x 9) (x 10), (f ∘ g) t ≤ t := c.sg 9 (by decide) (by decide)
  have d43 : H9 ≤ x 10 := I9.hI.down s9
  have d44 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d45 : H9 < x 11 := lt_of_le_of_lt d43 d44
  have d46 : x 3 < g9 := I9.fg.escapeLR ef3 d42.le d45
  have d47 : h5 < g9 := lt_of_lt_of_le d40 d46.le
  have d48 : x 10 < pt91 := I9.gI.escapeRL ep91 d39.le d47
  have d49 : pt126 < pt91 := lt_of_lt_of_le d6 d48.le
  have d50 : pt126 < F5 := lt_of_lt_of_le d49 hp91.2
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d51 : H5 ≤ x 6 := I5.hI.down s5
  obtain ⟨pt129, hp129, ep129⟩ := I9.fg.low
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d3.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d52 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt125, hp125, ep125⟩ := I9.gI.low
  have d53 : f4 ≤ x 9 := I4.fI.boundL ef5 d3.le (le_refl (x 5))
  have d54 : f4 ≤ pt125 := le_trans d53 hp125.1
  have d55 : x 10 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d3.le
  have d56 : pt125 ≤ F4 := le_trans hp125.2 d55
  have d57 : h4 ≤ g9 := I4.gf.boundL ep125 d54 d56
  have d58 : x 4 ≤ g9 := le_trans d52 d57
  have d59 : x 4 ≤ pt129 := le_trans d58 hp129.1
  have d60 : f9 ≤ x 1 := I9.fI.boundL ef9 (le_refl (x 9)) d2.le
  have d61 : f9 < x 3 := lt_of_le_of_lt d60 d25
  have d62 : x 6 ≤ F9 := I9.fI.boundR ef10 d2.le (le_refl (x 10))
  have d63 : x 3 < F9 := lt_of_lt_of_le d32 d62
  have d64 : h9 ≤ x 1 := I9.gf.boundL eg3 d61.le d63.le
  have d65 : h9 < x 3 := lt_of_le_of_lt d64 d25
  have d66 : x 3 < x 9 := lt_of_lt_of_le d35 d7.le
  have d67 : x 9 ≤ F4 := I4.fI.boundR ef5 d3.le (le_refl (x 5))
  have d68 : x 3 < F4 := lt_of_lt_of_le d66 d67
  have d69 : x 1 < h4 := lt_of_lt_of_le d27 d52
  have d70 : x 3 < f4 := I4.gf.escapeLL eg3 d68.le d69
  have d71 : h9 < f4 := lt_of_lt_of_le d65 d70.le
  have d72 : x 5 < pt129 := I4.fI.escapeRL ep129 d59 d71
  have d73 : x 1 < x 6 := lt_of_lt_of_le d28 d1.le
  have d74 : x 1 < x 7 := lt_of_lt_of_le d73 d33.le
  have d75 : x 1 < x 8 := lt_of_lt_of_le d74 d17.le
  have d76 : x 8 ≤ F5 := I5.fI.boundR ef6 d1.le (le_refl (x 6))
  have d77 : x 1 < F5 := lt_of_lt_of_le d75 d76
  have d78 : H5 < x 7 := lt_of_le_of_lt d51 d33
  have d79 : H5 < x 8 := lt_of_lt_of_le d78 d17.le
  have d80 : H5 < x 9 := lt_of_lt_of_le d79 d7.le
  have d81 : x 1 < f5 := I5.gf.escapeLR eg1 d77.le d80
  have d82 : h9 < f5 := lt_of_le_of_lt d64 d81
  have d83 : x 6 < pt129 := I5.fI.escapeRL ep129 d72.le d82
  have d84 : H5 < pt129 := lt_of_le_of_lt d51 d83
  have d85 : H5 < G9 := lt_of_lt_of_le d84 hp129.2
  have d86 : pt126 < f5 := I5.gf.escapeLR ep126 d50.le d85
  have d87 : f5 ≤ x 8 := I5.fI.boundL ef6 d1.le (le_refl (x 6))
  have d88 : x 8 < pt126 := lt_of_lt_of_le d7 hp126.1
  have d89 : f5 < pt126 := lt_of_le_of_lt d87 d88
  have d90 : pt126 < pt126 := lt_of_lt_of_le d86 d89.le
  exact (lt_irrefl _) d90

/-- Order certificate for 56987AB4123. -/
theorem exclude13 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 9)
    (_ef2 : f (x 2) = x 6) (_eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 9) (_eg3 : g (x 3) = x 11)
    (ef4 : f (x 4) = x 8) (_eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 10) (_eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 11) (_eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 4)
    (_ef9 : f (x 9) = x 1) (_eg9 : g (x 9) = x 3)
    (_ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 6)
    (_ef11 : f (x 11) = x 3) (_eg11 : g (x 11) = x 7) : False := by
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d1 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d1.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d2 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d2.le
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d3 : g7 ≤ x 4 := I7.gI.boundL eg8 d2.le (le_refl (x 8))
  have d4 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d5 : x 4 < x 6 := lt_of_lt_of_le d4 d1.le
  have d6 : g7 < x 6 := lt_of_le_of_lt d3 d5
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d7 : H7 ≤ x 8 := I7.hI.down s7
  have d8 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d9 : H7 < x 9 := lt_of_le_of_lt d7 d8
  have d10 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d11 : H7 < x 10 := lt_of_lt_of_le d9 d10.le
  have d12 : G7 < x 6 := I7.fg.escapeRR ef6 d6.le d11
  have d13 : pt109 < x 6 := lt_of_le_of_lt hp109.2 d12
  have d14 : f7 ≤ x 4 := I7.fI.boundL ef8 d2.le (le_refl (x 8))
  have d15 : f7 < x 5 := lt_of_le_of_lt d14 d4
  have d16 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d17 : x 5 < x 7 := lt_of_lt_of_le d1 d16.le
  have d18 : x 5 < x 8 := lt_of_lt_of_le d17 d2.le
  have d19 : x 5 < x 9 := lt_of_lt_of_le d18 d8.le
  have d20 : x 5 < x 10 := lt_of_lt_of_le d19 d10.le
  have d21 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d22 : x 5 < x 11 := lt_of_lt_of_le d20 d21.le
  have d23 : x 11 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d2.le
  have d24 : x 5 < F7 := lt_of_lt_of_le d22 d23
  have d25 : h7 ≤ x 1 := I7.gf.boundL eg5 d15.le d24.le
  have d26 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d27 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d28 : x 1 < x 3 := lt_of_lt_of_le d26 d27.le
  have d29 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d30 : x 1 < x 4 := lt_of_lt_of_le d28 d29.le
  have d31 : x 1 < x 5 := lt_of_lt_of_le d30 d4.le
  have d32 : x 1 < x 6 := lt_of_lt_of_le d31 d1.le
  have d33 : x 1 < x 7 := lt_of_lt_of_le d32 d16.le
  have d34 : x 7 ≤ F5 := I5.fI.boundR ef5 (le_refl (x 5)) d1.le
  have d35 : x 1 < F5 := lt_of_lt_of_le d33 d34
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d36 : H5 ≤ x 6 := I5.hI.down s5
  have d37 : H5 < x 7 := lt_of_le_of_lt d36 d16
  have d38 : H5 < x 8 := lt_of_lt_of_le d37 d2.le
  have d39 : H5 < x 9 := lt_of_lt_of_le d38 d8.le
  have d40 : x 1 < f5 := I5.gf.escapeLR eg1 d35.le d39
  have d41 : h7 < f5 := lt_of_le_of_lt d25 d40
  have d42 : pt109 < x 5 := I5.fI.escapeLL ep109 d13.le d41
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d4.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d43 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d44 : f4 ≤ x 7 := I4.fI.boundL ef5 d4.le (le_refl (x 5))
  have d45 : f4 ≤ pt105 := le_trans d44 hp105.1
  have d46 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d4.le
  have d47 : pt105 ≤ F4 := le_trans hp105.2 d46
  have d48 : h4 ≤ g7 := I4.gf.boundL ep105 d45 d47
  have d49 : x 4 ≤ g7 := le_trans d43 d48
  have d50 : x 4 ≤ pt109 := le_trans d49 hp109.1
  have d51 : h7 < x 5 := lt_of_le_of_lt d25 d31
  have d52 : x 7 ≤ F4 := I4.fI.boundR ef5 d4.le (le_refl (x 5))
  have d53 : x 5 < F4 := lt_of_lt_of_le d17 d52
  have d54 : x 1 < h4 := lt_of_lt_of_le d30 d43
  have d55 : x 5 < f4 := I4.gf.escapeLL eg5 d53.le d54
  have d56 : h7 < f4 := lt_of_lt_of_le d51 d55.le
  have d57 : x 5 < pt109 := I4.fI.escapeRL ep109 d50 d56
  have d58 : pt109 < pt109 := lt_of_lt_of_le d42 d57.le
  exact (lt_irrefl _) d58

/-- Order certificate for 56987AB4321. -/
theorem exclude14 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 6) (_eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 9) (_eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 8) (_eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 10) (_eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 11) (_eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 4)
    (_ef9 : f (x 9) = x 3) (_eg9 : g (x 9) = x 3)
    (_ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 6)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 7) : False := by
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d1 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d1.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d2 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d2.le
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d3 : g7 ≤ x 4 := I7.gI.boundL eg8 d2.le (le_refl (x 8))
  have d4 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d5 : x 4 < x 6 := lt_of_lt_of_le d4 d1.le
  have d6 : g7 < x 6 := lt_of_le_of_lt d3 d5
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d7 : H7 ≤ x 8 := I7.hI.down s7
  have d8 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d9 : H7 < x 9 := lt_of_le_of_lt d7 d8
  have d10 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d11 : H7 < x 10 := lt_of_lt_of_le d9 d10.le
  have d12 : G7 < x 6 := I7.fg.escapeRR ef6 d6.le d11
  have d13 : pt109 < x 6 := lt_of_le_of_lt hp109.2 d12
  have d14 : f7 ≤ x 4 := I7.fI.boundL ef8 d2.le (le_refl (x 8))
  have d15 : f7 < x 5 := lt_of_le_of_lt d14 d4
  have d16 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d17 : x 5 < x 7 := lt_of_lt_of_le d1 d16.le
  have d18 : x 5 < x 8 := lt_of_lt_of_le d17 d2.le
  have d19 : x 5 < x 9 := lt_of_lt_of_le d18 d8.le
  have d20 : x 5 < x 10 := lt_of_lt_of_le d19 d10.le
  have d21 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d22 : x 5 < x 11 := lt_of_lt_of_le d20 d21.le
  have d23 : x 11 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d2.le
  have d24 : x 5 < F7 := lt_of_lt_of_le d22 d23
  have d25 : h7 ≤ x 1 := I7.gf.boundL eg5 d15.le d24.le
  have d26 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d27 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d28 : x 1 < x 3 := lt_of_lt_of_le d26 d27.le
  have d29 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d30 : x 1 < x 4 := lt_of_lt_of_le d28 d29.le
  have d31 : x 1 < x 5 := lt_of_lt_of_le d30 d4.le
  have d32 : x 1 < x 6 := lt_of_lt_of_le d31 d1.le
  have d33 : x 1 < x 7 := lt_of_lt_of_le d32 d16.le
  have d34 : x 7 ≤ F5 := I5.fI.boundR ef5 (le_refl (x 5)) d1.le
  have d35 : x 1 < F5 := lt_of_lt_of_le d33 d34
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d36 : H5 ≤ x 6 := I5.hI.down s5
  have d37 : H5 < x 7 := lt_of_le_of_lt d36 d16
  have d38 : H5 < x 8 := lt_of_lt_of_le d37 d2.le
  have d39 : H5 < x 9 := lt_of_lt_of_le d38 d8.le
  have d40 : H5 < x 10 := lt_of_lt_of_le d39 d10.le
  have d41 : H5 < x 11 := lt_of_lt_of_le d40 d21.le
  have d42 : x 1 < f5 := I5.gf.escapeLR eg1 d35.le d41
  have d43 : h7 < f5 := lt_of_le_of_lt d25 d42
  have d44 : pt109 < x 5 := I5.fI.escapeLL ep109 d13.le d43
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d4.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d45 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d46 : f4 ≤ x 7 := I4.fI.boundL ef5 d4.le (le_refl (x 5))
  have d47 : f4 ≤ pt105 := le_trans d46 hp105.1
  have d48 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d4.le
  have d49 : pt105 ≤ F4 := le_trans hp105.2 d48
  have d50 : h4 ≤ g7 := I4.gf.boundL ep105 d47 d49
  have d51 : x 4 ≤ g7 := le_trans d45 d50
  have d52 : x 4 ≤ pt109 := le_trans d51 hp109.1
  have d53 : h7 < x 5 := lt_of_le_of_lt d25 d31
  have d54 : x 7 ≤ F4 := I4.fI.boundR ef5 d4.le (le_refl (x 5))
  have d55 : x 5 < F4 := lt_of_lt_of_le d17 d54
  have d56 : x 1 < h4 := lt_of_lt_of_le d30 d45
  have d57 : x 5 < f4 := I4.gf.escapeLL eg5 d55.le d56
  have d58 : h7 < f4 := lt_of_lt_of_le d53 d57.le
  have d59 : x 5 < pt109 := I4.fI.escapeRL ep109 d52 d58
  have d60 : pt109 < pt109 := lt_of_lt_of_le d44 d59.le
  exact (lt_irrefl _) d60

/-- Order certificate for 56BA7894123. -/
theorem exclude15 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 9)
    (_ef2 : f (x 2) = x 6) (_eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 11) (_eg3 : g (x 3) = x 11)
    (ef4 : f (x 4) = x 10) (_eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 8) (_eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 4) (_eg8 : g (x 8) = x 6)
    (_ef9 : f (x 9) = x 1) (_eg9 : g (x 9) = x 7)
    (_ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 4)
    (_ef11 : f (x 11) = x 3) (_eg11 : g (x 11) = x 3) : False := by
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d1 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d1.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d2 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d2.le
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  obtain ⟨pt106, hp106, ep106⟩ := I7.gI.high
  have d3 : f5 ≤ x 7 := I5.fI.boundL ef5 (le_refl (x 5)) d1.le
  have d4 : f5 ≤ pt106 := le_trans d3 hp106.1
  have d5 : x 8 ≤ F5 := I5.fI.boundR ef6 d1.le (le_refl (x 6))
  have d6 : pt106 ≤ F5 := le_trans hp106.2 d5
  have d7 : G7 ≤ H5 := I5.gf.boundR ep106 d4 d6
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d8 : H5 ≤ x 6 := I5.hI.down s5
  have d9 : G7 ≤ x 6 := le_trans d7 d8
  have d10 : pt109 ≤ x 6 := le_trans hp109.2 d9
  have d11 : f7 ≤ x 4 := I7.fI.boundL ef8 d2.le (le_refl (x 8))
  have d12 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d13 : f7 < x 5 := lt_of_le_of_lt d11 d12
  have d14 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d15 : x 5 < x 7 := lt_of_lt_of_le d1 d14.le
  have d16 : x 5 < x 8 := lt_of_lt_of_le d15 d2.le
  have d17 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d18 : x 5 < x 9 := lt_of_lt_of_le d16 d17.le
  have d19 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d2.le
  have d20 : x 5 < F7 := lt_of_lt_of_le d18 d19
  have d21 : h7 ≤ x 1 := I7.gf.boundL eg5 d13.le d20.le
  have d22 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d23 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d24 : x 1 < x 3 := lt_of_lt_of_le d22 d23.le
  have d25 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d26 : x 1 < x 4 := lt_of_lt_of_le d24 d25.le
  have d27 : x 1 < x 5 := lt_of_lt_of_le d26 d12.le
  have d28 : x 1 < x 6 := lt_of_lt_of_le d27 d1.le
  have d29 : x 1 < x 7 := lt_of_lt_of_le d28 d14.le
  have d30 : x 7 ≤ F5 := I5.fI.boundR ef5 (le_refl (x 5)) d1.le
  have d31 : x 1 < F5 := lt_of_lt_of_le d29 d30
  have d32 : H5 < x 7 := lt_of_le_of_lt d8 d14
  have d33 : H5 < x 8 := lt_of_lt_of_le d32 d2.le
  have d34 : H5 < x 9 := lt_of_lt_of_le d33 d17.le
  have d35 : x 1 < f5 := I5.gf.escapeLR eg1 d31.le d34
  have d36 : h7 < f5 := lt_of_le_of_lt d21 d35
  have d37 : pt109 < x 5 := I5.fI.escapeLL ep109 d10 d36
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d12.le
  have d38 : x 5 ≤ G7 := I7.gI.boundR eg7 (le_refl (x 7)) d2.le
  have d39 : x 4 < G7 := lt_of_lt_of_le d12 d38
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d40 : H7 ≤ x 8 := I7.hI.down s7
  have d41 : H7 < x 9 := lt_of_le_of_lt d40 d17
  have d42 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d43 : H7 < x 10 := lt_of_lt_of_le d41 d42.le
  have d44 : x 4 < g7 := I7.fg.escapeLR ef4 d39.le d43
  have d45 : x 4 < pt109 := lt_of_lt_of_le d44 hp109.1
  have d46 : h7 < x 5 := lt_of_le_of_lt d21 d27
  have d47 : x 7 ≤ F4 := I4.fI.boundR ef5 d12.le (le_refl (x 5))
  have d48 : x 5 < F4 := lt_of_lt_of_le d15 d47
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d49 : x 4 ≤ h4 := I4.hI.up s4
  have d50 : x 1 < h4 := lt_of_lt_of_le d26 d49
  have d51 : x 5 < f4 := I4.gf.escapeLL eg5 d48.le d50
  have d52 : h7 < f4 := lt_of_lt_of_le d46 d51.le
  have d53 : x 5 < pt109 := I4.fI.escapeRL ep109 d45.le d52
  have d54 : pt109 < pt109 := lt_of_lt_of_le d37 d53.le
  exact (lt_irrefl _) d54

/-- Order certificate for 56BA7894321. -/
theorem exclude16 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 6) (_eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 11) (_eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 10) (_eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 8) (_eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 4) (_eg8 : g (x 8) = x 6)
    (_ef9 : f (x 9) = x 3) (_eg9 : g (x 9) = x 7)
    (_ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 4)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 3) : False := by
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d1 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d1.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d2 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d2.le
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  obtain ⟨pt106, hp106, ep106⟩ := I7.gI.high
  have d3 : f5 ≤ x 7 := I5.fI.boundL ef5 (le_refl (x 5)) d1.le
  have d4 : f5 ≤ pt106 := le_trans d3 hp106.1
  have d5 : x 8 ≤ F5 := I5.fI.boundR ef6 d1.le (le_refl (x 6))
  have d6 : pt106 ≤ F5 := le_trans hp106.2 d5
  have d7 : G7 ≤ H5 := I5.gf.boundR ep106 d4 d6
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d8 : H5 ≤ x 6 := I5.hI.down s5
  have d9 : G7 ≤ x 6 := le_trans d7 d8
  have d10 : pt109 ≤ x 6 := le_trans hp109.2 d9
  have d11 : f7 ≤ x 4 := I7.fI.boundL ef8 d2.le (le_refl (x 8))
  have d12 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d13 : f7 < x 5 := lt_of_le_of_lt d11 d12
  have d14 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  have d15 : x 5 < x 7 := lt_of_lt_of_le d1 d14.le
  have d16 : x 5 < x 8 := lt_of_lt_of_le d15 d2.le
  have d17 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d18 : x 5 < x 9 := lt_of_lt_of_le d16 d17.le
  have d19 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d2.le
  have d20 : x 5 < F7 := lt_of_lt_of_le d18 d19
  have d21 : h7 ≤ x 1 := I7.gf.boundL eg5 d13.le d20.le
  have d22 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d23 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d24 : x 1 < x 3 := lt_of_lt_of_le d22 d23.le
  have d25 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d26 : x 1 < x 4 := lt_of_lt_of_le d24 d25.le
  have d27 : x 1 < x 5 := lt_of_lt_of_le d26 d12.le
  have d28 : x 1 < x 6 := lt_of_lt_of_le d27 d1.le
  have d29 : x 1 < x 7 := lt_of_lt_of_le d28 d14.le
  have d30 : x 7 ≤ F5 := I5.fI.boundR ef5 (le_refl (x 5)) d1.le
  have d31 : x 1 < F5 := lt_of_lt_of_le d29 d30
  have d32 : H5 < x 7 := lt_of_le_of_lt d8 d14
  have d33 : H5 < x 8 := lt_of_lt_of_le d32 d2.le
  have d34 : H5 < x 9 := lt_of_lt_of_le d33 d17.le
  have d35 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d36 : H5 < x 10 := lt_of_lt_of_le d34 d35.le
  have d37 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d38 : H5 < x 11 := lt_of_lt_of_le d36 d37.le
  have d39 : x 1 < f5 := I5.gf.escapeLR eg1 d31.le d38
  have d40 : h7 < f5 := lt_of_le_of_lt d21 d39
  have d41 : pt109 < x 5 := I5.fI.escapeLL ep109 d10 d40
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d12.le
  have d42 : x 5 ≤ G7 := I7.gI.boundR eg7 (le_refl (x 7)) d2.le
  have d43 : x 4 < G7 := lt_of_lt_of_le d12 d42
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d44 : H7 ≤ x 8 := I7.hI.down s7
  have d45 : H7 < x 9 := lt_of_le_of_lt d44 d17
  have d46 : H7 < x 10 := lt_of_lt_of_le d45 d35.le
  have d47 : x 4 < g7 := I7.fg.escapeLR ef4 d43.le d46
  have d48 : x 4 < pt109 := lt_of_lt_of_le d47 hp109.1
  have d49 : h7 < x 5 := lt_of_le_of_lt d21 d27
  have d50 : x 7 ≤ F4 := I4.fI.boundR ef5 d12.le (le_refl (x 5))
  have d51 : x 5 < F4 := lt_of_lt_of_le d15 d50
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d52 : x 4 ≤ h4 := I4.hI.up s4
  have d53 : x 1 < h4 := lt_of_lt_of_le d26 d52
  have d54 : x 5 < f4 := I4.gf.escapeLL eg5 d51.le d53
  have d55 : h7 < f4 := lt_of_lt_of_le d49 d54.le
  have d56 : x 5 < pt109 := I4.fI.escapeRL ep109 d48.le d55
  have d57 : pt109 < pt109 := lt_of_lt_of_le d41 d56.le
  exact (lt_irrefl _) d57

/-- Order certificate for 9AB83456721. -/
theorem exclude19 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 9) (_eg1 : g (x 1) = x 11)
    (ef2 : f (x 2) = x 10) (_eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 11) (_eg3 : g (x 3) = x 5)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 3) (_eg5 : g (x 5) = x 7)
    (_ef6 : f (x 6) = x 4) (eg6 : g (x 6) = x 8)
    (_ef7 : f (x 7) = x 5) (eg7 : g (x 7) = x 9)
    (ef8 : f (x 8) = x 6) (eg8 : g (x 8) = x 4)
    (_ef9 : f (x 9) = x 7) (eg9 : g (x 9) = x 1)
    (ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 2)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 3) : False := by
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d1 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d1.le
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have d2 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d2.le
  obtain ⟨pt122, hp122, ep122⟩ := I8.gf.high
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d3 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d3.le
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d4 : x 6 ≤ h6 := I6.hI.up s6
  obtain ⟨pt113, hp113, ep113⟩ := I8.fI.low
  have d5 : g6 ≤ x 8 := I6.gI.boundL eg6 (le_refl (x 6)) d3.le
  have d6 : g6 ≤ pt113 := le_trans d5 hp113.1
  have d7 : x 9 ≤ G6 := I6.gI.boundR eg7 d3.le (le_refl (x 7))
  have d8 : pt113 ≤ G6 := le_trans hp113.2 d7
  have d9 : h6 ≤ f8 := I6.fg.boundL ep113 d6 d8
  have d10 : x 6 ≤ f8 := le_trans d4 d9
  have d11 : x 6 ≤ pt122 := le_trans d10 hp122.1
  have d12 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d13 : x 8 < x 10 := lt_of_lt_of_le d2 d12.le
  have d14 : g6 < x 10 := lt_of_le_of_lt d5 d13
  have d15 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d16 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d17 : x 2 < x 4 := lt_of_lt_of_le d15 d16.le
  have d18 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  have d19 : x 2 < x 5 := lt_of_lt_of_le d17 d18.le
  have d20 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d21 : x 2 < x 6 := lt_of_lt_of_le d19 d20.le
  have d22 : x 2 < h6 := lt_of_lt_of_le d21 d4
  have d23 : G6 < x 10 := I6.fg.escapeRL ef10 d14.le d22
  have d24 : g8 ≤ x 1 := I8.gI.boundL eg9 d2.le (le_refl (x 9))
  have d25 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d26 : g8 < x 2 := lt_of_le_of_lt d24 d25
  have d27 : x 4 ≤ G8 := I8.gI.boundR eg8 (le_refl (x 8)) d2.le
  have d28 : x 2 < G8 := lt_of_lt_of_le d17 d27
  have d29 : x 10 ≤ H8 := I8.fg.boundR ef2 d26.le d28.le
  have d30 : G6 < H8 := lt_of_lt_of_le d23 d29
  have d31 : x 7 < pt122 := I6.gI.escapeRR ep122 d11 d30
  have d32 : f8 ≤ x 6 := I8.fI.boundL ef8 (le_refl (x 8)) d2.le
  have d33 : x 6 < x 8 := lt_of_lt_of_le d3 d1.le
  have d34 : f8 < x 8 := lt_of_le_of_lt d32 d33
  have d35 : x 4 < x 6 := lt_of_lt_of_le d18 d20.le
  have d36 : x 4 < x 7 := lt_of_lt_of_le d35 d3.le
  have d37 : x 4 < x 8 := lt_of_lt_of_le d36 d1.le
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d38 : x 8 ≤ h8 := I8.hI.up s8
  have d39 : x 4 < h8 := lt_of_lt_of_le d37 d38
  have d40 : F8 < x 8 := I8.gf.escapeRL eg8 d34.le d39
  have d41 : pt122 < x 8 := lt_of_le_of_lt hp122.2 d40
  have d42 : H8 ≤ G7 := I7.gI.boundR ep122 d31.le d41.le
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d18.le
  obtain ⟨pt80, hp80, ep80⟩ := I4.fg.high
  have d43 : g7 ≤ x 4 := I7.gI.boundL eg8 d1.le (le_refl (x 8))
  have d44 : g7 < x 5 := lt_of_le_of_lt d43 d18
  have d45 : x 6 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d18.le
  have d46 : x 5 < G4 := lt_of_lt_of_le d20 d45
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d47 : x 4 ≤ h4 := I4.hI.up s4
  have d48 : x 3 < h4 := lt_of_lt_of_le d16 d47
  have d49 : x 5 < g4 := I4.fg.escapeLL ef5 d46.le d48
  have d50 : g7 < g4 := lt_of_lt_of_le d44 d49.le
  have d51 : g7 < pt80 := lt_of_lt_of_le d50 hp80.1
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d52 : H7 ≤ x 8 := I7.hI.down s7
  have d53 : H7 < x 9 := lt_of_le_of_lt d52 d2
  have d54 : f4 ≤ x 3 := I4.fI.boundL ef5 d18.le (le_refl (x 5))
  have d55 : x 3 < x 5 := lt_of_lt_of_le d16 d18.le
  have d56 : x 3 < x 6 := lt_of_lt_of_le d55 d20.le
  have d57 : x 3 < x 7 := lt_of_lt_of_le d56 d3.le
  have d58 : f4 < x 7 := lt_of_le_of_lt d54 d57
  have d59 : x 8 ≤ F4 := I4.fI.boundR ef4 (le_refl (x 4)) d18.le
  have d60 : x 7 < F4 := lt_of_lt_of_le d1 d59
  have d61 : x 9 ≤ H4 := I4.gf.boundR eg7 d58.le d60.le
  have d62 : H7 < H4 := lt_of_lt_of_le d53 d61
  have d63 : G7 < pt80 := I7.fg.escapeRR ep80 d51.le d62
  have d64 : g4 ≤ x 6 := I4.gI.boundL eg4 (le_refl (x 4)) d18.le
  have d65 : x 6 < x 9 := lt_of_lt_of_le d33 d2.le
  have d66 : x 6 < x 10 := lt_of_lt_of_le d65 d12.le
  have d67 : g4 < x 10 := lt_of_le_of_lt d64 d66
  have d68 : x 2 < h4 := lt_of_lt_of_le d17 d47
  have d69 : G4 < x 10 := I4.fg.escapeRL ef10 d67.le d68
  have d70 : G4 < H8 := lt_of_lt_of_le d69 d29
  have d71 : pt80 < H8 := lt_of_le_of_lt hp80.2 d70
  have d72 : G7 < H8 := lt_of_lt_of_le d63 d71.le
  have d73 : H8 < H8 := lt_of_le_of_lt d42 d72
  exact (lt_irrefl _) d73

/-- Order certificate for BA567894321. -/
theorem exclude20 {f g x} (c : Config f g x)
    (_ef1 : f (x 1) = x 11) (_eg1 : g (x 1) = x 11)
    (_ef2 : f (x 2) = x 10) (_eg2 : g (x 2) = x 10)
    (_ef3 : f (x 3) = x 5) (_eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 6) (eg4 : g (x 4) = x 8)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 3)
    (ef6 : f (x 6) = x 8) (eg6 : g (x 6) = x 4)
    (ef7 : f (x 7) = x 9) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 4) (eg8 : g (x 8) = x 6)
    (_ef9 : f (x 9) = x 3) (_eg9 : g (x 9) = x 7)
    (_ef10 : f (x 10) = x 2) (_eg10 : g (x 10) = x 2)
    (_ef11 : f (x 11) = x 1) (_eg11 : g (x 11) = x 1) : False := by
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d1 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d1.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d2 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d2.le
  obtain ⟨pt105, hp105, ep105⟩ := I7.gI.low
  have d3 : g7 ≤ x 5 := I7.gI.boundL eg7 (le_refl (x 7)) d2.le
  have d4 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  have d5 : g7 < x 6 := lt_of_le_of_lt d3 d4
  have d6 : pt105 < x 8 := (Band.point eg8).escapeLL ep105 hp105.2 d5
  obtain ⟨pt82, hp82, ep82⟩ := I4.gf.high
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d7 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d7.le
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d8 : x 6 ≤ h6 := I6.hI.up s6
  obtain ⟨pt73, hp73, ep73⟩ := I4.fI.low
  have d9 : g6 ≤ x 4 := I6.gI.boundL eg6 (le_refl (x 6)) d7.le
  have d10 : g6 ≤ pt73 := le_trans d9 hp73.1
  have d11 : x 5 ≤ G6 := I6.gI.boundR eg7 d7.le (le_refl (x 7))
  have d12 : pt73 ≤ G6 := le_trans hp73.2 d11
  have d13 : h6 ≤ f4 := I6.fg.boundL ep73 d10 d12
  have d14 : h6 ≤ pt82 := le_trans d13 hp82.1
  have d15 : x 6 ≤ pt82 := le_trans d8 d14
  have d16 : x 4 < x 6 := lt_of_lt_of_le d1 d4.le
  have d17 : x 4 < x 7 := lt_of_lt_of_le d16 d7.le
  have d18 : x 4 < x 8 := lt_of_lt_of_le d17 d2.le
  have d19 : g6 < x 8 := lt_of_le_of_lt d9 d18
  have d20 : x 4 < h6 := lt_of_lt_of_le d16 d8
  have d21 : G6 < x 8 := I6.fg.escapeRL ef8 d19.le d20
  have d22 : g4 ≤ x 3 := I4.gI.boundL eg5 d1.le (le_refl (x 5))
  have d23 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d24 : x 3 < x 5 := lt_of_lt_of_le d23 d1.le
  have d25 : x 3 < x 6 := lt_of_lt_of_le d24 d4.le
  have d26 : g4 < x 6 := lt_of_le_of_lt d22 d25
  have d27 : x 6 < x 8 := lt_of_lt_of_le d7 d2.le
  have d28 : x 8 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d1.le
  have d29 : x 6 < G4 := lt_of_lt_of_le d27 d28
  have d30 : x 8 ≤ H4 := I4.fg.boundR ef6 d26.le d29.le
  have d31 : G6 < H4 := lt_of_lt_of_le d21 d30
  have d32 : x 7 < pt82 := I6.gI.escapeRR ep82 d15 d31
  have d33 : x 5 < x 7 := lt_of_lt_of_le d4 d7.le
  have d34 : g7 < x 7 := lt_of_le_of_lt d3 d33
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d35 : H7 ≤ x 8 := I7.hI.down s7
  have d36 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  have d37 : H7 < x 9 := lt_of_le_of_lt d35 d36
  have d38 : G7 < x 7 := I7.fg.escapeRR ef7 d34.le d37
  have d39 : g4 < x 5 := lt_of_le_of_lt d22 d24
  have d40 : x 5 < x 8 := lt_of_lt_of_le d33 d2.le
  have d41 : x 5 < G4 := lt_of_lt_of_le d40 d28
  have d42 : x 7 ≤ H4 := I4.fg.boundR ef5 d39.le d41.le
  have d43 : G7 < H4 := lt_of_lt_of_le d38 d42
  have d44 : x 8 < pt82 := I7.gI.escapeRR ep82 d32.le d43
  have d45 : pt105 < pt82 := lt_of_lt_of_le d6 d44.le
  have d46 : pt105 < F4 := lt_of_lt_of_le d45 hp82.2
  obtain ⟨pt109, hp109, ep109⟩ := I7.fg.low
  have d47 : x 7 < G4 := lt_of_lt_of_le d2 d28
  have d48 : G7 < G4 := lt_of_lt_of_le d38 d47.le
  have d49 : pt109 < G4 := lt_of_le_of_lt hp109.2 d48
  have d50 : f7 ≤ x 4 := I7.fI.boundL ef8 d2.le (le_refl (x 8))
  have d51 : f7 < x 5 := lt_of_le_of_lt d50 d1
  have d52 : x 5 < x 9 := lt_of_lt_of_le d40 d36.le
  have d53 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d2.le
  have d54 : x 5 < F7 := lt_of_lt_of_le d52 d53
  have d55 : h7 ≤ x 3 := I7.gf.boundL eg5 d51.le d54.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d56 : x 4 ≤ h4 := I4.hI.up s4
  have d57 : x 3 < h4 := lt_of_lt_of_le d23 d56
  have d58 : h7 < h4 := lt_of_le_of_lt d55 d57
  have d59 : pt109 < g4 := I4.fg.escapeLL ep109 d49.le d58
  have d60 : g4 < h4 := lt_of_le_of_lt d22 d57
  have d61 : pt109 < h4 := lt_of_lt_of_le d59 d60.le
  have d62 : g7 < h4 := lt_of_le_of_lt hp109.1 d61
  have d63 : pt105 < f4 := I4.gf.escapeLL ep105 d46.le d62
  have d64 : f4 ≤ x 6 := I4.fI.boundL ef4 (le_refl (x 4)) d1.le
  have d65 : x 6 < pt105 := lt_of_lt_of_le d7 hp105.1
  have d66 : f4 < pt105 := lt_of_le_of_lt d64 d65
  have d67 : pt105 < pt105 := lt_of_lt_of_le d63 d66.le
  exact (lt_irrefl _) d67

end ElevenCrossing
