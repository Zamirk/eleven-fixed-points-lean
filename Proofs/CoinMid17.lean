import Agreement

/-!
Interval comparison certificate on the four central gaps, case B.
A coincidence in this region must be one of its endpoints.
-/
namespace ElevenCrossing.Coincidence
open Set

set_option maxHeartbeats 8500000
set_option maxRecDepth 22000

theorem middle17 {f g x} (c : Config f g x) (_thin : Thin f g x)
    (r : Realizes f g x [7, 6, 5, 8, 11, 10, 9, 4, 1, 2, 3]) :
    ∀ z ∈ Icc (x 4) (x 8), f z = g z → z = x 4 ∨ z = x 8 := by
  have ef3 : f (x 3) = x 5 := (r 3 (by decide) (by decide)).1
  have ef4 : f (x 4) = x 8 := (r 4 (by decide) (by decide)).1
  have eg4 : g (x 4) = x 8 := (r 4 (by decide) (by decide)).2
  have eg5 : g (x 5) = x 3 := (r 5 (by decide) (by decide)).2
  have ef6 : f (x 6) = x 10 := (r 6 (by decide) (by decide)).1
  have eg6 : g (x 6) = x 2 := (r 6 (by decide) (by decide)).2
  have ef7 : f (x 7) = x 9 := (r 7 (by decide) (by decide)).1
  have eg7 : g (x 7) = x 1 := (r 7 (by decide) (by decide)).2
  have ef8 : f (x 8) = x 4 := (r 8 (by decide) (by decide)).1
  have eg8 : g (x 8) = x 4 := (r 8 (by decide) (by decide)).2
  have eg9 : g (x 9) = x 7 := (r 9 (by decide) (by decide)).2
  have ux4 : x 4 ∈ J := c.unit 4 (by decide) (by decide)
  have ux5 : x 5 ∈ J := c.unit 5 (by decide) (by decide)
  have d1 : x 4 < x 5 := c.xs (show 4 < 5 by decide)
  obtain ⟨f4, F4, g4, G4, h4, H4, I4⟩ := c.frame ux4 ux5 d1.le
  have ux6 : x 6 ∈ J := c.unit 6 (by decide) (by decide)
  have d2 : x 5 < x 6 := c.xs (show 5 < 6 by decide)
  obtain ⟨f5, F5, g5, G5, h5, H5, I5⟩ := c.frame ux5 ux6 d2.le
  have ux7 : x 7 ∈ J := c.unit 7 (by decide) (by decide)
  have d3 : x 6 < x 7 := c.xs (show 6 < 7 by decide)
  obtain ⟨f6, F6, g6, G6, h6, H6, I6⟩ := c.frame ux6 ux7 d3.le
  have ux8 : x 8 ∈ J := c.unit 8 (by decide) (by decide)
  have d4 : x 7 < x 8 := c.xs (show 7 < 8 by decide)
  obtain ⟨f7, F7, g7, G7, h7, H7, I7⟩ := c.frame ux7 ux8 d4.le
  have ux9 : x 9 ∈ J := c.unit 9 (by decide) (by decide)
  have d5 : x 8 < x 9 := c.xs (show 8 < 9 by decide)
  obtain ⟨f8, F8, g8, G8, h8, H8, I8⟩ := c.frame ux8 ux9 d5.le
  have s8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ (f ∘ g) t := c.sg 8 (by decide) (by decide)
  have d6 : x 8 ≤ h8 := I8.hI.up s8
  obtain ⟨pt73, hp73, ep73⟩ := I4.fI.low
  have d7 : g8 ≤ x 4 := I8.gI.boundL eg8 (le_refl (x 8)) d5.le
  have d8 : g8 ≤ pt73 := le_trans d7 hp73.1
  have d9 : pt73 < x 6 := lt_of_le_of_lt hp73.2 d2
  have d10 : pt73 < x 7 := lt_of_lt_of_le d9 d3.le
  have d11 : x 7 ≤ G8 := I8.gI.boundR eg9 d5.le (le_refl (x 9))
  have d12 : pt73 < G8 := lt_of_lt_of_le d10 d11
  have d13 : h8 ≤ f4 := I8.fg.boundL ep73 d8 d12.le
  have d14 : x 8 ≤ f4 := le_trans d6 d13
  obtain ⟨pt76, hp76, ep76⟩ := I4.gI.high
  have d15 : f7 ≤ x 4 := I7.fI.boundL ef8 d4.le (le_refl (x 8))
  have d16 : f7 ≤ pt76 := le_trans d15 hp76.1
  have d17 : pt76 < x 6 := lt_of_le_of_lt hp76.2 d2
  have d18 : pt76 < x 7 := lt_of_lt_of_le d17 d3.le
  have d19 : pt76 < x 8 := lt_of_lt_of_le d18 d4.le
  have d20 : pt76 < x 9 := lt_of_lt_of_le d19 d5.le
  have d21 : x 9 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d4.le
  have d22 : pt76 < F7 := lt_of_lt_of_le d20 d21
  have d23 : G4 ≤ H7 := I7.gf.boundR ep76 d16 d22.le
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d24 : H7 ≤ x 8 := I7.hI.down s7
  have d25 : G4 ≤ x 8 := le_trans d23 d24
  have d26 : g5 ≤ x 2 := I5.gI.boundL eg6 d2.le (le_refl (x 6))
  have d27 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d28 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d29 : x 2 < x 4 := lt_of_lt_of_le d27 d28.le
  have d30 : g5 < x 4 := lt_of_le_of_lt d26 d29
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d31 : H5 ≤ x 6 := I5.hI.down s5
  have d32 : H5 < x 7 := lt_of_le_of_lt d31 d3
  have d33 : H5 < x 8 := lt_of_lt_of_le d32 d4.le
  have d34 : G5 < x 4 := I5.fg.escapeRR ef4 d30.le d33
  have d35 : x 4 < x 6 := lt_of_lt_of_le d1 d2.le
  have d36 : x 4 < x 7 := lt_of_lt_of_le d35 d3.le
  have d37 : x 4 < x 8 := lt_of_lt_of_le d36 d4.le
  have d38 : x 4 < x 9 := lt_of_lt_of_le d37 d5.le
  have d39 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d40 : x 4 < x 10 := lt_of_lt_of_le d38 d39.le
  have d41 : x 10 ≤ F5 := I5.fI.boundR ef6 d2.le (le_refl (x 6))
  have d42 : x 4 < F5 := lt_of_lt_of_le d40 d41
  have d43 : x 4 < f5 := I5.gf.escapeLR eg4 d42.le d33
  have d44 : G5 < f5 := lt_of_lt_of_le d34 d43.le
  have d45 : g6 ≤ x 1 := I6.gI.boundL eg7 d3.le (le_refl (x 7))
  have d46 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d47 : x 1 < x 3 := lt_of_lt_of_le d46 d27.le
  have d48 : g6 < x 3 := lt_of_le_of_lt d45 d47
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d49 : x 6 ≤ h6 := I6.hI.up s6
  have d50 : x 5 < h6 := lt_of_lt_of_le d2 d49
  have d51 : G6 < x 3 := I6.fg.escapeRL ef3 d48.le d50
  have d52 : x 3 < x 5 := lt_of_lt_of_le d28 d1.le
  have d53 : G6 < x 5 := lt_of_lt_of_le d51 d52.le
  have d54 : x 5 < x 7 := lt_of_lt_of_le d2 d3.le
  have d55 : x 5 < x 8 := lt_of_lt_of_le d54 d4.le
  have d56 : x 5 < x 9 := lt_of_lt_of_le d55 d5.le
  have d57 : x 9 ≤ F6 := I6.fI.boundR ef7 d3.le (le_refl (x 7))
  have d58 : x 5 < F6 := lt_of_lt_of_le d56 d57
  have d59 : x 3 < x 6 := lt_of_lt_of_le d52 d2.le
  have d60 : x 3 < h6 := lt_of_lt_of_le d59 d49
  have d61 : x 5 < f6 := I6.gf.escapeLL eg5 d58.le d60
  have d62 : G6 < f6 := lt_of_lt_of_le d53 d61.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d63 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt103, hp103, ep103⟩ := I7.fI.low
  have d64 : g4 ≤ x 3 := I4.gI.boundL eg5 d1.le (le_refl (x 5))
  have d65 : x 3 < x 7 := lt_of_lt_of_le d59 d3.le
  have d66 : x 3 < pt103 := lt_of_lt_of_le d65 hp103.1
  have d67 : g4 < pt103 := lt_of_le_of_lt d64 d66
  have d68 : x 8 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d1.le
  have d69 : pt103 ≤ G4 := le_trans hp103.2 d68
  have d70 : h4 ≤ f7 := I4.fg.boundL ep103 d67.le d69
  have d71 : x 4 ≤ f7 := le_trans d63 d70
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  obtain ⟨f3, F3, g3, G3, h3, H3, I3⟩ := c.frame ux3 ux4 d28.le
  obtain ⟨pt106, hp106, ep106⟩ := I7.gI.high
  have d72 : f3 ≤ x 5 := I3.fI.boundL ef3 (le_refl (x 3)) d28.le
  have d73 : x 5 < pt106 := lt_of_lt_of_le d54 hp106.1
  have d74 : f3 < pt106 := lt_of_le_of_lt d72 d73
  have d75 : x 8 ≤ F3 := I3.fI.boundR ef4 d28.le (le_refl (x 4))
  have d76 : pt106 ≤ F3 := le_trans hp106.2 d75
  have d77 : G7 ≤ H3 := I3.gf.boundR ep106 d74.le d76
  have s3 : ∀ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ t := c.sg 3 (by decide) (by decide)
  have d78 : H3 ≤ x 4 := I3.hI.down s3
  have d79 : G7 ≤ x 4 := le_trans d77 d78
  intro z hz eq
  rcases le_total z (x 5) with l | l
  · have zz : f z = x 8 := le_antisymm
      (eq.trans_le (le_trans (I4.gI.boundR (t := z) rfl hz.1 l) d25))
      (le_trans d14 (I4.fI.boundL (t := z) rfl hz.1 l))
    have s : z ≤ f (g z) := c.sg 4 (by decide) (by decide) z ⟨hz.1,l⟩
    rw [← eq,zz,ef8] at s
    exact Or.inl (le_antisymm s hz.1)
  rcases le_total z (x 6) with m | m
  · have s : g z < f z := lt_of_le_of_lt (I5.gI.boundR (t := z) rfl l m)
      (lt_of_lt_of_le d44 (I5.fI.boundL (t := z) rfl l m))
    exact (s.ne eq.symm).elim
  rcases le_total z (x 7) with n | n
  · have s : g z < f z := lt_of_le_of_lt (I6.gI.boundR (t := z) rfl m n)
      (lt_of_lt_of_le d62 (I6.fI.boundL (t := z) rfl m n))
    exact (s.ne eq.symm).elim
  · have zz : f z = x 4 := le_antisymm
      (eq.trans_le (le_trans (I7.gI.boundR (t := z) rfl n hz.2) d79))
      (le_trans d71 (I7.fI.boundL (t := z) rfl n hz.2))
    have s : f (g z) ≤ z := c.sg 7 (by decide) (by decide) z ⟨n,hz.2⟩
    rw [← eq,zz,ef4] at s
    exact Or.inr (le_antisymm hz.2 s)

end ElevenCrossing.Coincidence
