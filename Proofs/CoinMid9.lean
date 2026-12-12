import Agreement

/-!
Interval comparison certificate on the four central gaps, case A.
A coincidence in this region must be one of its endpoints.
-/
namespace ElevenCrossing.Coincidence
open Set

set_option maxHeartbeats 8500000
set_option maxRecDepth 22000

theorem middle9 {f g x} (c : Config f g x) (_thin : Thin f g x)
    (r : Realizes f g x [5, 6, 7, 8, 9, 10, 11, 4, 1, 2, 3]) :
    ∀ z ∈ Icc (x 4) (x 8), f z = g z → z = x 4 ∨ z = x 8 := by
  have ef3 : f (x 3) = x 7 := (r 3 (by decide) (by decide)).1
  have eg3 : g (x 3) = x 11 := (r 3 (by decide) (by decide)).2
  have ef4 : f (x 4) = x 8 := (r 4 (by decide) (by decide)).1
  have eg4 : g (x 4) = x 8 := (r 4 (by decide) (by decide)).2
  have ef5 : f (x 5) = x 9 := (r 5 (by decide) (by decide)).1
  have eg5 : g (x 5) = x 1 := (r 5 (by decide) (by decide)).2
  have ef6 : f (x 6) = x 10 := (r 6 (by decide) (by decide)).1
  have eg6 : g (x 6) = x 2 := (r 6 (by decide) (by decide)).2
  have ef7 : f (x 7) = x 11 := (r 7 (by decide) (by decide)).1
  have ef8 : f (x 8) = x 4 := (r 8 (by decide) (by decide)).1
  have eg8 : g (x 8) = x 4 := (r 8 (by decide) (by decide)).2
  have eg9 : g (x 9) = x 5 := (r 9 (by decide) (by decide)).2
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
  have d9 : x 5 ≤ G8 := I8.gI.boundR eg9 d5.le (le_refl (x 9))
  have d10 : pt73 ≤ G8 := le_trans hp73.2 d9
  have d11 : h8 ≤ f4 := I8.fg.boundL ep73 d8 d10
  have d12 : x 8 ≤ f4 := le_trans d6 d11
  obtain ⟨pt76, hp76, ep76⟩ := I4.gI.high
  have d13 : f7 ≤ x 4 := I7.fI.boundL ef8 d4.le (le_refl (x 8))
  have d14 : f7 ≤ pt76 := le_trans d13 hp76.1
  have d15 : pt76 < x 6 := lt_of_le_of_lt hp76.2 d2
  have d16 : pt76 < x 7 := lt_of_lt_of_le d15 d3.le
  have d17 : pt76 < x 8 := lt_of_lt_of_le d16 d4.le
  have d18 : pt76 < x 9 := lt_of_lt_of_le d17 d5.le
  have d19 : x 9 < x 10 := c.xs (show 9 < 10 by decide)
  have d20 : pt76 < x 10 := lt_of_lt_of_le d18 d19.le
  have d21 : x 10 < x 11 := c.xs (show 10 < 11 by decide)
  have d22 : pt76 < x 11 := lt_of_lt_of_le d20 d21.le
  have d23 : x 11 ≤ F7 := I7.fI.boundR ef7 (le_refl (x 7)) d4.le
  have d24 : pt76 < F7 := lt_of_lt_of_le d22 d23
  have d25 : G4 ≤ H7 := I7.gf.boundR ep76 d14 d24.le
  have s7 : ∀ t ∈ Icc (x 7) (x 8), (f ∘ g) t ≤ t := c.sg 7 (by decide) (by decide)
  have d26 : H7 ≤ x 8 := I7.hI.down s7
  have d27 : G4 ≤ x 8 := le_trans d25 d26
  have d28 : g5 ≤ x 1 := I5.gI.boundL eg5 (le_refl (x 5)) d2.le
  have d29 : x 1 < x 2 := c.xs (show 1 < 2 by decide)
  have d30 : x 2 < x 3 := c.xs (show 2 < 3 by decide)
  have d31 : x 1 < x 3 := lt_of_lt_of_le d29 d30.le
  have d32 : g5 < x 3 := lt_of_le_of_lt d28 d31
  have s5 : ∀ t ∈ Icc (x 5) (x 6), (f ∘ g) t ≤ t := c.sg 5 (by decide) (by decide)
  have d33 : H5 ≤ x 6 := I5.hI.down s5
  have d34 : H5 < x 7 := lt_of_le_of_lt d33 d3
  have d35 : G5 < x 3 := I5.fg.escapeRR ef3 d32.le d34
  have d36 : x 3 < x 4 := c.xs (show 3 < 4 by decide)
  have d37 : x 3 < x 5 := lt_of_lt_of_le d36 d1.le
  have d38 : x 3 < x 6 := lt_of_lt_of_le d37 d2.le
  have d39 : x 3 < x 7 := lt_of_lt_of_le d38 d3.le
  have d40 : x 3 < x 8 := lt_of_lt_of_le d39 d4.le
  have d41 : x 3 < x 9 := lt_of_lt_of_le d40 d5.le
  have d42 : x 9 ≤ F5 := I5.fI.boundR ef5 (le_refl (x 5)) d2.le
  have d43 : x 3 < F5 := lt_of_lt_of_le d41 d42
  have d44 : H5 < x 8 := lt_of_lt_of_le d34 d4.le
  have d45 : H5 < x 9 := lt_of_lt_of_le d44 d5.le
  have d46 : H5 < x 10 := lt_of_lt_of_le d45 d19.le
  have d47 : H5 < x 11 := lt_of_lt_of_le d46 d21.le
  have d48 : x 3 < f5 := I5.gf.escapeLR eg3 d43.le d47
  have d49 : G5 < f5 := lt_of_lt_of_le d35 d48.le
  have d50 : g6 ≤ x 2 := I6.gI.boundL eg6 (le_refl (x 6)) d3.le
  have d51 : x 2 < x 4 := lt_of_lt_of_le d30 d36.le
  have d52 : x 2 < x 5 := lt_of_lt_of_le d51 d1.le
  have d53 : x 2 < x 6 := lt_of_lt_of_le d52 d2.le
  have d54 : x 2 < x 7 := lt_of_lt_of_le d53 d3.le
  have d55 : x 2 < x 8 := lt_of_lt_of_le d54 d4.le
  have d56 : g6 < x 8 := lt_of_le_of_lt d50 d55
  have d57 : x 4 < x 6 := lt_of_lt_of_le d1 d2.le
  have s6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ (f ∘ g) t := c.sg 6 (by decide) (by decide)
  have d58 : x 6 ≤ h6 := I6.hI.up s6
  have d59 : x 4 < h6 := lt_of_lt_of_le d57 d58
  have d60 : G6 < x 8 := I6.fg.escapeRL ef8 d56.le d59
  have d61 : x 8 < x 10 := lt_of_lt_of_le d5 d19.le
  have d62 : x 10 ≤ F6 := I6.fI.boundR ef6 (le_refl (x 6)) d3.le
  have d63 : x 8 < F6 := lt_of_lt_of_le d61 d62
  have d64 : x 8 < f6 := I6.gf.escapeLL eg8 d63.le d59
  have d65 : G6 < f6 := lt_of_lt_of_le d60 d64.le
  have s4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ (f ∘ g) t := c.sg 4 (by decide) (by decide)
  have d66 : x 4 ≤ h4 := I4.hI.up s4
  obtain ⟨pt103, hp103, ep103⟩ := I7.fI.low
  have d67 : g4 ≤ x 1 := I4.gI.boundL eg5 d1.le (le_refl (x 5))
  have d68 : x 1 < x 4 := lt_of_lt_of_le d31 d36.le
  have d69 : x 1 < x 5 := lt_of_lt_of_le d68 d1.le
  have d70 : x 1 < x 6 := lt_of_lt_of_le d69 d2.le
  have d71 : x 1 < x 7 := lt_of_lt_of_le d70 d3.le
  have d72 : x 1 < pt103 := lt_of_lt_of_le d71 hp103.1
  have d73 : g4 < pt103 := lt_of_le_of_lt d67 d72
  have d74 : x 8 ≤ G4 := I4.gI.boundR eg4 (le_refl (x 4)) d1.le
  have d75 : pt103 ≤ G4 := le_trans hp103.2 d74
  have d76 : h4 ≤ f7 := I4.fg.boundL ep103 d73.le d75
  have d77 : x 4 ≤ f7 := le_trans d66 d76
  have ux3 : x 3 ∈ J := c.unit 3 (by decide) (by decide)
  obtain ⟨f3, F3, g3, G3, h3, H3, I3⟩ := c.frame ux3 ux4 d36.le
  obtain ⟨pt106, hp106, ep106⟩ := I7.gI.high
  have d78 : f3 ≤ x 7 := I3.fI.boundL ef3 (le_refl (x 3)) d36.le
  have d79 : f3 ≤ pt106 := le_trans d78 hp106.1
  have d80 : x 8 ≤ F3 := I3.fI.boundR ef4 d36.le (le_refl (x 4))
  have d81 : pt106 ≤ F3 := le_trans hp106.2 d80
  have d82 : G7 ≤ H3 := I3.gf.boundR ep106 d79 d81
  have s3 : ∀ t ∈ Icc (x 3) (x 4), (f ∘ g) t ≤ t := c.sg 3 (by decide) (by decide)
  have d83 : H3 ≤ x 4 := I3.hI.down s3
  have d84 : G7 ≤ x 4 := le_trans d82 d83
  intro z hz eq
  rcases le_total z (x 5) with l | l
  · have zz : f z = x 8 := le_antisymm
      (eq.trans_le (le_trans (I4.gI.boundR (t := z) rfl hz.1 l) d27))
      (le_trans d12 (I4.fI.boundL (t := z) rfl hz.1 l))
    have s : z ≤ f (g z) := c.sg 4 (by decide) (by decide) z ⟨hz.1,l⟩
    rw [← eq,zz,ef8] at s
    exact Or.inl (le_antisymm s hz.1)
  rcases le_total z (x 6) with m | m
  · have s : g z < f z := lt_of_le_of_lt (I5.gI.boundR (t := z) rfl l m)
      (lt_of_lt_of_le d49 (I5.fI.boundL (t := z) rfl l m))
    exact (s.ne eq.symm).elim
  rcases le_total z (x 7) with n | n
  · have s : g z < f z := lt_of_le_of_lt (I6.gI.boundR (t := z) rfl m n)
      (lt_of_lt_of_le d65 (I6.fI.boundL (t := z) rfl m n))
    exact (s.ne eq.symm).elim
  · have zz : f z = x 4 := le_antisymm
      (eq.trans_le (le_trans (I7.gI.boundR (t := z) rfl n hz.2) d84))
      (le_trans d77 (I7.fI.boundL (t := z) rfl n hz.2))
    have s : f (g z) ≤ z := c.sg 7 (by decide) (by decide) z ⟨n,hz.2⟩
    rw [← eq,zz,ef4] at s
    exact Or.inr (le_antisymm hz.2 s)

end ElevenCrossing.Coincidence
