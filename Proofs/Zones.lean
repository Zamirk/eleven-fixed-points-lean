import Words

/-!
# Five regions of the invariant interval

Split at the first, fourth, eighth and eleventh marked points. Only
points away from those four boundaries are used in the discrete rule.
-/

open Set

namespace ElevenCrossing

structure ZoneBounds (f g : ℝ → ℝ) (x : ℕ → ℝ) (u v : ℝ) : Prop where
  low : u ∈ Icc 0 (x 1)
  high : v ∈ Icc (x 11) 1
  fA : MapsTo f (Icc u (x 1)) (Icc u (x 8))
  fB : MapsTo f (Icc (x 1) (x 4)) (Icc (x 4) (x 8))
  fC : MapsTo f (Icc (x 4) (x 8)) (Icc (x 4) v)
  fD : MapsTo f (Icc (x 8) (x 11)) (Icc u (x 4))
  fE : MapsTo f (Icc (x 11) v) (Icc (x 1) (x 8))
  gA : MapsTo g (Icc u (x 1)) (Icc (x 4) (x 11))
  gB : MapsTo g (Icc (x 1) (x 4)) (Icc (x 8) v)
  gC : MapsTo g (Icc (x 4) (x 8)) (Icc u (x 8))
  gD : MapsTo g (Icc (x 8) (x 11)) (Icc (x 4) (x 8))
  gE : MapsTo g (Icc (x 11) v) (Icc (x 4) v)

theorem mapsJoin {f : ℝ → ℝ} {a b c : ℝ} {s : Set ℝ}
    (l : MapsTo f (Icc a b) s) (r : MapsTo f (Icc b c) s) :
    MapsTo f (Icc a c) s := by
  intro t ht
  rcases le_total t b with p | p
  · exact l ⟨ht.1,p⟩
  · exact r ⟨p,ht.2⟩

theorem Config.marks {f g x} (c : Config f g x) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 11) :
    f (g (x i)) = x i := by
  rcases lo.eq_or_lt with rfl | l
  · have s : f (g (x 1)) ≤ x 1 :=
      c.sg 1 le_rfl (by decide) _ ⟨le_rfl, (c.xs (show 1 < 2 by decide)).le⟩
    exact le_antisymm s (c.left _ ⟨(c.unit 1 le_rfl hi).1, le_rfl⟩)
  rcases hi.eq_or_lt with rfl | h
  · have s : x 11 ≤ f (g (x 11)) :=
      c.sg 10 (by decide) (by decide) _ ⟨(c.xs (show 10 < 11 by decide)).le, le_rfl⟩
    exact le_antisymm (c.right _ ⟨le_rfl,(c.unit 11 lo le_rfl).2⟩) s
  have a := c.sg (i-1) (by omega) (by omega) (x i)
    ⟨(c.xs (show i-1 < i by omega)).le, c.xs.monotone (by omega)⟩
  have b := c.sg i lo h (x i) ⟨le_rfl,c.xs.monotone (by omega)⟩
  split_ifs at a b <;> first | omega | exact le_antisymm a b | exact le_antisymm b a


namespace ZoneBounds

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {u v : ℝ}

theorem maps (z : ZoneBounds f g x u v) (c : Config f g x) :
    MapsTo f (Icc u v) (Icc u v) ∧ MapsTo g (Icc u v) (Icc u v) := by
  have a := z.low.2
  have b := a.trans (c.xs.monotone (show 1 ≤ 4 by decide))
  have d := z.high.1
  have e := (c.xs.monotone (show 8 ≤ 11 by decide)).trans d
  have h := (c.xs.monotone (show 4 ≤ 8 by decide)).trans e
  have i := b.trans (c.xs.monotone (show 4 ≤ 8 by decide))
  constructor
  · exact mapsJoin (z.fA.mono_right (Icc_subset_Icc le_rfl e))
      (mapsJoin (z.fB.mono_right (Icc_subset_Icc b e))
        (mapsJoin (z.fC.mono_right (Icc_subset_Icc b le_rfl))
          (mapsJoin (z.fD.mono_right (Icc_subset_Icc le_rfl h))
            (z.fE.mono_right (Icc_subset_Icc a e)))))
  · exact mapsJoin (z.gA.mono_right (Icc_subset_Icc b d))
      (mapsJoin (z.gB.mono_right (Icc_subset_Icc i le_rfl))
        (mapsJoin (z.gC.mono_right (Icc_subset_Icc le_rfl e))
          (mapsJoin (z.gD.mono_right (Icc_subset_Icc b e))
            (z.gE.mono_right (Icc_subset_Icc b le_rfl)))))

noncomputable def zone (x : ℕ → ℝ) (t : ℝ) : Fin 5 :=
  if t < x 1 then 0 else if t < x 4 then 1 else if t < x 8 then 2 else
    if t < x 11 then 3 else 4

def forward (i j : Fin 5) : Bool :=
  if i == 0 then j ≤ 2 else if i == 1 then j == 2 else
  if i == 2 then 2 ≤ j else if i == 3 then j ≤ 1 else 1 ≤ j && j ≤ 2

def backward (i j : Fin 5) : Bool :=
  if i == 0 then 2 ≤ j && j ≤ 3 else if i == 1 then 3 ≤ j else
  if i == 2 then j ≤ 2 else if i == 3 then j == 2 else 2 ≤ j

def weight (i j : Fin 5) : ℤ :=
  if i = 0 ∧ 2 ≤ j then -1 else if i = 4 ∧ j ≤ 2 then 1 else 0

def penalty (i : Fin 5) : ℤ := if 3 ≤ i then 1 else 0

set_option maxHeartbeats 1500000 in
/-- The order table alone forces this inequality. -/
theorem gain : ∀ i j k l : Fin 5, forward i j → backward j k → forward k l →
    weight i k + penalty k ≤ weight j l + penalty i := by
  decide +kernel

theorem central {t : ℝ} (c : Config f g x) (ht : t ∈ Icc (x 4) (x 8))
    (off : g (f t) ≠ t) : zone x t = 2 := by
  have h := c.xs (show 1 < 4 by decide)
  have he : t ≠ x 8 := by
    intro h8
    subst t
    exact off ((c.comm _ (c.unit 8 (by decide) (by decide))).symm.trans
      (c.marks 8 (by decide) (by decide)))
  simp only [zone, if_neg (not_lt_of_ge (h.le.trans ht.1)),
    if_neg (not_lt_of_ge ht.1), if_pos (ht.2.lt_of_ne he)]

theorem far {t : ℝ} (c : Config f g x) (ht : x 11 < t) : zone x t = 4 := by
  simp only [zone, if_neg (not_lt_of_ge ht.le),
    if_neg (not_lt_of_ge ((c.xs (show 1 < 11 by decide)).le.trans ht.le)),
    if_neg (not_lt_of_ge ((c.xs (show 4 < 11 by decide)).le.trans ht.le)),
    if_neg (not_lt_of_ge ((c.xs (show 8 < 11 by decide)).le.trans ht.le))]


set_option maxHeartbeats 800000 in
private theorem edges {p : ℝ → ℝ} {M : Fin 5 → Fin 5 → Bool}
    (c : Config f g x)
    (test : (p = f ∧ M = forward) ∨ (p = g ∧ M = backward))
    (z : ZoneBounds f g x u v) (t : ℝ) (ht : t ∈ Icc u v)
    (off : g (f (p t)) ≠ p t) :
    M (zone x t) (zone x (p t)) = true := by
  have avoid (i : ℕ) (l : 1 ≤ i) (h : i ≤ 11) : p t ≠ x i := by
    intro he
    apply off
    rw [he, ← c.comm _ (c.unit i l h)]
    exact c.marks i l h
  have a := c.xs (show 1 < 4 by decide)
  have b := c.xs (show 4 < 8 by decide)
  have d := c.xs (show 8 < 11 by decide)
  have e4 := avoid 4 (by decide) (by decide)
  have e8 := avoid 8 (by decide) (by decide)
  have e11 := avoid 11 (by decide) (by decide)
  rcases test with ⟨ep,em⟩ | ⟨ep,em⟩
  · subst p M
    conv => lhs; arg 1; unfold zone
    split_ifs with h1 h4 h8 h11
    · obtain ⟨lo,hi⟩ := z.fA ⟨ht.1,h1.le⟩
      have hi' := hi.lt_of_ne e8
      unfold zone
      split_ifs <;> rfl
    · obtain ⟨lo,hi⟩ := z.fB ⟨le_of_not_gt h1,h4.le⟩
      have hi' := hi.lt_of_ne e8
      unfold zone
      split_ifs <;> first | rfl | linarith
    · obtain ⟨lo,hi⟩ := z.fC ⟨le_of_not_gt h4,h8.le⟩
      unfold zone
      split_ifs <;> first | rfl | linarith
    · obtain ⟨lo,hi⟩ := z.fD ⟨le_of_not_gt h8,h11.le⟩
      have hi' := hi.lt_of_ne e4
      unfold zone
      split_ifs <;> rfl
    · obtain ⟨lo,hi⟩ := z.fE ⟨le_of_not_gt h11,ht.2⟩
      have hi' := hi.lt_of_ne e8
      unfold zone
      split_ifs <;> first | rfl | linarith
  · subst p M
    conv => lhs; arg 1; unfold zone
    split_ifs with h1 h4 h8 h11
    · obtain ⟨lo,hi⟩ := z.gA ⟨ht.1,h1.le⟩
      have hi' := hi.lt_of_ne e11
      unfold zone
      split_ifs <;> first | rfl | linarith
    · obtain ⟨lo,hi⟩ := z.gB ⟨le_of_not_gt h1,h4.le⟩
      unfold zone
      split_ifs <;> first | rfl | linarith
    · obtain ⟨lo,hi⟩ := z.gC ⟨le_of_not_gt h4,h8.le⟩
      have hi' := hi.lt_of_ne e8
      unfold zone
      split_ifs <;> rfl
    · obtain ⟨lo,hi⟩ := z.gD ⟨le_of_not_gt h8,h11.le⟩
      have hi' := hi.lt_of_ne e8
      unfold zone
      split_ifs <;> first | rfl | linarith
    · obtain ⟨lo,hi⟩ := z.gE ⟨le_of_not_gt h11,ht.2⟩
      unfold zone
      split_ifs <;> first | rfl | linarith

theorem leftEdge {t : ℝ} (z : ZoneBounds f g x u v) (c : Config f g x)
    (ht : t ∈ Icc u v) (off : g (f (f t)) ≠ f t) :
    forward (zone x t) (zone x (f t)) = true :=
  edges c (Or.inl ⟨rfl,rfl⟩) z t ht off

theorem rightEdge {t : ℝ} (z : ZoneBounds f g x u v) (c : Config f g x)
    (ht : t ∈ Icc u v) (off : g (f (g t)) ≠ g t) :
    backward (zone x t) (zone x (g t)) = true :=
  edges c (Or.inr ⟨rfl,rfl⟩) z t ht off

end ZoneBounds

end ElevenCrossing
