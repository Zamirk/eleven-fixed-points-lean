import CoinMid9
import CoinMid17

/-!
# Coincidence values in the image of the span of the fixed points

The interval of observations is H([l,r]) where l,r are the outermost
fixed points. This definition ignores arbitrary modifications farther out.
-/
open Set OMA.S_mo_200568
namespace ElevenCrossing.Coincidence

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {l r u v : ℝ} {w : List ℕ}

def values (f g : ℝ → ℝ) (l r : ℝ) : Set ℝ :=
  f '' (meet f g ∩ (f ∘ g) '' Icc l r)

theorem swapMeet (f g : ℝ → ℝ) : meet f g = meet g f := by
  ext t
  exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩

theorem swapValues (c : Config f g x) :
    values f g (x 1) (x 11) = values g f (x 1) (x 11) := by
  have sub : Icc (x 1) (x 11) ⊆ J :=
    Icc_subset_Icc (c.unit 1 (by decide) (by decide)).1 (c.unit 11 (by decide) (by decide)).2
  have eq : (f ∘ g) '' Icc (x 1) (x 11) = (g ∘ f) '' Icc (x 1) (x 11) :=
    Set.image_congr fun t ht => c.comm t (sub ht)
  unfold values
  rw [eq,swapMeet]
  exact Set.image_congr fun _ h => h.1.2.symm

def PairOnly (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  f (x 4) = x 8 ∧ g (x 4) = x 8 ∧ f (x 8) = x 4 ∧ g (x 8) = x 4 ∧
  values f g (x 1) (x 11) = {x 4,x 8}

theorem PairOnly.swap (c : Config f g x) (h : PairOnly g f x) : PairOnly f g x :=
  ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,(swapValues c).trans h.2.2.2.2⟩

theorem central (c : Config f g x) (z : ZoneBounds f g x u v)
    (mid : ∀ t ∈ Icc (x 4) (x 8), f t = g t → t = x 4 ∨ t = x 8)
    (fa : f (x 4) = x 8) (ga : g (x 4) = x 8)
    (fb : f (x 8) = x 4) (gb : g (x 8) = x 4) :
    PairOnly f g x := by
  refine ⟨fa,ga,fb,gb,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t,⟨ht,y,hy,eq⟩,rfl⟩
    have mem : y ∈ Icc u v := ⟨z.low.2.trans hy.1,hy.2.trans z.high.1⟩
    have loc : t ∈ Icc u v := eq ▸ (show (f ∘ g) y ∈ Icc u v from (z.maps c).1 ((z.maps c).2 mem))
    have core : f t ∈ Icc (x 4) (x 8) := by
      rcases le_total t (x 1) with a|a
      · exact ⟨(z.gA ⟨loc.1,a⟩).1.trans_eq ht.2.symm,(z.fA ⟨loc.1,a⟩).2⟩
      rcases le_total t (x 4) with b|b
      · exact z.fB ⟨a,b⟩
      rcases le_total t (x 8) with d|d
      · exact ⟨(z.fC ⟨b,d⟩).1,ht.2.trans_le (z.gC ⟨b,d⟩).2⟩
      rcases le_total t (x 11) with e|e
      · rw [ht.2]
        exact z.gD ⟨d,e⟩
      · exact ⟨(z.gE ⟨e,loc.2⟩).1.trans_eq ht.2.symm,(z.fE ⟨e,loc.2⟩).2⟩
    exact mid _ core (next c ht).2
  · intro y hy
    rcases (show y = x 4 ∨ y = x 8 from hy) with rfl|rfl
    · exact ⟨x 8,⟨⟨c.unit 8 (by decide) (by decide),fb.trans gb.symm⟩,
        x 8,⟨(c.xs (show 1 < 8 by decide)).le,(c.xs (show 8 < 11 by decide)).le⟩,
        c.marks 8 (by decide) (by decide)⟩,fb⟩
    · exact ⟨x 4,⟨⟨c.unit 4 (by decide) (by decide),fa.trans ga.symm⟩,
        x 4,⟨(c.xs (show 1 < 4 by decide)).le,(c.xs (show 4 < 11 by decide)).le⟩,
        c.marks 4 (by decide) (by decide)⟩,fa⟩

theorem pair9 (c : Config f g x) (t : Thin f g x) (r : Realizes f g x [5, 6, 7, 8, 9, 10, 11, 4, 1, 2, 3]) :
    PairOnly f g x := by
  obtain ⟨u,v,_,z⟩ := (bridge9 c t
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2).2
  exact central c z (middle9 c t r)
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2

theorem pair17 (c : Config f g x) (t : Thin f g x) (r : Realizes f g x [7, 6, 5, 8, 11, 10, 9, 4, 1, 2, 3]) :
    PairOnly f g x := by
  obtain ⟨u,v,_,z⟩ := (bridge17 c t
    (r 1 (by decide) (by decide)).1 (r 1 (by decide) (by decide)).2
    (r 2 (by decide) (by decide)).1 (r 2 (by decide) (by decide)).2
    (r 3 (by decide) (by decide)).1 (r 3 (by decide) (by decide)).2
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 5 (by decide) (by decide)).1 (r 5 (by decide) (by decide)).2
    (r 6 (by decide) (by decide)).1 (r 6 (by decide) (by decide)).2
    (r 7 (by decide) (by decide)).1 (r 7 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2
    (r 9 (by decide) (by decide)).1 (r 9 (by decide) (by decide)).2
    (r 10 (by decide) (by decide)).1 (r 10 (by decide) (by decide)).2
    (r 11 (by decide) (by decide)).1 (r 11 (by decide) (by decide)).2).2
  exact central c z (middle17 c t r)
    (r 4 (by decide) (by decide)).1 (r 4 (by decide) (by decide)).2
    (r 8 (by decide) (by decide)).1 (r 8 (by decide) (by decide)).2

theorem firstTwo (c : Config f g x) (t : Thin f g x) (r : Realizes f g x w)
    (hw : w ∈ survivors) (notC : w ∉ thirdClass) : PairOnly f g x := by
  change w ∈ _ :: _ :: _ :: _ :: thirdClass at hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl|rfl|rfl|rfl|h
  · exact pair9 c t r
  · have s : Realizes g f x [5,6,7,8,9,10,11,4,1,2,3] := by
      intro k lo hi
      interval_cases k <;> exact (r _ lo hi).symm
    exact PairOnly.swap c (pair9 c.swap (t.swap c) s)
  · exact pair17 c t r
  · have s : Realizes g f x [7,6,5,8,11,10,9,4,1,2,3] := by
      intro k lo hi
      interval_cases k <;> exact (r _ lo hi).symm
    exact PairOnly.swap c (pair17 c.swap (t.swap c) s)
  · exact (notC h).elim

end ElevenCrossing.Coincidence
