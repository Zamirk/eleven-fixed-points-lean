import Zones
import Potential
import Itinerary

/-!
# Infinitely many points of each prescribed least period above one

Work with H = g ∘ f. On the invariant interval each generator transports
a point of least period n to another point of the same least period.
The four-term transition inequality is summed over that set.
-/

open Set

namespace ElevenCrossing

/-- Least period, written without a minimisation operator. -/
def Exact (H : ℝ → ℝ) (n : ℕ) (t : ℝ) : Prop :=
  H^[n] t = t ∧ ∀ j, 0 < j → j < n → H^[j] t ≠ t

def Abundant (H : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → {t | t ∈ J ∧ Exact H n t}.Infinite

theorem Abundant.congr {H F : ℝ → ℝ} (inf : Abundant H)
    (mh : MapsTo H J J) (eq : EqOn H F J) : Abundant F := by
  intro n hn
  apply Set.Infinite.mono _ (inf n hn)
  rintro t ⟨ht,ret,no⟩
  have same (j : ℕ) : F^[j] t = H^[j] t := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (eq (mh.iterate j ht)).symm
  exact ⟨ht,(same n).trans ret,fun j l r e => no j l r ((same j).symm.trans e)⟩

theorem Abundant.swap {f g x} (inf : Abundant (f ∘ g)) (c : Config f g x) :
    Abundant (g ∘ f) :=
  inf.congr (c.mf.comp c.mg) fun _ ht => c.comm _ ht

namespace Exact

variable {H : ℝ → ℝ} {S : Set ℝ} {n : ℕ}

theorem injective (n : ℕ) : InjOn H {t | H^[n+1] t = t} := by
  intro x hx y hy e
  change H^[n+1] x = x at hx
  change H^[n+1] y = y at hy
  rw [Function.iterate_succ_apply, e] at hx
  exact hx.symm.trans hy

theorem translate {F : ℝ → ℝ} (hm : MapsTo H S S) (fm : MapsTo F S S)
    (comm : ∀ t ∈ S, H (F t) = F (H t))
    (inj : InjOn F {t | H^[n+1] t = t}) :
    MapsTo F {t | t ∈ S ∧ Exact H (n+1) t} {t | t ∈ S ∧ Exact H (n+1) t} := by
  rintro t ⟨ht,ret,no⟩
  have eq (j : ℕ) : H^[j] (F t) = F (H^[j] t) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact comm _ (hm.iterate j ht)
  refine ⟨fm ht,(eq _).trans (congrArg F ret),?_⟩
  intro j hj hjn e
  have fix : H^[n+1] (H^[j] t) = H^[j] t := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, ret]
  exact no j hj hjn (inj fix ret ((eq j).symm.trans e))

end Exact

namespace ZoneBounds

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {u v : ℝ}

/-- The chosen itinerary visits the central, exterior, central and
central regions in the four positions of the strict inequality. -/
theorem abundant (z : ZoneBounds f g x u v) (c : Config f g x)
    (h : TransientBounds f g x v) : Abundant (g ∘ f) := by
  intro n hn
  obtain ⟨n,rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  let H := g ∘ f
  let K := Icc u v
  let D := {t | t ∈ K ∧ Exact H (n+2) t}
  have sub : K ⊆ J := Icc_subset_Icc z.low.1 z.high.2
  obtain ⟨fk,gk⟩ := z.maps c
  have hk : MapsTo H K K := gk.comp fk
  have move (t : ℝ) (ht : t ∈ K) : H (f t) = f (H t) :=
    (c.comm (f t) (c.mf (sub ht))).symm
  have hi : InjOn H {t | H^[n+2] t = t} := Exact.injective (n+1)
  have fi : InjOn f {t | H^[n+2] t = t} :=
    fun _ ha _ hb e => hi ha hb (congrArg g e)
  have hd : MapsTo H D D := Exact.translate hk hk (fun _ _ => rfl) hi
  have fd : MapsTo f D D := Exact.translate hk fk move fi
  have off {t : ℝ} (ht : t ∈ D) : g (f t) ≠ t :=
    ht.2.2 1 (by decide) (by omega)
  let W := fun t => weight (zone x t) (zone x (H t))
  let P := fun t => penalty (zone x t)
  have inf : D.Infinite := by
    refine potential_infinite (W := W) (P := P) hd fd
      (fi.mono fun _ ht => ht.2.1) (hi.mono fun _ ht => ht.2.1) ?_ ?_
    · intro t ht
      dsimp only [W,P]
      rw [move t ht.1]
      exact gain _ _ _ _ (z.leftEdge c ht.1 (off (fd ht)))
        (z.rightEdge c (fk ht.1) (off (hd ht)))
        (z.leftEdge c (hd ht).1 (off (fd (hd ht))))
    · obtain ⟨t,ta,tb,tc,td,ret,no⟩ := h.exact_cycle c c.marks n
      have tk : t ∈ K := ⟨(z.low.2.trans (c.xs.monotone (show 1 ≤ 4 by decide))).trans ta.1,
        (ta.2.trans (c.xs.monotone (show 5 ≤ 11 by decide))).trans z.high.1⟩
      have inD : t ∈ D := ⟨tk,ret,no⟩
      have i : zone x t = 2 := central c
        ⟨ta.1,ta.2.trans (c.xs.monotone (show 5 ≤ 8 by decide))⟩ (off inD)
      have j : zone x (f t) = 4 := far c tb
      have k : zone x (H t) = 2 := central c
        ⟨(c.xs.monotone (show 4 ≤ 7 by decide)).trans tc.1,tc.2⟩ (off (hd inD))
      have l : zone x (f (H t)) = 2 := central c
        ⟨td.1,td.2.trans (c.xs.monotone (show 5 ≤ 8 by decide))⟩ (off (fd (hd inD)))
      refine ⟨t,inD,?_⟩
      dsimp only [W,P]
      rw [move t tk,i,j,k,l]
      decide
  exact inf.mono fun _ ht => ⟨sub ht.1, ht.2⟩

end ZoneBounds

end ElevenCrossing
