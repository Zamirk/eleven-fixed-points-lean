import AllPeriods

/-!
# Separated periodic points

Track the weight around one periodic orbit. A strict increase at its
first point prevents the orbit of that point under f from coming back
to the same component of the fixed set of the iterate.
-/

open Set

namespace ElevenCrossing

/-- Infinitely many points of least period n, with a non-returning point
between every two. This separates components even in the full fixed set
of the nth iterate, which may contain points of lower period. -/
def SeparatedReturns (H : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ a : ℕ → ℝ,
    (∀ i, a i ∈ J ∧ Exact H n (a i)) ∧
    ∀ i j, i < j → ∃ s ∈ uIcc (a i) (a j), H^[n] s ≠ s

namespace OrbitScore

variable {H F : ℝ → ℝ} {D : Set ℝ} {W P : ℝ → ℤ}

def score (H : ℝ → ℝ) (W : ℝ → ℤ) (t : ℝ) : ℕ → ℤ
  | 0 => 0
  | n+1 => W t + score H W (H t) n

theorem transport (hm : MapsTo H D D)
    (comm : ∀ t ∈ D, H (F t) = F (H t))
    (gain : ∀ t ∈ D, W t + P (H t) ≤ W (F t) + P t)
    (n : ℕ) {t : ℝ} (ht : t ∈ D) :
    score H W t n + P (H^[n] t) ≤ score H W (F t) n + P t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    rw [score, score, Function.iterate_succ_apply, comm t ht]
    have h := ih (hm ht)
    have k := gain t ht
    omega

theorem escape (hm : MapsTo H D D) (fm : MapsTo F D D)
    (comm : ∀ t ∈ D, H (F t) = F (H t))
    (gain : ∀ t ∈ D, W t + P (H t) ≤ W (F t) + P t)
    (n : ℕ) (ret : ∀ t ∈ D, H^[n+1] t = t)
    {t : ℝ} (ht : t ∈ D)
    (strict : W t + P (H t) < W (F t) + P t) (k : ℕ) :
    score H W t (n+1) < score H W (F^[k+1] t) (n+1) := by
  induction k with
  | zero =>
    rw [Function.iterate_one, score, score, comm t ht]
    have h := transport hm comm gain n (hm ht)
    have e := ret t ht
    rw [Function.iterate_succ_apply] at e
    rw [e] at h
    omega
  | succ k ih =>
    have ins := fm.iterate (k+1) ht
    have h := transport hm comm gain (n+1) ins
    rw [ret _ ins] at h
    rw [Function.iterate_succ_apply' F (k+1)]
    exact ih.trans_le (le_of_add_le_add_right h)

theorem agree (n : ℕ) {a b : ℝ}
    (eq : ∀ i : ℕ, W (H^[i] a) = W (H^[i] b)) :
    score H W a n = score H W b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have base : W a = W b := eq 0
    rw [score, score, base]
    congr 1
    exact ih (fun i => by simpa only [Function.iterate_succ_apply] using eq (i+1))

theorem unprefix {a : ℕ → ℝ} {R : ℝ → ℝ} {n : ℕ}
    (ins : ∀ i, a i ∈ J) (left : ∀ i, R (a (i+1)) = a i)
    (cr : ContinuousOn R J)
    (keep : ∀ t ∈ J, H^[n] t = t → H^[n] (R t) = R t)
    (first : ∀ k, ¬ ∀ s ∈ uIcc (a 0) (a (k+1)), H^[n] s = s)
    (i j : ℕ) (ij : i < j) : ∃ s ∈ uIcc (a i) (a j), H^[n] s ≠ s := by
  by_contra! h
  induction i generalizing j with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    exact first k h
  | succ i ih =>
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    apply ih k (by omega)
    intro s hs
    have sub : uIcc (a (i+1)) (a (k+1)) ⊆ J := uIcc_subset_Icc (ins _) (ins _)
    rw [← left i, ← left k] at hs
    obtain ⟨t,ht,rfl⟩ := intermediate_value_uIcc (cr.mono sub) hs
    exact keep t (sub ht) (h t ht)

end OrbitScore

namespace ZoneBounds

open OrbitScore

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {u v : ℝ}

theorem same_zone {a b : ℝ}
    (no : ∀ i : ℕ, 1 ≤ i → i ≤ 11 → x i ∉ uIcc a b) :
    zone x a = zone x b := by
  have cmp (i : ℕ) (il : 1 ≤ i) (iu : i ≤ 11) : a < x i ↔ b < x i := by
    constructor
    · intro l
      exact lt_of_not_ge fun r => no i il iu (mem_uIcc.mpr (.inl ⟨l.le,r⟩))
    · intro l
      exact lt_of_not_ge fun r => no i il iu (mem_uIcc.mpr (.inr ⟨l.le,r⟩))
  simp only [zone, cmp 1 (by decide) (by decide),cmp 4 (by decide) (by decide),
    cmp 8 (by decide) (by decide),cmp 11 (by decide) (by decide)]

/-- The selected excursion cannot lie in a component containing a landmark.
An interval reaching a landmark would supply a second preimage of x₆. -/
theorem orbit_zones (c : Config f g x)
    {t b : ℝ} (tJ : t ∈ J) (bJ : b ∈ J)
    (ta : t ∈ Icc (x 4) (x 5)) (tc : x 7 ≤ (g ∘ f) t)
    {n : ℕ} (fixed : ∀ s ∈ uIcc t b, (g ∘ f)^[n+1] s = s)
    (j : ℕ) : zone x ((g ∘ f)^[j] t) = zone x ((g ∘ f)^[j] b) := by
  let H := g ∘ f
  have hc : ContinuousOn H J := c.cg.comp c.cf c.mf
  have hm : MapsTo H J J := c.mg.comp c.mf
  have sub : uIcc t b ⊆ J := uIcc_subset_Icc tJ bJ
  have mark (i : ℕ) (l : 1 ≤ i) (r : i ≤ 11) : H (x i) = x i :=
    (c.comm _ (c.unit i l r)).symm.trans (c.marks i l r)
  apply same_zone
  intro i l r between
  obtain ⟨p,hp,ep⟩ := intermediate_value_uIcc ((hc.iterate hm j).mono sub) between
  have pi : p = x i := by
    have back (k : ℕ) (e : H^[k] p = x i) : p = x i := by
      induction k with
      | zero => exact e
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at e
        have hret : H^[n+1] (H^[k] p) = H^[k] p := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
          exact congrArg (H^[k]) (fixed _ hp)
        exact ih (Exact.injective n hret (Function.iterate_fixed (mark i l r) (n+1))
          (e.trans (mark i l r).symm))
    exact back j ep
  subst p
  have step (k : ℕ) (kl : 1 ≤ k) (ku : k ≤ 5) (kx : x k ∈ uIcc t b) : False := by
    have inside : uIcc t (x k) ⊆ uIcc t b := uIcc_subset_uIcc left_mem_uIcc kx
    have cover : x 6 ∈ uIcc (H t) (H (x k)) := by
      rw [mark k kl (by omega)]
      exact mem_uIcc.mpr (.inr ⟨c.xs.monotone (by omega), (c.xs (show 6 < 7 by decide)).le.trans tc⟩)
    obtain ⟨s,hs,es⟩ := intermediate_value_uIcc (hc.mono (inside.trans sub)) cover
    have eq : s = x 6 := by
      have ret : H^[n+1] s = s := fixed _ (inside hs)
      rw [Function.iterate_succ_apply, es, Function.iterate_fixed (mark 6 (by decide) (by decide))] at ret
      exact ret.symm
    have right : s ≤ x 5 := hs.2.trans (max_le ta.2 (c.xs.monotone ku))
    exact (c.xs (show 5 < 6 by decide)).not_ge (eq ▸ right)
  by_cases z : i ≤ 5
  · exact step i l z hp
  · exact step 5 (by decide) le_rfl ((uIcc_subset_uIcc left_mem_uIcc hp)
      (mem_uIcc_of_le ta.2 (c.xs.monotone (by omega))))

/-- The different components all meet the set of points of least period n. -/
theorem separated (z : ZoneBounds f g x u v) (c : Config f g x)
    (h : TransientBounds f g x v) : SeparatedReturns (g ∘ f) := by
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
  have changeW : ∀ t ∈ D, W t + P (H t) ≤ W (f t) + P t := by
    intro t ht
    dsimp only [W,P]
    rw [move t ht.1]
    exact gain _ _ _ _ (z.leftEdge c ht.1 (off (fd ht)))
      (z.rightEdge c (fk ht.1) (off (hd ht)))
      (z.leftEdge c (hd ht).1 (off (fd (hd ht))))
  obtain ⟨t,ta,tb,tc,td,ret,no⟩ := h.exact_cycle c c.marks n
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
  have strict : W t + P (H t) < W (f t) + P t := by
    dsimp only [W,P]
    rw [move t tk,i,j,k,l]
    decide
  let a := fun i : ℕ => f^[i] t
  have orbit (i : ℕ) : a i ∈ D := fd.iterate i inD
  have ins (i : ℕ) : a i ∈ J := sub (orbit i).1
  have first (d : ℕ) : ¬ ∀ s ∈ uIcc (a 0) (a (d+1)), H^[n+2] s = s := by
    intro fixed
    have grow := escape hd fd (fun r hr => move r hr.1) changeW (n+1)
      (fun r hr => hr.2.1) inD strict d
    have reg (j : ℕ) : zone x (H^[j] t) = zone x (H^[j] (a (d+1))) :=
      orbit_zones c (sub tk) (ins _) ta tc.1 fixed j
    apply grow.ne
    apply agree
    intro j
    change weight (zone x (H^[j] t)) (zone x (H (H^[j] t))) =
      weight (zone x (H^[j] (a (d+1)))) (zone x (H (H^[j] (a (d+1)))))
    rw [reg j, ← Function.iterate_succ_apply' H j t, reg (j+1), Function.iterate_succ_apply' H j (a (d+1))]
  let R := H^[n+1] ∘ g
  have hm : MapsTo H J J := c.mg.comp c.mf
  have hc : ContinuousOn H J := c.cg.comp c.cf c.mf
  have cr : ContinuousOn R J := (hc.iterate hm (n+1)).comp c.cg c.mg
  have left (i : ℕ) : R (a (i+1)) = a i := by
    have step : a (i+1) = f (a i) := Function.iterate_succ_apply' f i t
    rw [step]
    exact (Function.iterate_succ_apply H (n+1) (a i)).symm.trans (orbit i).2.1
  have keep (s : ℝ) (sj : s ∈ J) (e : H^[n+2] s = s) : H^[n+2] (R s) = R s := by
    have eq (m : ℕ) : H^[m] (g s) = g (H^[m] s) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact congrArg g (c.comm _ (hm.iterate m sj))
    change H^[n+2] (H^[n+1] (g s)) = H^[n+1] (g s)
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, eq (n+2), e]
  exact ⟨a, fun i => ⟨ins i,(orbit i).2⟩, unprefix ins left cr keep first⟩

end ZoneBounds

theorem SeparatedReturns.swap {f g x} (many : SeparatedReturns (f ∘ g))
    (c : Config f g x) : SeparatedReturns (g ∘ f) := by
  intro n hn
  have same {t : ℝ} (ht : t ∈ J) (j : ℕ) :
      (g ∘ f)^[j] t = (f ∘ g)^[j] t := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (c.comm _ ((c.mf.comp c.mg).iterate j ht)).symm
  obtain ⟨a,ok,apart⟩ := many n hn
  refine ⟨a,?_,?_⟩
  · intro i
    obtain ⟨ins,ret,no⟩ := ok i
    exact ⟨ins,(same ins n).trans ret,fun k l r e => no k l r ((same ins k).symm.trans e)⟩
  intro i j ij
  obtain ⟨s,hs,ns⟩ := apart i j ij
  have h : s ∈ J := uIcc_subset_Icc (ok i).1 (ok j).1 hs
  exact ⟨s,hs,fun e => ns ((same h n).symm.trans e)⟩

end ElevenCrossing
