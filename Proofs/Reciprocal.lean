import MainResult
import Mathlib.Data.Finset.Sort

/-!
# Reciprocal crossings of two intervals

Three traversals in each direction force at least thirteen fixed points.
The intervals may overlap or differ. No monotonicity on any piece is assumed.
-/

open Set OMA.S_mo_200568
namespace ElevenCrossing
namespace Reciprocal
open Subdivision

/-- Two division points in a nondegenerate closed subinterval of the unit interval. -/
structure Cuts where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  bc : b < c
  cd : c < d
  lo : 0 ≤ a
  hi : d ≤ 1

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {X Y : Cuts} {l r : ℝ}

theorem Cuts.ad (Z : Cuts) : Z.a < Z.d := (Z.ab.trans Z.bc).trans Z.cd

def Up (f : ℝ → ℝ) (X Y : Cuts) : Prop :=
  f X.a ≤ Y.a ∧ Y.d ≤ f X.b ∧ f X.c ≤ Y.a ∧ Y.d ≤ f X.d

def Down (f : ℝ → ℝ) (X Y : Cuts) : Prop :=
  Y.d ≤ f X.a ∧ f X.b ≤ Y.a ∧ Y.d ≤ f X.c ∧ f X.d ≤ Y.a

def Traverses (f : ℝ → ℝ) (X Y : Cuts) : Prop := Up f X Y ∨ Down f X Y

theorem pieces (u : Traverses f X Y) :
    Crosses f Y.a Y.d X.a X.b ∧ Crosses f Y.a Y.d X.b X.c ∧
    Crosses f Y.a Y.d X.c X.d := by
  rcases u with ⟨s,t,v,w⟩|⟨s,t,v,w⟩
  · exact ⟨.inl ⟨s,t⟩,.inr ⟨t,v⟩,.inl ⟨v,w⟩⟩
  · exact ⟨.inr ⟨s,t⟩,.inl ⟨t,v⟩,.inr ⟨v,w⟩⟩

def Exhausts (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ t ∈ J, (f ∘ g) t = t → ∃ i : ℕ, 1 ≤ i ∧ i ≤ 11 ∧ t = x i

theorem Exhausts.swap (c : Config f g x) (h : Exhausts f g x) : Exhausts g f x := by
  intro t ht et
  exact h t ht ((c.comm t ht).trans et)

/-- One crossing back through three branches gives three distinct ranks.
Endpoint conditions make the ranks in adjacent blocks strictly ordered. -/
theorem ranks (c : Config f g x) (all : Exhausts f g x)
    (u : Traverses f X Y) (al : Y.a ≤ l) (lr : l < r) (rd : r ≤ Y.d)
    (v : Crosses g X.a X.d l r) :
    ∃ i k : ℕ, 1 ≤ i ∧ i+2 ≤ k ∧ k ≤ 11 ∧ l ≤ x i ∧ x k ≤ r ∧
      (l < x i ∨ x i = Y.a) ∧ (x k < r ∨ x k = Y.d) := by
  obtain ⟨s,t,z⟩ := pieces u
  have B : Branches f Y.a Y.d X.a X.d 3 :=
    .join (.join (.one X.ab s) (.one X.bc t)) (.one X.cd z)
  have sub : Icc l r ⊆ J := Icc_subset_Icc (Y.lo.trans al) (rd.trans Y.hi)
  obtain ⟨a,b,la,ab,br,ep⟩ := trimCrossing (c.cg.mono sub) lr X.ad v
  have piece (m n : ℝ) (mn : m < n) (h : Icc m n ⊆ J) (am : Y.a ≤ m) (nd : n ≤ Y.d)
      (cr : Crosses (f ∘ g) Y.a Y.d m n) :
      Counts (fun q => (f ∘ g) q = q) Y.a Y.d m n 1 :=
    base ((c.cf.comp c.cg c.mg).mono h) am mn nd cr
  have counted : Counts (fun q => (f ∘ g) q = q) Y.a Y.d l r 3 :=
    (B.pull Y.ad c.cg piece ab ((Icc_subset_Icc la br).trans sub)
      (al.trans la) (br.trans rd) ep).enlarge la br
  obtain ⟨S,sz,good⟩ := counted
  let e := S.orderEmbOfFin sz
  have find (j : Fin 3) : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 11 ∧ e j = x i ∧
      l ≤ x i ∧ x i ≤ r ∧ (l < x i ∨ x i = Y.a) ∧ (x i < r ∨ x i = Y.d) := by
    obtain ⟨h,p,q,s',t'⟩ := good (e j) (S.orderEmbOfFin_mem sz j)
    obtain ⟨i,hi,hu,eq⟩ := all (e j) (sub ⟨p,q⟩) h
    exact ⟨i,hi,hu,eq,eq ▸ p,eq ▸ q,eq ▸ s',eq ▸ t'⟩
  obtain ⟨i,hi,_,ei,li,_,left,_⟩ := find 0
  obtain ⟨j,_,_,ej,_⟩ := find 1
  obtain ⟨k,_,hk,ek,_,kr,_,right⟩ := find 2
  have ij := e.strictMono (show (0 : Fin 3) < 1 by decide)
  have jk := e.strictMono (show (1 : Fin 3) < 2 by decide)
  rw [ei,ej] at ij
  rw [ej,ek] at jk
  have ij' := c.xs.lt_iff_lt.mp ij
  have jk' := c.xs.lt_iff_lt.mp jk
  exact ⟨i,k,hi,by omega,hk,li,kr,left,right⟩

/-- The three groups of three witnesses leave only two ranks to spare. -/
structure Bounds (Y : Cuts) (x : ℕ → ℝ) : Prop where
  a3 : Y.a ≤ x 3
  b3 : x 3 < Y.b
  b6 : Y.b < x 6
  c6 : x 6 < Y.c
  c9 : Y.c < x 9
  d9 : x 9 ≤ Y.d
  extra : x 1 < Y.a → x 4 < Y.b

theorem locate (c : Config f g x) (all : Exhausts f g x)
    (u : Traverses f X Y) (v : Traverses g Y X) : Bounds Y x := by
  obtain ⟨p,q,z⟩ := pieces v
  obtain ⟨i,j,hi,hij,hj,ai,jle,_,jb⟩ :=
    ranks c all u le_rfl Y.ab (Y.bc.trans Y.cd).le p
  obtain ⟨k,s,hk,hks,hs,kge,sle,bk,sc⟩ := ranks c all u Y.ab.le Y.bc Y.cd.le q
  obtain ⟨m,n,hm,hmn,hn,mge,nd,cm,_⟩ :=
    ranks c all u (Y.ab.trans Y.bc).le Y.cd le_rfl z
  have jb' := jb.resolve_right (by intro eq; exact (Y.bc.trans Y.cd).not_ge (eq.ge.trans jle))
  have bk' := bk.resolve_right (by intro eq; exact Y.ab.not_ge (kge.trans eq.le))
  have sc' := sc.resolve_right (by intro eq; exact Y.cd.not_ge (eq.ge.trans sle))
  have cm' := cm.resolve_right (by intro eq; exact (Y.ab.trans Y.bc).not_ge (mge.trans eq.le))
  have jk := c.xs.lt_iff_lt.mp (jb'.trans bk')
  have sm := c.xs.lt_iff_lt.mp (sc'.trans cm')
  refine ⟨ai.trans (c.xs.monotone (by omega)), (c.xs.monotone (by omega)).trans_lt jb',
    bk'.trans_le (c.xs.monotone (by omega)), (c.xs.monotone (by omega)).trans_lt sc',
    cm'.trans_le (c.xs.monotone (by omega)), (c.xs.monotone (by omega)).trans nd, ?_⟩
  intro h
  have := c.xs.lt_iff_lt.mp (h.trans_le ai)
  exact (c.xs.monotone (by omega)).trans_lt jb'

/-- In the low-starting orientation, a high first image excludes the first
rank from the entire source interval. -/
theorem first (c : Config f g x) (all : Exhausts f g x) (u : Up f X Y) (v : Up g Y X)
    (b : Bounds X x) (hi : x 3 < g (x 1)) : x 1 < Y.a := by
  by_contra! h
  have sub : Icc Y.a (x 1) ⊆ J := Icc_subset_Icc Y.lo (c.unit 1 le_rfl (by decide)).2
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc h (c.cg.mono sub)
    (show X.a ∈ Icc (g Y.a) (g (x 1)) from ⟨v.1,b.a3.trans hi.le⟩)
  have l := c.left t ⟨Y.lo.trans ht.1,ht.2⟩
  have r : f (g t) ≤ t := (congrArg f et).le.trans (u.1.trans ht.1)
  obtain ⟨i,hi',_,e⟩ := all t (sub ht) (le_antisymm r l)
  have tx := le_antisymm ht.2 ((c.xs.monotone hi').trans_eq e.symm)
  rw [tx] at et
  exact hi.not_ge (et.le.trans b.a3)

/-- A rank segment covers the whole band [m,n] in either order. -/
abbrev Spans (i j m n : ℕ) : Prop := (i ≤ m ∧ n ≤ j) ∨ (j ≤ m ∧ n ≤ i)

theorem covered {i j m n : ℕ} {a b d : ℝ} (xs : StrictMono x)
    (ha : a = x i) (hb : b = x j) (s : Spans i j m n)
    (u : x m ≤ d) (v : d ≤ x n) : d ∈ uIcc a b := by
  rw [ha,hb]
  rcases s with ⟨l,r⟩|⟨l,r⟩
  · exact mem_uIcc.mpr (.inl ⟨(xs.monotone l).trans u,v.trans (xs.monotone r)⟩)
  · exact mem_uIcc.mpr (.inr ⟨(xs.monotone l).trans u,v.trans (xs.monotone r)⟩)

/-- Commutation transfers the displacement sign across the image of a gap. -/
theorem transfer (c : Config f g x) {i : ℕ} (a : 1 ≤ i) (b : i < 11)
    {t : ℝ} (z : t ∈ uIcc (f (x i)) (f (x (i+1)))) :
    if i % 2 = 0 then x i ≤ g t else g t ≤ x (i+1) := by
  have sub : Icc (x i) (x (i+1)) ⊆ J := Icc_subset_Icc
    (c.unit i a b.le).1 (c.unit (i+1) (by omega) b).2
  have le := (c.xs (Nat.lt_succ_self i)).le
  have hit := intermediate_value_uIcc (a := x i) (b := x (i+1))
    (c.cf.mono (by rw [uIcc_of_le le]; exact sub)) z
  rw [uIcc_of_le le] at hit
  obtain ⟨s,hs,rfl⟩ := hit
  have sign := c.sg i a b s hs
  rw [c.comm s (sub hs)] at sign
  split at sign <;> simp only [*, if_true, if_false]
  · exact hs.1.trans sign
  · exact sign.trans hs.2

abbrev FallingTest (p : ℕ → ℕ) : Prop :=
  Spans (p 4) (p 5) 3 6 ∨ Spans (p 7) (p 8) 6 9

abbrev RisingTest (p q : ℕ → ℕ) : Prop :=
  (3 < q 1 ∧ Spans (p 7) (p 8) 4 6) ∨ Spans (p 4) (p 5) 6 9

abbrev Acts (f : ℝ → ℝ) (x : ℕ → ℝ) (p : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 11 → f (x i) = x (p i)

theorem falling (c : Config f g x) {p : ℕ → ℕ} (hp : Acts f x p)
    (bx : Bounds X x) (by' : Bounds Y x) (v : Down g Y X) (test : FallingTest p) : False := by
  rcases test with s|s
  · have h : x 4 ≤ g Y.b := transfer c (i := 4) (by decide) (by decide)
      (covered c.xs (hp 4 (by decide) (by decide)) (hp 5 (by decide) (by decide))
        s by'.b3.le by'.b6.le)
    exact (c.xs (show 3 < 4 by decide)).not_ge (h.trans (v.2.1.trans bx.a3))
  · have h : g Y.c ≤ x 8 := transfer c (i := 7) (by decide) (by decide)
      (covered c.xs (hp 7 (by decide) (by decide)) (hp 8 (by decide) (by decide))
        s by'.c6.le by'.c9.le)
    exact (c.xs (show 8 < 9 by decide)).not_ge (bx.d9.trans (v.2.2.1.trans h))

theorem rising (c : Config f g x) (all : Exhausts f g x)
    {p q : ℕ → ℕ} (hp : Acts f x p) (hq : Acts g x q)
    (bx : Bounds X x) (by' : Bounds Y x) (u : Up f X Y) (v : Up g Y X)
    (test : RisingTest p q) : False := by
  rcases test with ⟨a,s⟩|s
  · have big : x 3 < g (x 1) := (c.xs a).trans_eq (hq 1 le_rfl (by decide)).symm
    have low := by'.extra (first c all u v bx big)
    have h : g Y.b ≤ x 8 := transfer c (i := 7) (by decide) (by decide)
      (covered c.xs (hp 7 (by decide) (by decide)) (hp 8 (by decide) (by decide))
        s low.le by'.b6.le)
    exact (c.xs (show 8 < 9 by decide)).not_ge (bx.d9.trans (v.2.1.trans h))
  · have h : x 4 ≤ g Y.c := transfer c (i := 4) (by decide) (by decide)
      (covered c.xs (hp 4 (by decide) (by decide)) (hp 5 (by decide) (by decide))
        s by'.c6.le by'.c9.le)
    exact (c.xs (show 3 < 4 by decide)).not_ge (h.trans (v.2.2.1.trans bx.a3))

/-- Only eight rows remain in the eleven-point classification. The first
two tests apply when a traversal starts high. The last disjunction handles
the case where both traversals start low. -/
theorem tests {w : List ℕ} (mem : w ∈ survivors) :
    let p := fun i : ℕ => w.getD (i-1) 0
    let q := fun i : ℕ => w.idxOf i + 1
    FallingTest p ∧ FallingTest q ∧ (RisingTest p q ∨ RisingTest q p) := by
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Reciprocal triple traversals on any two closed subintervals exclude
the equality case. Values at the four cuts may overshoot the target. -/
theorem bound
    (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (comm : ∀ t ∈ J, f (g t) = g (f t))
    (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))
    (u : Traverses f X Y) (v : Traverses g Y X)
    (fin : (fixComp f g).Finite) : 13 ≤ (fixComp f g).ncard := by
  rcases size_gap cf cg mf mg comm nc fin with card|h
  case inr => exact h
  obtain ⟨x,w,c,_,r,mem,_⟩ := eleven_classification cf cg mf mg comm nc card
  have sub : marks11 x ⊆ fixComp f g := by
    rintro _ ⟨i,rfl⟩
    exact ⟨c.unit (i.val+1) (by omega) (by omega),c.marks (i.val+1) (by omega) (by omega)⟩
  have same : marks11 x = fixComp f g := by
    apply Set.eq_of_subset_of_ncard_le sub _ fin
    rw [card,ncard_marks11 c.xs]
  have all : Exhausts f g x := by
    intro t ht et
    obtain ⟨i,hi⟩ := same.ge (show t ∈ fixComp f g from ⟨ht,et⟩)
    exact ⟨i.val+1,by omega,by omega,hi.symm⟩
  have all' := all.swap c
  have bx := locate c.swap all' v u
  have by' := locate c all u v
  have hp : Acts f x (fun i => w.getD (i-1) 0) := fun i a b => (r i a b).1
  have hq : Acts g x (fun i => w.idxOf i + 1) := fun i a b => (r i a b).2
  obtain ⟨a,b,t⟩ := tests mem
  exfalso
  rcases v with v|v
  · rcases u with u|u
    · rcases t with t|t
      · exact rising c all hp hq bx by' u v t
      · exact rising c.swap all' hq hp by' bx v u t
    · exact falling c.swap hq by' bx u b
  · exact falling c hp bx by' v a

/-- A cardinality statement valid even for an infinite fixed set. -/
theorem witnesses
    (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (comm : ∀ t ∈ J, f (g t) = g (f t))
    (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))
    (u : Traverses f X Y) (v : Traverses g Y X) :
    ∃ S : Finset ℝ, S.card = 13 ∧ ∀ t ∈ S, t ∈ J ∧ f (g t) = t := by
  by_cases fin : (fixComp f g).Finite
  · have h := bound cf cg mf mg comm nc u v fin
    rw [Set.ncard_eq_toFinset_card _ fin] at h
    obtain ⟨S,hS,sz⟩ := Finset.exists_subset_card_eq h
    exact ⟨S,sz,fun t ht => fin.mem_toFinset.mp (hS ht)⟩
  · obtain ⟨S,hS,sz⟩ := (show (fixComp f g).Infinite from fin).exists_subset_card_eq 13
    exact ⟨S,sz,fun t ht => hS ht⟩

end Reciprocal
end ElevenCrossing
