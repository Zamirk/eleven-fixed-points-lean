import Shape
import Mathlib.Data.Finset.Card

/-!
# Counting fixed points by subdivision

A finite family of branches can be iterated even if no branch is monotone.
At each step choose ordered preimages by the intermediate value theorem.
The endpoint clauses in Counts ensure that no point is counted twice.
-/

open Set

namespace ElevenCrossing

namespace Subdivision

variable {A B a b c : ℝ} {P : ℝ → Prop} {m n : ℕ}

/-- Distinct witnesses on a subinterval. Only the two endpoints of the
original interval may be counted at the ends of the subinterval. -/
def Counts (P : ℝ → Prop) (A B a b : ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset ℝ, S.card = n ∧
    ∀ x ∈ S, P x ∧ a ≤ x ∧ x ≤ b ∧ (a < x ∨ x = A) ∧ (x < b ∨ x = B)

theorem Counts.join (s : Counts P A B a b m) (t : Counts P A B b c n)
    (lt : A < B) (ha : a ≤ b) (hb : b ≤ c) : Counts P A B a c (m+n) := by
  classical
  obtain ⟨S,sm,hs⟩ := s
  obtain ⟨T,tn,ht⟩ := t
  have dj : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro x h g
    obtain ⟨_,_,u,_,r⟩ := hs x h
    obtain ⟨_,v,_,l,_⟩ := ht x g
    exact lt.ne ((l.resolve_left (not_lt_of_ge u)).symm.trans
      (r.resolve_left (not_lt_of_ge v)))
  refine ⟨S ∪ T, by rw [Finset.card_union_of_disjoint dj, sm, tn], ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with u | u
  · obtain ⟨p,q,r,l,d⟩ := hs x u
    exact ⟨p,q,r.trans hb,l,d.imp_left fun i => i.trans_le hb⟩
  · obtain ⟨p,q,r,l,d⟩ := ht x u
    exact ⟨p,ha.trans q,r,l.imp_left (fun i => ha.trans_lt i),d⟩

theorem Counts.enlarge {e z : ℝ} (s : Counts P A B a b m) (l : e ≤ a)
    (r : b ≤ z) : Counts P A B e z m := by
  obtain ⟨S,sm,hs⟩ := s
  refine ⟨S,sm,?_⟩
  intro x hx
  obtain ⟨p,q,u,i,j⟩ := hs x hx
  exact ⟨p,l.trans q,u.trans r,i.imp_left (fun h => l.trans_lt h),
    j.imp_left (fun h => h.trans_le r)⟩

/-- An interval crosses the entire target interval in either orientation. -/
def Crosses (p : ℝ → ℝ) (A B a b : ℝ) : Prop :=
  (p a ≤ A ∧ B ≤ p b) ∨ (B ≤ p a ∧ p b ≤ A)

theorem base {p : ℝ → ℝ} (pcont : ContinuousOn p (Icc a b))
    (l : A ≤ a) (ab : a < b) (r : b ≤ B) (cross : Crosses p A B a b) :
    Counts (fun t => p t = t) A B a b 1 := by
  have cp : ContinuousOn (fun t => p t - t) (Icc a b) := pcont.sub continuousOn_id
  have root : (0 : ℝ) ∈ (fun t => p t - t) '' Icc a b := by
    rcases cross with ⟨s,t⟩ | ⟨s,t⟩
    · exact intermediate_value_Icc ab.le cp
        ⟨sub_nonpos.mpr (s.trans l), sub_nonneg.mpr (r.trans t)⟩
    · exact intermediate_value_Icc' ab.le cp
        ⟨sub_nonpos.mpr ((t.trans l).trans ab.le), sub_nonneg.mpr ((ab.le.trans r).trans s)⟩
  obtain ⟨t,⟨u,v⟩,e⟩ := root
  have et : p t = t := sub_eq_zero.mp e
  refine ⟨{t}, Finset.card_singleton t, ?_⟩
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  refine ⟨et,u,v,?_,?_⟩
  · rcases u.eq_or_lt with rfl | lt
    · right
      rcases cross with ⟨s,_⟩ | ⟨s,_⟩ <;> linarith
    · exact Or.inl lt
  · rcases v.eq_or_lt with rfl | lt
    · right
      rcases cross with ⟨_,s⟩ | ⟨_,s⟩ <;> linarith
    · exact Or.inl lt

end Subdivision

open Subdivision

/-- A chain of n nondegenerate intervals sharing successive endpoints.
On each interval h crosses [A,B] in one direction or the other. -/
inductive Branches (h : ℝ → ℝ) (A B : ℝ) : ℝ → ℝ → ℕ → Prop
  | one {a b} (lt : a < b) (cr : Crosses h A B a b) : Branches h A B a b 1
  | join {a b c m n} (left : Branches h A B a b m) (right : Branches h A B b c n) :
      Branches h A B a c (m+n)

/-- All n intervals cover their union. Intersections at endpoints are allowed. -/
def Horseshoe (h : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ B ≤ 1 ∧ Branches h A B A B n

namespace Branches

variable {A B a b : ℝ} {m n : ℕ} {h : ℝ → ℝ}

theorem lt (parts : Branches h A B a b m) : a < b := by
  induction parts with
  | one u _ => exact u
  | join _ _ i j => exact i.trans j

theorem reflect (parts : Branches h A B a b m) :
    Branches (reflMap h) (1-B) (1-A) (1-b) (1-a) m := by
  induction parts with
  | one u cr =>
    apply one (sub_lt_sub_left u 1)
    simp only [Crosses, reflMap, sub_sub_cancel]
    rcases cr with ⟨l,r⟩ | ⟨l,r⟩
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  | join _ _ i j => rw [Nat.add_comm]; exact j.join i

theorem congr {g : ℝ → ℝ} (parts : Branches h A B a b m)
    (eq : EqOn h g J) (la : 0 ≤ a) (rb : b ≤ 1) : Branches g A B a b m := by
  induction parts with
  | @one a b lt cr =>
    apply one lt
    unfold Crosses
    rw [← eq (show a ∈ J from ⟨la,lt.le.trans rb⟩), ← eq (show b ∈ J from ⟨la.trans lt.le,rb⟩)]
    exact cr
  | join p q i j => exact (i la (q.lt.le.trans rb)).join (j (la.trans p.lt.le) rb)

variable {P : ℝ → Prop}

/-- Pull the subdivision back through p. No inverse function is assumed.
A single crossing of the middle endpoint suffices for each split. -/
theorem pull {p : ℝ → ℝ} (parts : Branches h A B a b m) (lt : A < B)
    (cp : ContinuousOn p J)
    (piece : ∀ u v : ℝ, u < v → Icc u v ⊆ J → A ≤ u → v ≤ B →
      Crosses (h ∘ p) A B u v → Counts P A B u v n)
    {l r : ℝ} (lr : l < r) (sub : Icc l r ⊆ J) (al : A ≤ l) (rb : r ≤ B)
    (ep : (p l = a ∧ p r = b) ∨ (p l = b ∧ p r = a)) :
    Counts P A B l r (n*m) := by
  induction parts generalizing l r with
  | one u cr =>
    rw [Nat.mul_one]
    apply piece _ _ lr sub al rb
    simp only [Crosses, Function.comp_apply]
    rcases ep with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]
      exact cr
    · rw [x,y]
      rcases cr with ⟨v,w⟩ | ⟨v,w⟩
      · exact .inr ⟨w,v⟩
      · exact .inl ⟨w,v⟩
  | @join a b c i j first second ih1 ih2 =>
    have ab := first.lt
    have bc := second.lt
    have hit : b ∈ p '' Icc l r := by
      rcases ep with ⟨x,y⟩ | ⟨x,y⟩
      · exact intermediate_value_Icc lr.le (cp.mono sub)
          (show b ∈ Icc (p l) (p r) by rw [x,y]; exact ⟨ab.le,bc.le⟩)
      · exact intermediate_value_Icc' lr.le (cp.mono sub)
          (show b ∈ Icc (p r) (p l) by rw [x,y]; exact ⟨ab.le,bc.le⟩)
    obtain ⟨t,ht,et⟩ := hit
    have ltr : l < t ∧ t < r := by
      refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
      · rintro rfl
        rcases ep with ⟨x,_⟩ | ⟨x,_⟩ <;> linarith
      · rintro rfl
        rcases ep with ⟨_,x⟩ | ⟨_,x⟩ <;> linarith
    have left := (Icc_subset_Icc le_rfl ht.2).trans sub
    have right := (Icc_subset_Icc ht.1 le_rfl).trans sub
    rw [Nat.mul_add]
    rcases ep with ⟨x,y⟩ | ⟨x,y⟩
    · exact (ih1 ltr.1 left al (ht.2.trans rb) (.inl ⟨x,et⟩)).join
        (ih2 ltr.2 right (al.trans ht.1) rb (.inl ⟨et,y⟩)) lt ht.1 ht.2
    · rw [Nat.add_comm]
      exact (ih2 ltr.1 left al (ht.2.trans rb) (.inr ⟨x,et⟩)).join
        (ih1 ltr.2 right (al.trans ht.1) rb (.inr ⟨et,y⟩)) lt ht.1 ht.2

end Branches

theorem trimCrossing {p : ℝ → ℝ} {a b A B : ℝ} (cp : ContinuousOn p (Icc a b))
    (ab : a < b) (AB : A < B) (cr : Crosses p A B a b) :
    ∃ i j : ℝ, a ≤ i ∧ i < j ∧ j ≤ b ∧
      ((p i = A ∧ p j = B) ∨ (p i = B ∧ p j = A)) := by
  rcases cr with ⟨l,r⟩ | ⟨l,r⟩
  · obtain ⟨i,hi,fi⟩ := intermediate_value_Icc ab.le cp
      (show A ∈ Icc (p a) (p b) from ⟨l, AB.le.trans r⟩)
    obtain ⟨j,hj,fj⟩ := intermediate_value_Icc hi.2 (cp.mono (Icc_subset_Icc hi.1 le_rfl))
      (show B ∈ Icc (p i) (p b) from ⟨fi.trans_le AB.le, r⟩)
    exact ⟨i,j,hi.1,hj.1.lt_of_ne (by rintro rfl; linarith),hj.2,Or.inl ⟨fi,fj⟩⟩
  · obtain ⟨i,hi,fi⟩ := intermediate_value_Icc' ab.le cp
      (show B ∈ Icc (p b) (p a) from ⟨r.trans AB.le,l⟩)
    obtain ⟨j,hj,fj⟩ := intermediate_value_Icc' hi.2 (cp.mono (Icc_subset_Icc hi.1 le_rfl))
      (show A ∈ Icc (p b) (p i) from ⟨r,AB.le.trans_eq fi.symm⟩)
    exact ⟨i,j,hi.1,hj.1.lt_of_ne (by rintro rfl; linarith),hj.2,Or.inr ⟨fi,fj⟩⟩

/-- Each new iterate multiplies the number of disjoint witnesses by the
number of branches. At the final level impose the identity as target. -/
theorem grow {h : ℝ → ℝ} (ch : ContinuousOn h J) (mh : MapsTo h J J)
    {A B : ℝ} {m : ℕ} (parts : Branches h A B A B m) (n : ℕ)
    {p : ℝ → ℝ} (cp : ContinuousOn p J) (mp : MapsTo p J J)
    {l r : ℝ} (sub : Icc l r ⊆ J) (al : A ≤ l) (lr : l < r)
    (rb : r ≤ B) (cr : Crosses p A B l r) :
    Counts (fun t => h^[n] (p t) = t) A B l r (m^n) := by
  induction n generalizing p l r with
  | zero =>
    rw [pow_zero]
    exact base (cp.mono sub) al lr rb cr
  | succ n ih =>
    obtain ⟨i,j,li,ij,jr,ep⟩ := trimCrossing (cp.mono sub) lr parts.lt cr
    have piece (x y : ℝ) (xy : x < y) (t : Icc x y ⊆ J) (ax : A ≤ x) (yb : y ≤ B)
        (hit : Crosses (h ∘ p) A B x y) :
        Counts (fun z => h^[n] ((h ∘ p) z) = z) A B x y (m^n) :=
      ih (ch.comp cp mp) (mh.comp mp) t ax xy yb hit
    rw [pow_succ]
    exact (parts.pull parts.lt cp piece ij ((Icc_subset_Icc li jr).trans sub)
      (al.trans li) (jr.trans rb) ep).enlarge li jr

/-- At least m^n distinct fixed points, even when the entire fixed set
of the iterate is infinite. -/
theorem Horseshoe.count {h : ℝ → ℝ} {m : ℕ} (hs : Horseshoe h m)
    (ch : ContinuousOn h J) (mh : MapsTo h J J) (n : ℕ) :
    ∃ S : Finset ℝ, S.card = m^n ∧ ∀ t ∈ S, t ∈ J ∧ h^[n] t = t := by
  obtain ⟨a,z,la,rz,parts⟩ := hs
  have sub : Icc a z ⊆ J := Icc_subset_Icc la rz
  obtain ⟨S,card,ok⟩ :=
    grow ch mh parts n (p := id) continuousOn_id (fun _ hx => hx)
      sub le_rfl parts.lt le_rfl (Or.inl ⟨le_rfl, le_rfl⟩)
  refine ⟨S,card,?_⟩
  intro x hx
  obtain ⟨same,l,r,_⟩ := ok x hx
  exact ⟨sub ⟨l,r⟩,same⟩

theorem FiveFold.horseshoe {h : ℝ → ℝ} (fold : FiveFold h) : Horseshoe h 5 := by
  obtain ⟨a,b,c,d,e,z,la,ab,bc,cd,de,ez,rz,p,q,r,s,t,u⟩ := fold
  have i : Branches h a z a b 1 := .one ab (.inr ⟨p,q⟩)
  have j := i.join (.one bc (.inl ⟨q,r⟩))
  have k := j.join (.one cd (.inr ⟨r,s⟩))
  have m := k.join (.one de (.inl ⟨s,t⟩))
  exact ⟨a,z,la,rz,m.join (.one ez (.inr ⟨t,u⟩))⟩

theorem FiveFold.count {h : ℝ → ℝ} (fold : FiveFold h)
    (ch : ContinuousOn h J) (mh : MapsTo h J J) (n : ℕ) :
    ∃ S : Finset ℝ, S.card = 5^n ∧ ∀ t ∈ S, t ∈ J ∧ h^[n] t = t :=
  fold.horseshoe.count ch mh n

theorem Horseshoe.swap {f g x m} (hs : Horseshoe (f ∘ g) m)
    (c : Config f g x) : Horseshoe (g ∘ f) m := by
  obtain ⟨a,b,la,rb,parts⟩ := hs
  exact ⟨a,b,la,rb,parts.congr (fun t ht => c.comm t ht) la rb⟩

theorem Horseshoe.unreflect {f g : ℝ → ℝ} {m : ℕ}
    (hs : Horseshoe (reflMap f ∘ reflMap g) m) : Horseshoe (f ∘ g) m := by
  obtain ⟨a,b,la,rb,parts⟩ := hs
  have eq : reflMap (reflMap f ∘ reflMap g) = f ∘ g := by
    funext t
    simp only [Function.comp_apply, reflMap, sub_sub_cancel]
  have y := parts.reflect
  rw [eq] at y
  exact ⟨_,_,sub_nonneg.mpr rb,sub_le_self 1 la,y⟩

end ElevenCrossing
