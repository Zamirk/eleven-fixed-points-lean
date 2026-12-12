import Subdivision

/-!
# Counting with two different target intervals

A crossing of [A,B] gives five crossings of [A,B] and six of [M,B].
Starting further left at M gives one additional crossing of [A,B].
In all applications M ≤ A < B. At the final step it suffices to cover
[A,B], with one exception. For starts to the left of A, only [M,B] suffices.
-/

open Set

namespace ElevenCrossing

open Subdivision

def returns (init : ℕ) : ℕ → ℕ × ℕ
  | 0 => (init, 1)
  | n+1 =>
    let t := returns init n
    (5*t.1 + 6*t.2, 6*t.1 + 6*t.2)

inductive Blocks (h : ℝ → ℝ) (M A B : ℝ) : ℝ → ℝ → ℕ → ℕ → Prop
  | narrow {a b} (lt : a < b) (cr : Crosses h A B a b) : Blocks h M A B a b 1 0
  | broad {a b} (lt : a < b) (cr : Crosses h M B a b) : Blocks h M A B a b 0 1
  | join {a b c i j k l} (left : Blocks h M A B a b i j) (right : Blocks h M A B b c k l) :
      Blocks h M A B a c (i+k) (j+l)

namespace Blocks

variable {M A B a b : ℝ} {m n r s : ℕ} {h : ℝ → ℝ} {P : ℝ → Prop}

theorem lt (parts : Blocks h M A B a b m n) : a < b := by
  induction parts with
  | narrow u _ | broad u _ => exact u
  | join _ _ i j => exact i.trans j

theorem pull {L : ℝ} {p : ℝ → ℝ} (parts : Blocks h M A B a b m n) (lt : L < B)
    (cp : ContinuousOn p J)
    (piece : ∀ u v : ℝ, u < v → Icc u v ⊆ J → L ≤ u → v ≤ B →
      Crosses (h ∘ p) A B u v → Counts P L B u v r)
    (wide : ∀ u v : ℝ, u < v → Icc u v ⊆ J → L ≤ u → v ≤ B →
      Crosses (h ∘ p) M B u v → Counts P L B u v s)
    {l z : ℝ} (lr : l < z) (sub : Icc l z ⊆ J) (al : L ≤ l) (rb : z ≤ B)
    (ep : (p l = a ∧ p z = b) ∨ (p l = b ∧ p z = a)) :
    Counts P L B l z (m*r + n*s) := by
  induction parts generalizing l z with
  | narrow u cr =>
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    apply piece _ _ lr sub al rb
    simp only [Crosses, Function.comp_apply]
    rcases ep with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]
      exact cr
    · rw [x,y]
      rcases cr with ⟨v,w⟩ | ⟨v,w⟩
      · exact .inr ⟨w,v⟩
      · exact .inl ⟨w,v⟩
  | broad u cr =>
    simp only [Nat.one_mul, Nat.zero_mul, Nat.zero_add]
    apply wide _ _ lr sub al rb
    simp only [Crosses, Function.comp_apply]
    rcases ep with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]
      exact cr
    · rw [x,y]
      rcases cr with ⟨v,w⟩ | ⟨v,w⟩
      · exact .inr ⟨w,v⟩
      · exact .inl ⟨w,v⟩
  | @join a b c i j k q first second ih1 ih2 =>
    have ab := first.lt
    have bc := second.lt
    have hit : b ∈ p '' Icc l z := by
      rcases ep with ⟨x,y⟩ | ⟨x,y⟩
      · exact intermediate_value_Icc lr.le (cp.mono sub)
          (show b ∈ Icc (p l) (p z) by rw [x,y]; exact ⟨ab.le,bc.le⟩)
      · exact intermediate_value_Icc' lr.le (cp.mono sub)
          (show b ∈ Icc (p z) (p l) by rw [x,y]; exact ⟨ab.le,bc.le⟩)
    obtain ⟨t,ht,et⟩ := hit
    have ltr : l < t ∧ t < z := by
      refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
      · rintro rfl
        rcases ep with ⟨x,_⟩ | ⟨x,_⟩ <;> linarith
      · rintro rfl
        rcases ep with ⟨_,x⟩ | ⟨_,x⟩ <;> linarith
    have left := (Icc_subset_Icc le_rfl ht.2).trans sub
    have right := (Icc_subset_Icc ht.1 le_rfl).trans sub
    rw [show (i+k)*r+(j+q)*s = (i*r+j*s)+(k*r+q*s) by ring]
    rcases ep with ⟨x,y⟩ | ⟨x,y⟩
    · exact (ih1 ltr.1 left al (ht.2.trans rb) (.inl ⟨x,et⟩)).join
        (ih2 ltr.2 right (al.trans ht.1) rb (.inl ⟨et,y⟩)) lt ht.1 ht.2
    · rw [Nat.add_comm]
      exact (ih2 ltr.1 left al (ht.2.trans rb) (.inr ⟨x,et⟩)).join
        (ih1 ltr.2 right (al.trans ht.1) rb (.inr ⟨et,y⟩)) lt ht.1 ht.2


end Blocks

/-- The extra source interval on the left allows a sixth narrow branch. -/
def TwoTargets (h : ℝ → ℝ) : Prop :=
  ∃ M A B w p q : ℝ, 0 ≤ M ∧ M ≤ w ∧ w < A ∧ A ≤ p ∧ q ≤ B ∧ B ≤ 1 ∧
    Blocks h M A B p q 5 6 ∧ Blocks h M A B w q 6 6 ∧
    Crosses h A B w p

/-- The extra domain contributes the second term for positive n. -/
def guarantee (n : ℕ) : ℕ := (returns 1 n).1 + (returns 0 (n-1)).1

/-- A lower bound on fixed points, with no finiteness assumption. -/
def Growth (h : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ S : Finset ℝ, S.card = guarantee n ∧ ∀ t ∈ S, t ∈ J ∧ h^[n] t = t

theorem guarantee_recurrence (n : ℕ) :
    guarantee (n+3) = 11 * guarantee (n+2) + 6 * guarantee (n+1) := by
  simp only [guarantee, Nat.add_sub_cancel, show n+2-1 = n+1 by omega,
    show n+3-1 = n+2 by omega, returns]
  ring

theorem guarantee_lower (n : ℕ) : 11^n ≤ guarantee n := by
  suffices 11^n ≤ (returns 1 n).1 ∧ (returns 1 n).1 ≤ (returns 1 n).2 from
    this.1.trans (Nat.le_add_right _ _)
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    simp only [returns, pow_succ]
    omega

private theorem multiply {h : ℝ → ℝ} (ch : ContinuousOn h J) (mh : MapsTo h J J)
    {M A B w d e : ℝ} (ma : M ≤ w) (_wa : w < A) (ad : A ≤ d) (eb : e ≤ B)
    (small : Blocks h M A B d e 5 6) (big : Blocks h M A B w e 6 6)
    {L : ℝ} (ml : M ≤ L) {init : ℕ} (start : init = 0 ∨ init = 1 ∧ A ≤ L)
    (n : ℕ) {p : ℝ → ℝ} (cp : ContinuousOn p J) (mp : MapsTo p J J)
    {l r : ℝ} (sub : Icc l r ⊆ J) (al : L ≤ l) (lr : l < r) (rb : r ≤ B) :
    (Crosses p A B l r → Counts (fun t => h^[n] (p t) = t) L B l r (returns init n).1) ∧
    (Crosses p M B l r → Counts (fun t => h^[n] (p t) = t) L B l r (returns init n).2) := by
  have ab := al.trans_lt (lr.trans_le rb)
  induction n generalizing p l r with
  | zero =>
    constructor
    · intro cr
      rcases start with z | ⟨one,aa⟩
      · subst init
        exact ⟨∅,rfl,by simp⟩
      · subst init
        refine base (cp.mono sub) al lr rb ?_
        rcases cr with ⟨x,y⟩ | ⟨x,y⟩
        · exact .inl ⟨x.trans aa,y⟩
        · exact .inr ⟨x,y.trans aa⟩
    · intro cr
      refine base (cp.mono sub) al lr rb ?_
      rcases cr with ⟨x,y⟩ | ⟨x,y⟩
      · exact .inl ⟨x.trans ml,y⟩
      · exact .inr ⟨x,y.trans ml⟩
  | succ n ih =>
    have step {a : ℝ} {i j : ℕ} (parts : Blocks h M A B a e i j)
        (hit : Crosses p a e l r) :
        Counts (fun t => h^[n+1] (p t) = t) L B l r
          (i*(returns init n).1 + j*(returns init n).2) := by
      obtain ⟨s,t,ls,st,tr,ep⟩ := trimCrossing (cp.mono sub) lr parts.lt hit
      have baseCase {x y : ℝ} (xy : x < y) (sub' : Icc x y ⊆ J) (ax : L ≤ x) (yb : y ≤ B) :=
        ih (ch.comp cp mp) (mh.comp mp) sub' ax xy yb
      exact (parts.pull (P := fun z => h^[n] ((h ∘ p) z) = z) ab cp
        (fun _ _ xy s' a' b' => (baseCase xy s' a' b').1)
        (fun _ _ xy s' a' b' => (baseCase xy s' a' b').2)
        st ((Icc_subset_Icc ls tr).trans sub) (al.trans ls) (tr.trans rb) ep).enlarge ls tr
    constructor
    · intro cr
      apply step small
      rcases cr with ⟨x,y⟩ | ⟨x,y⟩
      · exact .inl ⟨x.trans ad,eb.trans y⟩
      · exact .inr ⟨eb.trans x,y.trans ad⟩
    · intro cr
      apply step big
      rcases cr with ⟨x,y⟩ | ⟨x,y⟩
      · exact .inl ⟨x.trans ma,eb.trans y⟩
      · exact .inr ⟨eb.trans x,y.trans ma⟩

theorem TwoTargets.count {h : ℝ → ℝ} (parts : TwoTargets h)
    (ch : ContinuousOn h J) (mh : MapsTo h J J) : Growth h := by
  classical
  obtain ⟨M,A,B,w,d,e,l,ma,wa,ad,eb,r,small,big,extra⟩ := parts
  have sub : Icc M B ⊆ J := Icc_subset_Icc l r
  have low := ma.trans wa.le
  have de := small.lt
  have ab := ad.trans_lt (de.trans_le eb)
  have wd := wa.trans_le ad
  intro n
  cases n with
  | zero =>
    exact ⟨{A},rfl,by
      intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨sub ⟨low,ab.le⟩,rfl⟩⟩
  | succ n =>
    have inner {x y : ℝ} (xy : x < y) (sub' : Icc x y ⊆ J) (ax : A ≤ x) (yb : y ≤ B) :=
      multiply ch mh ma wa ad eb small big low (init := 1) (.inr ⟨rfl,le_rfl⟩) n
        ch mh sub' ax xy yb
    have major : Counts (fun t => h^[n+1] t = t) A B d e (returns 1 (n+1)).1 := by
      exact small.pull (L := A) (p := id) (r := (returns 1 n).1) (s := (returns 1 n).2)
        ab continuousOn_id (fun _ _ xy s' a' b' => (inner xy s' a' b').1)
        (fun _ _ xy s' a' b' => (inner xy s' a' b').2) de
        ((Icc_subset_Icc (low.trans ad) eb).trans sub) ad eb (.inl ⟨rfl,rfl⟩)
    have minor : Counts (fun t => h^[n+1] t = t) M B w d (returns 0 n).1 :=
      (multiply ch mh ma wa ad eb small big le_rfl (init := 0) (.inl rfl) n ch mh
        ((Icc_subset_Icc ma (de.le.trans eb)).trans sub) ma wd (de.le.trans eb)).1 extra
    obtain ⟨S,sc,so⟩ := major
    obtain ⟨T,tc,toT⟩ := minor
    have dj : Disjoint S T := by
      refine Finset.disjoint_left.mpr ?_
      intro t ts tt
      have left := (so t ts).2.1
      obtain ⟨_,_,u,_,e'⟩ := toT t tt
      exact (de.trans_le eb).not_ge ((e'.resolve_left (not_lt_of_ge left)) ▸ u)
    refine ⟨S ∪ T,?_,?_⟩
    · rw [Finset.card_union_of_disjoint dj, sc, tc]
      rfl
    intro t ht
    rcases Finset.mem_union.mp ht with s | s
    · obtain ⟨fix,x,y,_⟩ := so t s
      exact ⟨sub ⟨(low.trans ad).trans x,y.trans eb⟩,fix⟩
    · obtain ⟨fix,x,y,_⟩ := toT t s
      exact ⟨sub ⟨ma.trans x,y.trans (de.le.trans eb)⟩,fix⟩

theorem Growth.swap {f g x} (many : Growth (f ∘ g)) (c : Config f g x) :
    Growth (g ∘ f) := by
  intro n
  obtain ⟨S,card,hS⟩ := many n
  refine ⟨S,card,?_⟩
  intro t ht
  obtain ⟨u,fix⟩ := hS t ht
  have same (j : ℕ) : (g ∘ f)^[j] t = (f ∘ g)^[j] t := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (c.comm _ ((c.mf.comp c.mg).iterate j u)).symm
  exact ⟨u,(same n).trans fix⟩

theorem Growth.unreflect {f g : ℝ → ℝ} (many : Growth (reflMap f ∘ reflMap g)) :
    Growth (f ∘ g) := by
  classical
  intro n
  obtain ⟨S,card,hS⟩ := many n
  let R := fun t : ℝ => 1 - t
  have inj : Function.Injective R := by
    intro t s h
    change 1 - t = 1 - s at h
    linarith
  refine ⟨S.image R, (Finset.card_image_of_injective S inj).trans card,?_⟩
  intro t ht
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨unit,fix⟩ := hS y hy
  have same (j : ℕ) : (f ∘ g)^[j] (R y) = R ((reflMap f ∘ reflMap g)^[j] y) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [R, Function.comp_apply, reflMap, sub_sub_cancel]
  exact ⟨⟨sub_nonneg.mpr unit.2,sub_le_self 1 unit.1⟩,(same n).trans (congrArg R fix)⟩

end ElevenCrossing
