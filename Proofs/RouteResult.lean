import RouteWalk
import CoinTwo

/-! All coincidence orbits at eleven fixed points. -/
open Set OMA.S_mo_200568
namespace ElevenCrossing.Coincidence
variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {w : List ℕ} {z : ℝ}

def Settles (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ z ∈ meet f g, ∀ k ≥ N, f^[k] z ∈ ({x 4,x 8} : Set ℝ)

def EitherWay (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  Repeated f g x ∨ Repeated (reflMap f) (reflMap g) (reflPts x)

theorem endpoints (c : Config f g x) (t : Thin f g x) :
    IsLeast (fixComp f g) (x 1) ∧ IsGreatest (fixComp f g) (x 11) := by
  refine ⟨⟨⟨c.unit 1 (by decide) (by decide),c.marks 1 (by decide) (by decide)⟩,?_⟩,
    ⟨⟨c.unit 11 (by decide) (by decide),c.marks 11 (by decide) (by decide)⟩,?_⟩⟩
  · intro y hy
    exact le_of_not_gt fun a => t _ hy.1 (Or.inl a) hy.2
  · intro y hy
    exact le_of_not_gt fun a => t _ hy.1 (Or.inr a) hy.2

theorem PairOnly.settles (c : Config f g x) (t : Thin f g x)
    (pair : PairOnly f g x) : Settles f g x := by
  obtain ⟨lo,hi⟩ := endpoints c t
  obtain ⟨fa,ga,fb,gb,vals⟩ := pair
  have check (y : ℝ) (hy : y ∈ Icc (x 1) (x 11)) (eq : y ∈ meet f g) :
      f y ∈ ({x 4,x 8} : Set ℝ) := by
    rw [← vals]
    exact ⟨y,⟨eq,covers c hy⟩,rfl⟩
  have edge (y : ℝ) (hy : y ∈ Icc (x 1) (x 11)) (fix : y ∈ fixComp f g)
      (equal : f y = g y) : y ∈ ({x 4,x 8} : Set ℝ) := by
    have q := check y hy ⟨fix.1,equal⟩
    have u : f (f y) = y := by rw [equal]; exact fix.2
    rw [←u]
    rcases q with e|e
    · change f y = x 4 at e
      rw [e,fa]
      simp
    · change f y = x 8 at e
      rw [e,fb]
      simp
  have l : f (x 1) ≠ g (x 1) := by
    intro eq
    have q := edge _ ⟨le_rfl,hi.2 lo.1⟩ lo.1 eq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at q
    exact q.elim (c.xs (show 1 < 4 by decide)).ne (c.xs (show 1 < 8 by decide)).ne
  have u : f (x 11) ≠ g (x 11) := by
    intro eq
    have q := edge _ ⟨lo.2 hi.1,le_rfl⟩ hi.1 eq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at q
    exact q.elim (c.xs (show 4 < 11 by decide)).ne.symm (c.xs (show 8 < 11 by decide)).ne.symm
  obtain ⟨N,h⟩ := enter_span c.cf c.cg c.mf c.mg c.comm lo hi l u
  refine ⟨N+1,?_⟩
  intro z hz k hk
  obtain ⟨i,up,a⟩ := h z hz
  have stable : MapsTo f ({x 4,x 8} : Set ℝ) {x 4,x 8} := by
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl <;> simp [fa,fb]
  have first := check _ ⟨a.1.le,a.2.le⟩ (orbit_meet c hz i)
  rw [←Function.iterate_succ_apply' f i z] at first
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
  rw [Nat.add_comm,Function.iterate_add_apply]
  exact stable.iterate j first

theorem Repeated.swap (c : Config f g x) (h : Repeated g f x) : Repeated f g x := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,?_⟩
  intro z hz n
  obtain ⟨i,lo,hi,s⟩ := h z ⟨hz.1,hz.2.symm⟩ n
  simp only [iter_same c hz] at s
  exact ⟨i,lo,hi,s⟩

theorem EitherWay.swap (c : Config f g x) (h : EitherWay g f x) :
    EitherWay f g x := h.imp (Repeated.swap c) (Repeated.swap c.reflect)

theorem walkForward (c : Config f g x) (t : Thin f g x) (no : Apart f g)
    (r : Realizes f g x [3,4,7,8,11,10,9,6,5,2,1]) :
    Repeated f g x := by
  obtain ⟨m,v,b⟩ := track c t r
  obtain ⟨lo,hi⟩ := endpoints c t
  exact b.repeated c no r (enter_span c.cf c.cg c.mf c.mg c.comm lo hi
    (no _ lo.1) (no _ hi.1))

private theorem walkMirror (c : Config f g x) (t : Thin f g x) (no : Apart f g)
    (r : Realizes f g x [11,10,7,6,3,2,1,4,5,8,9]) : EitherWay f g x := by
  have h : Realizes (reflMap f) (reflMap g) (reflPts x) [3,4,7,8,11,10,9,6,5,2,1] := by
    intro k lo hi
    interval_cases k <;> constructor
    · exact mirrorStep (i := 1) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).1
    · exact mirrorStep (i := 1) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 11 (by decide) (by decide)).2
    · exact mirrorStep (i := 2) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).1
    · exact mirrorStep (i := 2) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 10 (by decide) (by decide)).2
    · exact mirrorStep (i := 3) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).1
    · exact mirrorStep (i := 3) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 9 (by decide) (by decide)).2
    · exact mirrorStep (i := 4) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).1
    · exact mirrorStep (i := 4) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 8 (by decide) (by decide)).2
    · exact mirrorStep (i := 5) (j := 11) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).1
    · exact mirrorStep (i := 5) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 7 (by decide) (by decide)).2
    · exact mirrorStep (i := 6) (j := 10) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).1
    · exact mirrorStep (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide) (r 6 (by decide) (by decide)).2
    · exact mirrorStep (i := 7) (j := 9) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).1
    · exact mirrorStep (i := 7) (j := 3) (by decide) (by decide) (by decide) (by decide) (r 5 (by decide) (by decide)).2
    · exact mirrorStep (i := 8) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).1
    · exact mirrorStep (i := 8) (j := 4) (by decide) (by decide) (by decide) (by decide) (r 4 (by decide) (by decide)).2
    · exact mirrorStep (i := 9) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).1
    · exact mirrorStep (i := 9) (j := 7) (by decide) (by decide) (by decide) (by decide) (r 3 (by decide) (by decide)).2
    · exact mirrorStep (i := 10) (j := 2) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).1
    · exact mirrorStep (i := 10) (j := 6) (by decide) (by decide) (by decide) (by decide) (r 2 (by decide) (by decide)).2
    · exact mirrorStep (i := 11) (j := 1) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).1
    · exact mirrorStep (i := 11) (j := 5) (by decide) (by decide) (by decide) (by decide) (r 1 (by decide) (by decide)).2
  exact Or.inr (walkForward c.reflect (t.reflect c) no.reverse h)

theorem walkThird (c : Config f g x) (t : Thin f g x) (no : Apart f g) (r : Realizes f g x w)
    (hw : w ∈ thirdClass) : EitherWay f g x := by
  simp only [thirdClass, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact Or.inl (walkForward c t no r)
  · apply EitherWay.swap c
    apply walkMirror c.swap (t.swap c) (no.swap c)
    intro k lo hi
    interval_cases k <;> exact (r _ lo hi).symm
  · apply EitherWay.swap c
    apply Or.inl
    apply walkForward c.swap (t.swap c) (no.swap c)
    intro k lo hi
    interval_cases k <;> exact (r _ lo hi).symm
  · exact walkMirror c t no r


variable (cf : ContinuousOn f J) (cg : ContinuousOn g J)
  (mf : MapsTo f J J) (mg : MapsTo g J J)
  (comm : ∀ t ∈ J, f (g t) = g (f t))
  (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))

include cf cg mf mg comm nc

theorem orbit_alternative (card : (fixComp f g).ncard = 11) :
    ∃ x, Config f g x ∧ IsLeast (fixComp f g) (x 1) ∧ IsGreatest (fixComp f g) (x 11) ∧
    ((PairOnly f g x ∧ Settles f g x ∧ Abundant (f ∘ g) ∧ SeparatedReturns (f ∘ g)) ∨ (Apart f g ∧ EitherWay f g x)) := by
  obtain ⟨x,w,c,thin,r,mem,_,con,_⟩ := eleven_classification cf cg mf mg comm nc card
  have fin : (fixComp f g).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have sub : marks11 x ⊆ fixComp f g := by
    rintro _ ⟨i,rfl⟩
    exact ⟨c.unit (i.val+1) (by omega) (by omega),c.marks (i.val+1) (by omega) (by omega)⟩
  have same : marks11 x = fixComp f g := by
    apply Set.eq_of_subset_of_ncard_le sub _ fin
    rw [card,ncard_marks11 c.xs]
  have all : Reciprocal.Exhausts f g x := by
    intro t ht et
    obtain ⟨i,hi⟩ := same.ge (show t ∈ fixComp f g from ⟨ht,et⟩)
    exact ⟨i.val+1,by omega,by omega,hi.symm⟩
  refine ⟨x,c,⟨⟨c.unit 1 (by decide) (by decide),c.marks 1 (by decide) (by decide)⟩,?_⟩,
    ⟨⟨c.unit 11 (by decide) (by decide),c.marks 11 (by decide) (by decide)⟩,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,lo,_,rfl⟩ := all _ hz.1 hz.2
    exact c.xs.monotone lo
  · intro z hz
    obtain ⟨i,_,hi,rfl⟩ := all _ hz.1 hz.2
    exact c.xs.monotone hi
  · rcases con with ⟨hw,_,_⟩|⟨hw,inf,sep⟩
    · have no := apartThird c all r hw
      exact Or.inr ⟨no,walkThird c thin no r hw⟩
    · have pair := firstTwo c thin r mem hw
      exact Or.inl ⟨pair,pair.settles c thin,inf,sep⟩


end ElevenCrossing.Coincidence
