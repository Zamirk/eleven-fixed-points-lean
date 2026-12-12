import JointCases

/-!
# Thirteen simultaneous preimages

A repeated input is outside X but gives the same two outputs as a member
of X, where X is the fixed set of the composition. These are additional
preimages, not additional fixed points.
-/

open Set OMA.S_mo_200568
namespace ElevenCrossing.Joint

variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {i j : ℕ}

def repeats (f g : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ J ∧ t ∉ fixComp f g ∧ ∃ y ∈ fixComp f g, f t = f y ∧ g t = g y}

def both (f g : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ J ∧ f t ∈ fixComp f g ∧ g t ∈ fixComp f g}

theorem Repeat.off (h : Repeat f g x i j) (c : Config f g x)
    (il : 1 ≤ i) (ih : i ≤ 11) (jl : 1 ≤ j) (jh : j < 11) :
    ∃ t ∈ Ioo (x j) (x (j+1)), t ∈ repeats f g := by
  obtain ⟨t,ht,ft,gt⟩ := h
  have m := c.marks i il ih
  refine ⟨t,ht,⟨(c.unit j jl jh.le).1.trans ht.1.le,ht.2.le.trans
    (c.unit (j+1) (by omega) jh).2⟩,?_,x i,⟨c.unit i il ih,m⟩,ft,gt⟩
  intro e
  have te : t = x i := e.2.symm.trans ((congrArg f gt).trans m)
  rcases le_or_gt i j with l|r
  · exact ht.1.not_ge (te.trans_le (c.xs.monotone l))
  · exact ht.2.not_ge ((c.xs.monotone (show j+1 ≤ i from r)).trans_eq te.symm)

theorem four (c : Config f g x) (h : OuterFour f g x) :
    ∃ a ∈ repeats f g, ∃ b ∈ repeats f g, ∃ s ∈ repeats f g, ∃ t ∈ repeats f g,
      a < b ∧ b < s ∧ s < t := by
  rcases h with ⟨p,q,r,u⟩|⟨p,q,r,u⟩
  all_goals
    obtain ⟨a,ha,ea⟩ := p.off c (by decide) (by decide) (by decide) (by decide)
    obtain ⟨b,hb,eb⟩ := q.off c (by decide) (by decide) (by decide) (by decide)
    obtain ⟨s,hs,es⟩ := r.off c (by decide) (by decide) (by decide) (by decide)
    obtain ⟨t,ht,et⟩ := u.off c (by decide) (by decide) (by decide) (by decide)
    exact ⟨a,ea,b,eb,s,es,t,et,
      ha.2.trans ((c.xs (show 3 < 4 by decide)).trans hb.1),
      hb.2.trans ((c.xs (show 5 < 7 by decide)).trans hs.1),
      hs.2.trans ((c.xs (show 8 < 9 by decide)).trans ht.1)⟩

theorem two (c : Config f g x) (h : Pattern f g x) :
    ∃ a ∈ repeats f g, ∃ b ∈ repeats f g, a < x 6 ∧ x 6 < b := by
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨_,p,q,_⟩|⟨_,p,q,_⟩
  all_goals
    obtain ⟨a,ha,ea⟩ := p.off c (by decide) (by decide) (by decide) (by decide)
    obtain ⟨b,hb,eb⟩ := q.off c (by decide) (by decide) (by decide) (by decide)
    refine ⟨a,ea,b,eb,ha.2.trans (c.xs ?_), (c.xs ?_).trans hb.1⟩ <;> decide

variable (cf : ContinuousOn f J) (cg : ContinuousOn g J)
  (mf : MapsTo f J J) (mg : MapsTo g J J)
  (comm : ∀ t ∈ J, f (g t) = g (f t))
  (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))

include mf mg comm in
theorem stable {t : ℝ} (ht : t ∈ fixComp f g) : t ∈ both f g := by
  have eq := (comm t ht.1).symm.trans ht.2
  exact ⟨ht.1, ⟨mf ht.1,congrArg f eq⟩,mg ht.1,
    (comm (g t) (mg ht.1)).trans (congrArg g ht.2)⟩

include mf mg comm in
theorem repeated {t : ℝ} (ht : t ∈ repeats f g) : t ∈ both f g := by
  obtain ⟨jt,_,s,hs,ef,eg⟩ := ht
  obtain ⟨_,a,b⟩ := stable mf mg comm hs
  exact ⟨jt,ef.symm ▸ a,eg.symm ▸ b⟩

include cf cg mf mg comm nc

theorem extra (card : (fixComp f g).ncard = 11) :
    ∃ a ∈ repeats f g, ∃ b ∈ repeats f g, ∃ u ∈ fixComp f g, a < u ∧ u < b := by
  obtain ⟨x,_,c,t,r,m,_⟩ := eleven_classification cf cg mf mg comm nc card
  obtain ⟨a,ha,b,hb,h⟩ := two c (patterns c t r m)
  exact ⟨a,ha,b,hb,x 6,⟨c.unit 6 (by decide) (by decide),c.marks 6 (by decide) (by decide)⟩,h⟩

theorem extraFour (card : (fixComp f g).ncard = 11)
    {n : ℕ} (hn : 2 ≤ n) (finite : {t | t ∈ J ∧ (f ∘ g)^[n] t = t}.Finite) :
    ∃ a ∈ repeats f g, ∃ b ∈ repeats f g, ∃ s ∈ repeats f g, ∃ t ∈ repeats f g,
      a < b ∧ b < s ∧ s < t := by
  obtain ⟨x,_,c,t,r,_,_,con,_⟩ := eleven_classification cf cg mf mg comm nc card
  rcases con with ⟨hw,_⟩|⟨_,inf,_⟩
  · exact four c (third c t r hw)
  · exact (inf n hn (finite.subset fun _ ht => ⟨ht.1,ht.2.1⟩)).elim

/-- At least thirteen inputs send both coordinates into the fixed set. -/
theorem thirteen :
    ∃ S : Finset ℝ, S.card = 13 ∧ ∀ t ∈ S, t ∈ both f g := by
  classical
  by_cases fin : (fixComp f g).Finite
  · rcases size_gap cf cg mf mg comm nc fin with card|h
    · obtain ⟨a,ha,b,hb,u,_,au,ub⟩ := extra cf cg mf mg comm nc card
      have nb : b ∉ fin.toFinset := fun h => hb.2.1 (fin.mem_toFinset.mp h)
      have na : a ∉ insert b fin.toFinset := by
        intro h
        rcases Finset.mem_insert.mp h with e|e
        · exact (au.trans ub).ne e
        · exact ha.2.1 (fin.mem_toFinset.mp e)
      refine ⟨insert a (insert b fin.toFinset),?_,?_⟩
      · rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb,
           ← Set.ncard_eq_toFinset_card _ fin,card]
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact repeated mf mg comm ha
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact repeated mf mg comm hb
        exact stable mf mg comm (fin.mem_toFinset.mp ht)
    · rw [Set.ncard_eq_toFinset_card _ fin] at h
      obtain ⟨S,hS,sz⟩ := Finset.exists_subset_card_eq h
      exact ⟨S,sz,fun _ ht => stable mf mg comm (fin.mem_toFinset.mp (hS ht))⟩
  · obtain ⟨S,hS,sz⟩ := (show (fixComp f g).Infinite from fin).exists_subset_card_eq 13
    exact ⟨S,sz,fun _ ht => stable mf mg comm (hS ht)⟩

end ElevenCrossing.Joint
