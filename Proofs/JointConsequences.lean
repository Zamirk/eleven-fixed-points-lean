import JointCount

/-! Consequences for the joint inverse image and for maps without repeated pairs. -/
open Set OMA.S_mo_200568
namespace ElevenCrossing.Joint

variable {f g : ℝ → ℝ}
  (cf : ContinuousOn f J) (cg : ContinuousOn g J)
  (mf : MapsTo f J J) (mg : MapsTo g J J)
  (comm : ∀ t ∈ J, f (g t) = g (f t))
  (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))

include mf mg comm in
/-- Simultaneous preimages outside the fixed set are exactly the repeated pairs. -/
theorem decomposition : both f g = fixComp f g ∪ repeats f g := by
  ext t
  constructor
  · intro ht
    rcases ht with ⟨jt,ft,gt⟩
    by_cases h : t ∈ fixComp f g
    · exact Or.inl h
    · right
      have e : f (f (g t)) = f t := by rw [comm t jt,ft.2]
      have d : g (f (g t)) = g t := (comm _ (mg jt)).symm.trans gt.2
      exact ⟨jt,h,f (g t),⟨mf (mg jt),congrArg f d⟩,e.symm,d.symm⟩
  · rintro (ht|ht)
    · exact stable mf mg comm ht
    · exact repeated mf mg comm ht

include cf cg mf mg comm nc

/-- If exactly eleven points are fixed and some later iterate has only
finitely many fixed points, both coordinates enter X at 15 or more inputs. -/
theorem fifteen (card : (fixComp f g).ncard = 11)
    {n : ℕ} (hn : 2 ≤ n) (finite : {t | t ∈ J ∧ (f ∘ g)^[n] t = t}.Finite) :
    ∃ S : Finset ℝ, S.card = 15 ∧ ∀ t ∈ S, t ∈ both f g := by
  classical
  obtain ⟨a,ha,b,hb,s,hs,t,ht,ab,bs,st⟩ := extraFour cf cg mf mg comm nc card hn finite
  have fin := Set.finite_of_ncard_ne_zero (show (fixComp f g).ncard ≠ 0 by omega)
  let T : Finset ℝ := {a,b,s,t}
  have Tsub : ∀ z ∈ T, z ∈ repeats f g := by
    intro z hz
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have dis : Disjoint T fin.toFinset := by
    exact Finset.disjoint_left.mpr fun z h k => (Tsub z h).2.1 (fin.mem_toFinset.mp k)
  have size : T.card = 4 := by
    have ns : s ∉ ({t} : Finset ℝ) := by simpa using st.ne
    have nb : b ∉ ({s,t} : Finset ℝ) := by simp [bs.ne,(bs.trans st).ne]
    have na : a ∉ ({b,s,t} : Finset ℝ) := by simp [ab.ne,(ab.trans bs).ne,(ab.trans (bs.trans st)).ne]
    unfold T
    rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb,
      Finset.card_insert_of_notMem ns,Finset.card_singleton]
  refine ⟨T ∪ fin.toFinset,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,size,← Set.ncard_eq_toFinset_card _ fin,card]
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact repeated mf mg comm (Tsub _ h)
    · exact stable mf mg comm (fin.mem_toFinset.mp h)

/-- Injectivity is needed only among simultaneous preimages of X. -/
theorem injective_bound
    (inj : InjOn (fun t => (f t,g t)) (both f g))
    (fin : (fixComp f g).Finite) : 13 ≤ (fixComp f g).ncard := by
  rcases size_gap cf cg mf mg comm nc fin with card|h
  · obtain ⟨a,ha,_⟩ := extra cf cg mf mg comm nc card
    have ha' := repeated mf mg comm ha
    obtain ⟨_,outside,b,hb,ef,eg⟩ := ha
    have e : a = b := inj ha' (stable mf mg comm hb) (Prod.ext ef eg)
    exact (outside (e.symm ▸ hb)).elim
  · exact h

end ElevenCrossing.Joint
