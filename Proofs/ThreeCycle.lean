import RouteResult

/-! No agreement point returns after three steps when there are exactly
eleven fixed points of the composition. Both maps must act in the
same direction on a cycle for this obstruction to apply. -/
open Set OMA.S_mo_200568
namespace ElevenCrossing.Coincidence
variable {f g : ℝ → ℝ} {x : ℕ → ℝ} {z : ℝ}

theorem Repeated.no_three (xs : StrictMono x) (h : Repeated f g x)
    (hz : z ∈ meet f g) : f^[3] z ≠ z := by
  intro eq
  obtain ⟨_,h⟩ := h
  obtain ⟨k,_,_,s⟩ := h _ hz 0
  exact s.distinct_ends xs (by rw [Function.iterate_add_apply,eq])

theorem EitherWay.no_three (c : Config f g x) (h : EitherWay f g x)
    (hz : z ∈ meet f g) : f^[3] z ≠ z := by
  rcases h with direct|flip
  · exact direct.no_three c.xs hz
  · intro eq
    have mem : 1-z ∈ meet (reflMap f) (reflMap g) :=
      ⟨⟨sub_nonneg.mpr hz.1.2,sub_le_self _ hz.1.1⟩,
        by simp only [reflMap,sub_sub_cancel,hz.2]⟩
    exact flip.no_three c.reflect.xs mem (by rw [mirrored_iterate,eq])

theorem Settles.no_three (c : Config f g x) (pair : PairOnly f g x)
    (h : Settles f g x) (hz : z ∈ meet f g) : f^[3] z ≠ z := by
  intro eq
  obtain ⟨N,h⟩ := h
  have far := h z hz N le_rfl
  have repeatAt : f^[N+3] z = f^[N] z := by rw [Function.iterate_add_apply,eq]
  rw [Nat.add_comm,Function.iterate_add_apply] at repeatAt
  change f (f (f (f^[N] z))) = f^[N] z at repeatAt
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at far
  have low := c.xs (show 4 < 8 by decide)
  obtain ⟨a,_,b,_,_⟩ := pair
  rcases far with u|u
  · rw [u,a,b,a] at repeatAt
    exact low.ne.symm repeatAt
  · rw [u,b,a,b] at repeatAt
    exact low.ne repeatAt

variable (cf : ContinuousOn f J) (cg : ContinuousOn g J)
  (mf : MapsTo f J J) (mg : MapsTo g J J)
  (comm : ∀ t ∈ J, f (g t) = g (f t))
  (nc : ∀ t ∈ J, ¬ (f t = t ∧ g t = t))
include cf cg mf mg comm nc

theorem no_three_at_eleven (card : (fixComp f g).ncard = 11)
    (hz : z ∈ meet f g) : f^[3] z ≠ z ∧ g^[3] z ≠ z := by
  obtain ⟨x,c,_,_,h⟩ := orbit_alternative cf cg mf mg comm nc card
  rw [iter_same c hz]
  refine (fun e => And.intro e e) ?_
  rcases h with ⟨pair,settles,_⟩|⟨_,repeated⟩
  · exact settles.no_three c pair hz
  · exact repeated.no_three c hz

/-- Only one equality of outputs is needed. Commutation propagates it. -/
theorem thirteen_if_three (fin : (fixComp f g).Finite) (hz : z ∈ J) (same : f z = g z)
    (back : f (f (f z)) = z) : 13 ≤ (fixComp f g).ncard := by
  rcases size_gap cf cg mf mg comm nc fin with card|h
  · exact ((no_three_at_eleven cf cg mf mg comm nc card ⟨hz,same⟩).1 back).elim
  · exact h

theorem thirteen_if_three_witnesses (hz : z ∈ J) (same : f z = g z)
    (back : f (f (f z)) = z) :
    ∃ S : Finset ℝ, S.card = 13 ∧ ∀ t ∈ S, t ∈ J ∧ f (g t) = t := by
  have bound : 13 ≤ (fixComp f g).encard := by
    rcases (fixComp f g).finite_or_infinite with fin|inf
    · have h := thirteen_if_three cf cg mf mg comm nc fin hz same back
      rw [← Set.Finite.cast_ncard_eq fin]
      exact_mod_cast h
    · rw [inf.encard_eq]
      exact le_top
  obtain ⟨S,hS,k⟩ := Set.exists_subset_encard_eq bound
  have fin : S.Finite := Set.encard_ne_top_iff.mp (by rw [k];simp)
  refine ⟨fin.toFinset,?_,fun t ht => hS (fin.mem_toFinset.mp ht)⟩
  rw [←Set.ncard_eq_toFinset_card _ fin]
  exact_mod_cast (fin.cast_ncard_eq.trans k)

theorem repeated_if_finite_later (card : (fixComp f g).ncard = 11)
    {n : ℕ} (hn : 2 ≤ n) (finite : {t | t ∈ J ∧ (f ∘ g)^[n] t = t}.Finite) :
    ∃ x, Config f g x ∧ Apart f g ∧ EitherWay f g x := by
  obtain ⟨x,c,_,_,h⟩ := orbit_alternative cf cg mf mg comm nc card
  rcases h with ⟨_,_,inf,_⟩|rest
  · exact (inf n hn (finite.subset fun _ ht => ⟨ht.1,ht.2.1⟩)).elim
  · exact ⟨_,c,rest⟩

end ElevenCrossing.Coincidence
