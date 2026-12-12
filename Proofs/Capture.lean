import Agreement

/-! Compactness and the intermediate value theorem force a common orbit
to enter the open span of the fixed set. The result is independent of
the classification and does not assume finitely many fixed points. -/
namespace ElevenCrossing.Coincidence
open Set OMA.S_mo_200568
variable {f g : ℝ → ℝ} {S : Set ℝ} {l r : ℝ}

/-- The current locations of trajectories that spent all of their
first n+1 positions in S. -/
def tails (f : ℝ → ℝ) (S : Set ℝ) : ℕ → Set ℝ
  | 0 => S
  | n+1 => S ∩ f '' tails f S n

private theorem tails_sub (f : ℝ → ℝ) (S : Set ℝ) (n : ℕ) :
    tails f S n ⊆ S := by
  cases n with
  | zero => exact Set.Subset.rfl
  | succ n => exact inter_subset_left

private theorem tails_descend (f : ℝ → ℝ) (S : Set ℝ) (n : ℕ) :
    tails f S (n+1) ⊆ tails f S n := by
  induction n with
  | zero => exact tails_sub f S 1
  | succ n ih => exact inter_subset_inter_right S (image_mono ih)

private theorem tails_compact (cf : ContinuousOn f J) (compact : IsCompact S)
    (sub : S ⊆ J) (n : ℕ) : IsCompact (tails f S n) := by
  induction n with
  | zero => exact compact
  | succ n ih =>
    exact (ih.image_of_continuousOn (cf.mono ((tails_sub f S n).trans sub))).inter_left
      compact.isClosed

theorem limit_preimages (cf : ContinuousOn f J) (compact : IsCompact S)
    (sub : S ⊆ J) (long : ∀ n, (tails f S n).Nonempty) :
    ∃ T ⊆ S, IsCompact T ∧ T.Nonempty ∧ T ⊆ f '' T := by
  have K := tails_compact cf compact sub
  have closed (n : ℕ) := (K n).isClosed
  have ne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ (tails_descend f S) long (K 0) closed
  have inc : (⋂ n, tails f S n) ⊆ S := iInter_subset _ 0
  refine ⟨_,inc,compact.of_isClosed_subset (isClosed_iInter closed) inc,ne,?_⟩
  intro p hp
  let A := fun n => {z ∈ tails f S n | f z = p}
  have cl (n : ℕ) : IsClosed (A n) :=
    (closed n).isClosed_eq (cf.mono ((tails_sub f S n).trans sub)) continuousOn_const
  have down (n : ℕ) : A (n+1) ⊆ A n :=
    fun _ hz => ⟨tails_descend f S n hz.1,hz.2⟩
  have hits (n : ℕ) : (A n).Nonempty := by
    have hh : p ∈ S ∩ f '' tails f S n := mem_iInter.mp hp (n+1)
    exact hh.2
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A down hits ((K 0).of_isClosed_subset (cl 0) (fun _ h => h.1)) cl
  exact ⟨z,mem_iInter.mpr fun n => (mem_iInter.mp hz n).1,(mem_iInter.mp hz 0).2⟩

private theorem outer_signs (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (lo : IsLeast (fixComp f g) l) (hi : IsGreatest (fixComp f g) r) :
    (∀ y ∈ J, y < l → y < f (g y)) ∧ (∀ y ∈ J, r < y → f (g y) < y) := by
  have cont : ContinuousOn (fun t => f (g t)-t) J := (cf.comp cg mg).sub continuousOn_id
  constructor
  · intro y hy lt
    by_contra! h
    have sub : Icc 0 y ⊆ J := Icc_subset_Icc le_rfl hy.2
    have t : 0 ≤ f (g 0) - 0 := sub_nonneg.mpr (mf (mg (show (0:ℝ) ∈ J from
      ⟨le_rfl,zero_le_one⟩))).1
    obtain ⟨p,hp,e⟩ := intermediate_value_Icc' hy.1 (cont.mono sub)
      (show 0 ∈ Icc (f (g y)-y) (f (g 0)-0) from ⟨sub_nonpos.mpr h,t⟩)
    exact lt.not_ge ((lo.2 ⟨sub hp,sub_eq_zero.mp e⟩).trans hp.2)
  · intro y hy gt
    by_contra! h
    have sub : Icc y 1 ⊆ J := Icc_subset_Icc hy.1 le_rfl
    have t : f (g 1) - 1 ≤ 0 := sub_nonpos.mpr (mf (mg (show (1:ℝ) ∈ J from
      ⟨zero_le_one,le_rfl⟩))).2
    obtain ⟨p,hp,e⟩ := intermediate_value_Icc' hy.2 (cont.mono sub)
      (show 0 ∈ Icc (f (g 1)-1) (f (g y)-y) from ⟨t,sub_nonneg.mpr h⟩)
    exact gt.not_ge (hp.1.trans (hi.2 ⟨sub hp,sub_eq_zero.mp e⟩))

theorem no_outer_set (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (comm : ∀ t ∈ J, f (g t) = g (f t))
    (lo : IsLeast (fixComp f g) l) (hi : IsGreatest (fixComp f g) r)
    (sub : S ⊆ meet f g) (out : ∀ z ∈ S, z < l ∨ r < z)
    (compact : IsCompact S) (ne : S.Nonempty) (back : S ⊆ f '' S) : False := by
  obtain ⟨a,ha⟩ := compact.exists_isLeast ne
  obtain ⟨d,hd⟩ := compact.exists_isGreatest ne
  obtain ⟨p,hp,pa⟩ := back ha.1
  obtain ⟨q,hq,qd⟩ := back hd.1
  obtain ⟨left,right⟩ := outer_signs cf cg mf mg lo hi
  have marks (t : ℝ) (h : t ∈ fixComp f g) : f t ∈ fixComp f g := by
    refine ⟨mf h.1,?_⟩
    rw [←comm t h.1,h.2]
  have low := marks _ lo.1
  have high := marks _ hi.1
  have avoid (t : ℝ) (ht : t ∈ S) (lt : t < l)
      (hit : p ∈ f '' Icc t l) : False := by
    obtain ⟨u,hu,fu⟩ := hit
    have iu : u ∈ J := Icc_subset_Icc (sub ht).1.1 lo.1.1.2 hu
    have val : f (g u) = a := by rw [comm u iu,fu,←(sub hp).2,pa]
    rcases hu.2.eq_or_lt with e|e
    · rw [e,lo.1.2] at val
      exact lt.not_ge (val.trans_le (ha.2 ht))
    · exact (left _ iu e).not_ge (val.trans_le ((ha.2 ht).trans hu.1))
  have pHigh : r < p := by
    refine (out _ hp).resolve_left fun h => avoid p hp h ?_
    have dom := Icc_subset_Icc (sub hp).1.1 lo.1.1.2
    exact intermediate_value_Icc h.le (cf.mono dom)
      (show p ∈ Icc (f p) (f l) from ⟨pa.trans_le (ha.2 hp),h.le.trans (lo.2 low)⟩)
  have qLow : q < l := by
    refine (out _ hq).resolve_right fun h => ?_
    have dom := Icc_subset_Icc hi.1.1.1 (sub hq).1.2
    obtain ⟨u,hu,fu⟩ := intermediate_value_Icc h.le (cf.mono dom)
      (show q ∈ Icc (f r) (f q) from ⟨(hi.2 high).trans h.le,(hd.2 hq).trans_eq qd.symm⟩)
    have val : f (g u) = d := by rw [comm u (dom hu),fu,←(sub hq).2,qd]
    rcases hu.1.eq_or_lt with e|e
    · rw [←e,hi.1.2] at val
      exact h.not_ge ((hd.2 hq).trans_eq val.symm)
    · exact (right _ (dom hu) e).not_ge ((hu.2.trans (hd.2 hq)).trans_eq val.symm)
  exact avoid _ hq qLow (intermediate_value_Icc' qLow.le
    (cf.mono (Icc_subset_Icc (sub hq).1.1 lo.1.1.2))
    (show p ∈ Icc (f l) (f q) from
      ⟨(hi.2 low).trans pHigh.le,(hd.2 hp).trans_eq qd.symm⟩))

def Enters (f g : ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ N : ℕ, ∀ z ∈ meet f g, ∃ i ≤ N, f^[i] z ∈ Ioo l r

/-- Uniform entry with no assumption on the number of fixed points. -/
theorem enter_span (cf : ContinuousOn f J) (cg : ContinuousOn g J)
    (mf : MapsTo f J J) (mg : MapsTo g J J)
    (comm : ∀ t ∈ J, f (g t) = g (f t))
    (lo : IsLeast (fixComp f g) l) (hi : IsGreatest (fixComp f g) r)
    (hl : f l ≠ g l) (hr : f r ≠ g r) : Enters f g l r := by
  let S := meet f g ∩ (Ioo l r)ᶜ
  have compact : IsCompact S := by
    have closed : IsClosed (meet f g) := isClosed_Icc.isClosed_eq cf cg
    exact (isCompact_Icc.of_isClosed_subset closed
      (show meet f g ⊆ J from fun _ h => h.1)).inter_right isOpen_Ioo.isClosed_compl
  have sub : S ⊆ meet f g := inter_subset_left
  have unit : S ⊆ J := fun _ h => (sub h).1
  have out (z : ℝ) (hz : z ∈ S) : z < l ∨ r < z := by
    rcases lt_or_ge z l with a|a
    · exact Or.inl a
    have lz := a.lt_of_ne (by rintro rfl; exact hl hz.1.2)
    apply Or.inr
    exact lt_of_not_ge fun b => hz.2 ⟨lz,b.lt_of_ne (by rintro rfl; exact hr hz.1.2)⟩
  by_contra! h
  unfold Enters at h
  push Not at h
  have long (n : ℕ) : (tails f S n).Nonempty := by
    obtain ⟨z,hz,away⟩ := h n
    have same (i : ℕ) : f^[i] z ∈ meet f g := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨mf ih.1,(congrArg f ih.2).trans (comm _ ih.1)⟩
    have lasts (i : ℕ) (u : i ≤ n) : f^[i] z ∈ tails f S i := by
      have inside : f^[i] z ∈ S := ⟨same i,away i u⟩
      induction i with
      | zero => exact inside
      | succ i ih =>
        exact ⟨inside,_,ih (by omega) ⟨same _,away _ (by omega)⟩,
          (Function.iterate_succ_apply' f i z).symm⟩
    exact ⟨_,lasts n le_rfl⟩
  obtain ⟨T,ts,ct,ne,back⟩ := limit_preimages cf compact unit long
  exact no_outer_set cf cg mf mg comm lo hi (ts.trans sub) (fun z hz => out z (ts hz)) ct ne back

end ElevenCrossing.Coincidence
