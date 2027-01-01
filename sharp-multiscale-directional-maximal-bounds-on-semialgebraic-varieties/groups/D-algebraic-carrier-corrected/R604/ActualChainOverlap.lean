module
public import R604.ActualChainFrequency

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

theorem chain_interval_overlap_point {α:Type*} {n:ℕ} (I:Finset α) (u v:α→ℝ)
    {a c:ℝ} (b:ℕ) (X:ℕ→ℝ→Ambient n)
    (hSub:∀i∈I,Ioo (u i) (v i)⊆Ioo a c)
    (hDisj:∀i∈I,∀j∈I,i≠j→Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (ξ:Ambient n)
    (hRoots:∀j≤b,(chainZeroSet a c (fun t=>⟪ξ,X j t⟫_ℝ)).encard≤(b-j:ℕ)):
    actualFrequencyMultiplicity I (fun i=>fiberFrequencyBad b X (u i) (v i)) ξ≤(b+1)^2:=by
  classical
  let S:Set ℝ:=⋃j:Fin (b+1),chainZeroSet a c (fun t=>⟪ξ,X j.val t⟫_ℝ)
  have hS:S.encard≤((b+1)^2:ℕ):=by
    unfold S
    apply (encard_iUnion_le_of_fintype _).trans
    calc _≤∑_:Fin (b+1),((b+1:ℕ):ℕ∞):=
          Finset.sum_le_sum fun j _=>(hRoots j.val (by omega)).trans (by exact_mod_cast (show b-j.val≤b+1 by omega))
         _=_:=by simp [pow_two,nsmul_eq_mul,Nat.cast_mul,mul_add]
  let J:=I.filter (fun i=>ξ∈fiberFrequencyBad b X (u i) (v i))
  have hExists:∀i:J,∃t∈S,t∈Ioo (u i.val) (v i.val):=by
    intro i
    obtain ⟨hi,hB⟩:=Finset.mem_filter.mp i.property
    obtain ⟨j,hj,t,ht,hz⟩:=hB
    refine ⟨t,mem_iUnion.mpr ⟨⟨j,by omega⟩,hSub i hi ht,hz⟩,ht⟩
  choose T hTS hT using hExists
  have hInj:Function.Injective T:=by
    intro i j h
    apply Subtype.ext
    by_contra hn
    have H:=hDisj i.val ((Finset.mem_filter.mp i.property).1) j.val ((Finset.mem_filter.mp j.property).1) hn
    have hi:=hT i
    have hj:=hT j
    rw [h] at hi
    exact (disjoint_left.mp H) hi hj
  let e:Fin J.card ≃ J := (Fintype.equivFinOfCardEq (by simp : Fintype.card J=J.card)).symm
  have H':((J.card:ℕ):ℕ∞)≤S.encard:=
    (le_encard_iff_exists_fin_injective S J.card).mpr ⟨T ∘ e,fun i=>hTS (e i),hInj.comp e.injective⟩
  change J.card≤(b+1)^2
  exact_mod_cast H'.trans hS

theorem actual_chain_projection_overlap {α:Type*} {n:ℕ} (I:Finset α) (u v:α→ℝ)
    {a c:ℝ} (b:ℕ) (X:ℕ→ℝ→Ambient n) (w:ℕ→ℝ→ℝ)
    (hCont:∀j≤b,Continuous (X j))
    {V:Ambient n} (hV:V≠0) (hLast:∀t∈Ioo a c,X b t=V)
    (hw:∀j<b,∀t∈Ioo a c,0<w j t)
    (hder:∀j<b,∀t∈Ioo a c,HasDerivAt (X j) (w j t • X (j+1) t) t)
    (hSub:∀i∈I,Ioo (u i) (v i)⊆Ioo a c)
    (hDisj:∀i∈I,∀j∈I,i≠j→Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (f:AmbientL2 n):
    ∑i∈I,‖actualFrequencyProjection n (fiberFrequencyBad b X (u i) (v i))
      (fiberFrequencyBad_measurable b X hCont (u i) (v i)) f‖^2≤((b:ℝ)+1)^2*‖f‖^2:=by
  apply actual_projection_square_overlap n I (fun i=>fiberFrequencyBad b X (u i) (v i))
    (fun i=>fiberFrequencyBad_measurable b X hCont (u i) (v i)) (by positivity)
  · filter_upwards [fiber_vector_zero_count b X w hV hLast hw hder] with ξ hRoots
    exact_mod_cast chain_interval_overlap_point I u v b X hSub hDisj ξ hRoots

end
end R604
