module
public import R529.LocalArea
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped Function ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {n m k:ℕ}

lemma image_multiplicity_sum {X Y:Type*}[MeasurableSpace Y]
    (μ:Measure Y)(U:X→Y)(S:ℕ→Set X)(B:Set Y)(M:ℕ)
    (hdis:Pairwise (Disjoint on S))(hB:MeasurableSet B)
    (hM:∀ᵐ t ∂μ,({x | x∈⋃i,S i ∧ U x=t}:Set X).encard≤(M:ℕ∞))
    (hm:∀i,MeasurableSet (U '' S i))(hsub:∀i,U '' S i⊆B):
    (∑' i,μ (U '' S i))≤(M:ℝ≥0∞)*μ B:=by
  classical
  let a:=fun i=> (U '' S i).indicator (fun _:Y=>(1:ℝ≥0∞))
  have hA:∀i,Measurable (a i):=fun i=>measurable_const.indicator (hm i)
  have H:∀ᵐ t ∂μ,∑' i,a i t≤B.indicator (fun _=>(M:ℝ≥0∞)) t:=by
    filter_upwards [hM] with t hMt
    by_cases ht:t∈B
    · rw [indicator_of_mem ht]
      rw [ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro I
      let J:=I.filter fun i=>t∈U '' S i
      have hsum:∑i∈I,a i t=(J.card:ℝ≥0∞):=by
        simp [a, J, Finset.sum_filter, Set.indicator]
      rw [hsum]
      have hx(i:J):∃x∈S i.val,U x=t:=by
        have H:=Finset.mem_filter.mp i.property
        exact H.2
      choose f hf hU using hx
      have hinj:Function.Injective f:=by
        intro i j hij
        apply Subtype.ext
        by_contra hne
        exact (Set.disjoint_left.mp (hdis hne)) (hf i) (hij ▸ hf j)
      have hR:Set.range f⊆{x:X|x∈⋃i,S i ∧ U x=t}:=by
        rintro _ ⟨i,rfl⟩
        exact ⟨mem_iUnion.mpr ⟨i.val,hf i⟩,hU i⟩
      have H:= (Set.encard_le_encard hR).trans hMt
      rw [hinj.encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_coe] at H
      exact_mod_cast H
    · rw [indicator_of_notMem ht]
      have hZ(i:ℕ):a i t=0:=indicator_of_notMem (fun h=>ht (hsub i h)) _
      simp [hZ]
  calc
    _ = ∑' i,∫⁻t,a i t ∂μ:=by
      congr 1
      funext i
      exact (lintegral_indicator_one (hm i)).symm
    _ = ∫⁻t,∑' i,a i t ∂μ:=(lintegral_tsum (fun i=>(hA i).aemeasurable)).symm
    _ ≤ ∫⁻t,B.indicator (fun _=>(M:ℝ≥0∞)) t ∂μ:=lintegral_mono_ae H
    _ = _:=by rw [lintegral_indicator hB,lintegral_const,Measure.restrict_apply_univ]

/-- A true global area inequality for regular fibers, derived by a
countable disjointed local inverse cover. It uses a genuine finite count
of nondegenerate preimages in the specified target set. -/
theorem actual_regular_fiber_area (P:Space n→Space m)(U:Space n→Space k)
    (hP:ContDiff ℝ 1 P)(hU:ContDiff ℝ 1 U)(hm:m+k=n)
    (S:Set (Space n))(hS:MeasurableSet S)(hReg:∀x∈S,x∈regularDomain P)
    (hP0:∀x∈S,P x=0)(B:Set (Space k))(hB:MeasurableSet B)
    (hSB:∀x∈S,U x∈B)(M:ℕ)
    (hM:∀ᵐ t ∂(volume:Measure (Space k)), t∈B→({x|x∈S ∧ 0<tangentJacobian P U hm x ∧ U x=t}:Set (Space n)).encard≤(M:ℕ∞)):
    (∫⁻x in S,ENNReal.ofReal (tangentJacobian P U hm x) ∂μHE[k])≤
      (2:ℝ≥0∞)^(k+1)*(M:ℝ≥0∞)*volume B:=by
  classical
  let J:=tangentJacobian P U hm
  let T: Set (Space n):=S∩{x|0<J x}
  have hJM:Measurable J:=tangentJacobian_measurable P U hP hU hm
  have hTM:MeasurableSet T:=hS.inter (measurableSet_lt measurable_const hJM)
  have he:(∫⁻x in S,ENNReal.ofReal (J x) ∂μHE[k])=
      ∫⁻x in T,ENNReal.ofReal (J x) ∂μHE[k]:=by
    rw [←lintegral_indicator hS,←lintegral_indicator hTM]
    apply lintegral_congr
    intro x
    by_cases hx:x∈S
    · by_cases hJ:0<J x
      · rw [indicator_of_mem hx,indicator_of_mem (show x∈T from ⟨hx,hJ⟩)]
      · rw [indicator_of_mem hx,indicator_of_notMem (show x∉T from fun h=>hJ h.2),
          ENNReal.ofReal_of_nonpos (le_of_not_gt hJ)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x∉T from fun h=>hx h.1)]
  rw [he]
  by_cases hT:T.Nonempty
  · letI:Nonempty T:=hT.to_subtype
    choose O hOo hOx hArea using fun x:T=>regularFiber_local_area P U hP hU hm
      (hReg x x.property.1) (hP0 x x.property.1) x.property.2
    have hcover:T⊆⋃ i:T,O i:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hOx ⟨x,hx⟩⟩
    obtain ⟨j,hj⟩:= (HereditarilyLindelofSpace.isLindelof T).indexed_countable_subcover O hOo hcover
    let R:=disjointed (fun i:ℕ=>T∩O (j i))
    have hR:∀i,MeasurableSet (R i):=MeasurableSet.disjointed fun i=>hTM.inter (hOo (j i)).measurableSet
    have hd:Pairwise (Disjoint on R):=disjoint_disjointed _
    have hsub(i:ℕ):R i⊆T∩O (j i):=disjointed_subset _ _
    have hRT:(⋃i,R i)=T:=by
      rw [iUnion_disjointed,←inter_iUnion]
      exact inter_eq_left.mpr hj
    have H(i:ℕ):Set.InjOn U (R i) ∧ MeasurableSet (U '' R i) ∧
        (∫⁻x in R i,ENNReal.ofReal (J x) ∂μHE[k])≤(2:ℝ≥0∞)^(k+1)*volume (U '' R i):=
      hArea (j i) (R i) (hR i) (hsub i |>.trans inter_subset_right)
        (fun y hy=>hP0 y (hsub i hy).1.1) (fun y hy=>hReg y (hsub i hy).1.1)
    have hsum:=image_multiplicity_sum volume U R B M hd hB
      (by
        filter_upwards [hM] with t hMt
        by_cases ht:t∈B
        · apply (Set.encard_le_encard ?_).trans (hMt ht)
          rintro x ⟨hx,hu⟩
          rw [hRT] at hx
          exact ⟨hx.1,hx.2,hu⟩
        · have hn:{x | x ∈ ⋃i,R i ∧ U x=t}=∅:=by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro x ⟨hx,hu⟩
            rw [hRT] at hx
            exact ht (hu ▸ hSB x hx.1)
          rw [hn,encard_empty]
          exact zero_le) (fun i=>(H i).2.1)
      (fun i=>by rintro _ ⟨y,hy,rfl⟩;exact hSB y (hsub i hy).1.1)
    rw [←hRT,lintegral_iUnion hR hd]
    refine (ENNReal.tsum_le_tsum (fun i=>(H i).2.2)).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl hsum).trans_eq (by rw [mul_assoc])
  · rw [Set.not_nonempty_iff_eq_empty.mp hT,Measure.restrict_empty,lintegral_zero_measure]
    exact zero_le

end
end R529
