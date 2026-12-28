module
public import R529.SampledArea

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n m k:ℕ}

def planeCoordinateMap (E:Plane n k):Space n→L[ℝ] Space k:=
  (planeBasis E).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L E.val.orthogonalProjectionOnto

lemma planeCoordinate_restrict_normDet (E:Plane n k):
    ((planeCoordinateMap E) ∘L E.val.subtypeL).toLinearMap.normDet=1:=by
  have he:((planeCoordinateMap E) ∘L E.val.subtypeL).toLinearMap=
      (planeBasis E).repr.toLinearIsometry.toLinearMap:=by
    apply LinearMap.ext
    intro x
    change (planeBasis E).repr (E.val.orthogonalProjectionOnto x.val)=(planeBasis E).repr x
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [he,(planeBasis E).repr.toLinearIsometry.normDet_eq_one]

lemma regularFiber_local_finite (V:Space n→Space m)(hV:ContDiff ℝ 1 V)(hm:m+k=n)
    (S:Set (Space n))(hS:MeasurableSet S)(hV0:∀x∈S,V x=0)(hR:∀x∈S,x∈regularDomain V)
    {x:Space n}(hx:x∈S):
    ∃ W:Set (Space n),IsOpen W ∧ x∈W ∧ μHE[k] (S∩W)<∞:=by
  let E:=tangentPlane V hm x
  let U:=planeCoordinateMap E
  have hU:ContDiff ℝ 1 U:=U.contDiff
  have hj:tangentJacobian V U hm x=1:=by
    rw [tangentJacobian,←restrictedDerivative_normDet]
    unfold restrictedDerivative
    rw [ContinuousLinearMap.fderiv]
    exact planeCoordinate_restrict_normDet E
  obtain ⟨O,hOo,hOx,hArea⟩:=regularFiber_local_area V U hV hU hm (hR x hx) (hV0 x hx) (by rw [hj];norm_num)
  have hC:ContinuousAt (tangentJacobian V U hm) x:=
    (tangentJacobian_continuousOn V U hV hU hm x (hR x hx)).continuousAt
      ((regularDomain_open V hV).mem_nhds (hR x hx))
  have hJ:∀ᶠ y in 𝓝 x,1/2<tangentJacobian V U hm y:=hC (Ioi_mem_nhds (by rw [hj];norm_num))
  obtain ⟨N,hNj,hNo,hNx⟩:=mem_nhds_iff.mp hJ
  let W:=O∩N∩U ⁻¹' Metric.ball (U x) 1
  have hWo:IsOpen W:=(hOo.inter hNo).inter (Metric.isOpen_ball.preimage U.continuous)
  have hWx:x∈W:=⟨⟨hOx,hNx⟩,Metric.mem_ball_self zero_lt_one⟩
  refine ⟨W,hWo,hWx,?_⟩
  let T:=S∩W
  have hTm:MeasurableSet T:=hS.inter hWo.measurableSet
  have hA: (∫⁻y in T,ENNReal.ofReal (tangentJacobian V U hm y) ∂μHE[k])≤
      (2:ℝ≥0∞)^(k+1)*volume (U '' T):=
    (hArea T hTm (fun y hy=>hy.2.1.1) (fun y hy=>hV0 y hy.1) (fun y hy=>hR y hy.1)).2.2
  have hB:U '' T⊆Metric.ball (U x) 1:=by
    rintro _ ⟨y,hy,rfl⟩;exact hy.2.2
  have hF: (∫⁻y in T,ENNReal.ofReal (tangentJacobian V U hm y) ∂μHE[k])<∞:=
    hA.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      ((measure_mono hB).trans_lt measure_ball_lt_top))
  have hL:ENNReal.ofReal (1/2:ℝ)*μHE[k] T≤
      (∫⁻y in T,ENNReal.ofReal (tangentJacobian V U hm y) ∂μHE[k]):=by
    calc
      _ = ∫⁻y in T,ENNReal.ofReal (1/2:ℝ) ∂μHE[k]:=by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _:=lintegral_mono_ae (ae_restrict_of_forall_mem hTm fun y hy=>
        ENNReal.ofReal_le_ofReal (hNj hy.2.1.2).le)
  by_contra! h
  have ht:μHE[k] T=∞:=top_unique h
  rw [ht,ENNReal.mul_top (by norm_num)] at hL
  exact (not_lt_of_ge hL) hF

lemma regularFiber_sigmaFinite (V:Space n→Space m)(hV:ContDiff ℝ 1 V)(hm:m+k=n)
    (S:Set (Space n))(hS:MeasurableSet S)(hV0:∀x∈S,V x=0)(hR:∀x∈S,x∈regularDomain V):
    SigmaFinite ((μHE[k]:Measure (Space n)).restrict S):=by
  classical
  by_cases h:S.Nonempty
  · letI:Nonempty S:=h.to_subtype
    choose W hWo hWx hWf using fun x:S=>regularFiber_local_finite V hV hm S hS hV0 hR x.property
    have hCov:S⊆⋃x:S,W x:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hWx ⟨x,hx⟩⟩
    obtain ⟨j,hj⟩:=(HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover W hWo hCov
    refine ⟨⟨⟨fun i=>W (j i) ∪ Sᶜ,fun _=>mem_univ _,?_,?_⟩⟩⟩
    · intro i
      rw [Measure.restrict_apply ((hWo (j i)).measurableSet.union hS.compl)]
      have he:(W (j i)∪Sᶜ)∩S=S∩W (j i):=by ext x;by_cases hx:x∈S<;>simp [hx]
      rw [he]
      exact hWf (j i)
    · ext x
      constructor
      · intro _;exact mem_univ _
      · intro _
        by_cases hx:x∈S
        · obtain ⟨i,hi⟩:=mem_iUnion.mp (hj hx)
          exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
        · exact mem_iUnion.mpr ⟨0,Or.inr hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Measure.restrict_empty]
    infer_instance

end
end R529
