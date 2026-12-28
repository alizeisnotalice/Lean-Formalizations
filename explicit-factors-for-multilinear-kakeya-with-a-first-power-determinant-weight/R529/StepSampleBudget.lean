module
public import R529.StepSampleGeometry

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

variable {n m k d:ℕ}

set_option backward.isDefEq.respectTransparency true in
/-- True step algebraic integral; the whole regular fiber is allowed,
and any regular portion has at most this integral by monotonicity. -/
theorem actual_step_algebraic_area (hm:m+k=n)(Q:Fin m→Poly n)
    (P:StepDensity n)(A:RadialMatrix n P.degree)(hA:IsUnit A):
    (∫⁻x in polynomialRegular Q,P.higherRawFactor A k (x.ofLp,tangentPlane (polynomialFiberMap Q) hm x)
      ∂μHE[k])≤rawFiberConstant n k*((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞):=by
  let V:=polynomialFiberMap Q
  let S:=polynomialRegular Q∩WithLp.ofLp ⁻¹' P.supportSet
  let μ:Measure (Space n):=(μHE[k]:Measure (Space n)).restrict S
  let a:ℝ:=(n:ℝ)^2/P.side
  let d:=P.degree
  let ν:=Measure.pi (fun _:Fin k=>rowSampleMeasure n d P.side)
  letI:Fact (0<P.side):=⟨P.side_pos⟩
  have hS:MeasurableSet S:=(polynomialRegular_measurable Q).inter
    (P.supportSet_measurable.preimage (PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable)
  letI:SigmaFinite μ:=regularFiber_sigmaFinite V ((polynomialFiberMap_smooth Q).of_le (by simp)) hm
    S hS (fun x hx=>hx.1.1) (fun x hx=>hx.1.2)
  let g:Space n×(Fin k→RowSample n d)→ℝ≥0∞:=fun p=>
    ENNReal.ofReal (projectedDet (tangentPlane V hm p.1)
      (fun i=>sampleRow A a p.1.ofLp (p.2 i)))
  let J:Space n×(Fin k→RowSample n d)→(Coord n×Plane n k)×(Fin k→RowSample n d):=
    fun p=>((p.1.ofLp,tangentPlane V hm p.1),p.2)
  have hJ:Measurable J:=
    (((PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable.comp measurable_fst).prodMk
      ((tangentPlane_measurable V ((polynomialFiberMap_smooth Q).of_le (by simp)) hm).comp measurable_fst)).prodMk measurable_snd
  have hg:Measurable g:=by
    change Measurable ((fun p:(Coord n×Plane n k)×(Fin k→RowSample n d)=>ENNReal.ofReal
      (projectedDet p.1.2 (fun i=>sampleRow A a p.1.1 (p.2 i)))) ∘ J)
    exact (projectedRow_integrand_measurable A hA a).comp hJ
  let T: Set (Space n×(Fin k→RowSample n d)):={p|rowGate A p.2 p.1}
  let G:=T.indicator g
  have hT:MeasurableSet T:=sampleGate_joint (k:=k) A hA
  have hG:Measurable G:=hg.indicator hT
  have ha:0≤a:=by positivity [P.side_pos]
  have hsize:2*P.radius*a≤d:=P.degree_size
  have hRad:∀x∈S,‖x‖≤P.radius:=fun x hx=>P.value_support hx.2
  have hgPoint(x:Space n):gaussianGateMass^k*projectedRowIntegral A P.side a x.ofLp (tangentPlane V hm x)≤
      ∫⁻p,G (x,p) ∂ν:=by
    have H:=actual_product_gate A hA P.side_pos a x.ofLp (tangentPlane V hm x)
    rw [←lintegral_indicator] at H
    · exact H
    · have he:MeasurableSet {p:Fin k→RowSample n d|rowGate A p x}:=
        (sampleGate_joint A hA (k:=k)).preimage (measurable_const.prodMk measurable_id)
      exact he
  have hPoint(p:Fin k→RowSample n d):(∫⁻x,G (x,p) ∂μ)≤
      (2:ℝ≥0∞)^(k+1)*((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (6*(d:ℝ))^k:=by
    have H:=actual_fixed_scaled_sample_area hm Q A hA p S hS inter_subset_left P.radius_pos.le
      hRad ha P.degree_pos hsize
    rw [Set.inter_comm S _,←Measure.restrict_restrict (rowGate_measurable A hA p)] at H
    rw [←lintegral_indicator (rowGate_measurable A hA p)] at H
    exact H
  have hAll:gaussianGateMass^k*(∫⁻x,projectedRowIntegral A P.side a x.ofLp (tangentPlane V hm x) ∂μ)≤
      ((2:ℝ≥0∞)^(k+1)*((∏i:Fin m,((Q i).totalDegree+1):ℕ):ℝ≥0∞)*ENNReal.ofReal (6*(d:ℝ))^k)*ν univ:=by
    rw [←lintegral_const_mul' _ _ (ENNReal.pow_ne_top (gaussianGateMass_le_one.trans_lt ENNReal.one_lt_top).ne)]
    apply (lintegral_mono hgPoint).trans
    rw [←lintegral_prod _ hG.aemeasurable,lintegral_prod_symm _ hG.aemeasurable]
    exact (lintegral_mono hPoint).trans_eq (lintegral_const _)
  have hν:ν univ=((n+1:ℕ):ℝ≥0∞)^k:=by
    unfold ν
    rw [Measure.pi_univ]
    have H:(rowSampleMeasure n d P.side) univ=(n+1:ℕ):=by
      unfold rowSampleMeasure
      rw [←Set.univ_prod_univ,Measure.prod_prod,show (shiftGaussianMeasure n d P.side) univ=1 from measure_univ,mul_one,Measure.count_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin]
      norm_cast
    simp [H]
  rw [hν] at hAll
  have hG_pos:gaussianGateMass^k≠0:=pow_ne_zero _ (ne_of_gt gaussianGateMass_pos)
  have hG_fin:gaussianGateMass^k≠∞:=ENNReal.pow_ne_top (gaussianGateMass_le_one.trans_lt ENNReal.one_lt_top).ne
  have hD:0<(d:ℝ):=by exact_mod_cast P.degree_pos
  have hD0:ENNReal.ofReal (d:ℝ)≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr hD)
  have hDfin:ENNReal.ofReal (d:ℝ)≠∞:=ENNReal.ofReal_ne_top
  have hL:(∫⁻x in polynomialRegular Q,P.higherRawFactor A k (x.ofLp,tangentPlane V hm x) ∂μHE[k])=
      (ENNReal.ofReal (d:ℝ))⁻¹^k*(∫⁻x,projectedRowIntegral A P.side a x.ofLp (tangentPlane V hm x) ∂μ):=by
    let H:=fun x:Space n=>(ENNReal.ofReal (d:ℝ))⁻¹^k*projectedRowIntegral A P.side a x.ofLp (tangentPlane V hm x)
    have he(x:Space n):P.higherRawFactor A k (x.ofLp,tangentPlane V hm x)=
      (WithLp.ofLp ⁻¹' P.supportSet).indicator H x:=by
      by_cases hx:x.ofLp∈P.supportSet <;> simp [StepDensity.higherRawFactor,hx,H,a,d]
    simp_rw [he]
    rw [lintegral_indicator (P.supportSet_measurable.preimage (PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable),
      Measure.restrict_restrict (P.supportSet_measurable.preimage (PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable),
      Set.inter_comm]
    exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hD0))
  rw [hL]
  have hB:=mul_le_mul' (le_refl ((ENNReal.ofReal (d:ℝ))⁻¹^k*(gaussianGateMass^k)⁻¹)) hAll
  have he:(ENNReal.ofReal (d:ℝ))⁻¹^k*(gaussianGateMass^k)⁻¹*
    (gaussianGateMass^k*(∫⁻x,projectedRowIntegral A P.side a x.ofLp (tangentPlane V hm x) ∂μ))=
    (ENNReal.ofReal (d:ℝ))⁻¹^k*(∫⁻x,projectedRowIntegral A P.side a x.ofLp (tangentPlane V hm x) ∂μ):=by
    rw [mul_assoc,←mul_assoc ((gaussianGateMass^k)⁻¹),ENNReal.inv_mul_cancel hG_pos hG_fin,one_mul]
  rw [he] at hB
  apply hB.trans_eq
  unfold rawFiberConstant
  let D:ℝ≥0∞:=ENNReal.ofReal (d:ℝ)
  let B:ℝ≥0∞:=gaussianGateMass^k
  let K:ℝ≥0∞:=(2:ℝ≥0∞)^(k+1)
  let N:ℝ≥0∞:=((n+1:ℕ):ℝ≥0∞)^k
  let Qm:ℝ≥0∞:=(∏i:Fin m,((Q i).totalDegree+1):ℕ)
  have h6:ENNReal.ofReal (6*(d:ℝ))^k=(6:ℝ≥0∞)^k*D^k:=by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),mul_pow]
    norm_num [D]
  rw [h6]
  change D⁻¹^k*B⁻¹*(K*Qm*((6:ℝ≥0∞)^k*D^k)*N)=B⁻¹*K*(6:ℝ≥0∞)^k*N*Qm
  have hcancel:D⁻¹^k*D^k=1:=by
    rw [←mul_pow,ENNReal.inv_mul_cancel hD0 hDfin,one_pow]
  calc
    _=(D⁻¹^k*D^k)*(B⁻¹*K*(6:ℝ≥0∞)^k*N*Qm):=by ac_rfl
    _=_:=by rw [hcancel,one_mul]

end
end R529
