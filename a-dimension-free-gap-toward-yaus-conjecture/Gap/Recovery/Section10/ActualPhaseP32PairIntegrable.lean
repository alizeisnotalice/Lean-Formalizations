module
public import Gap.Recovery.Section10.ActualPhaseP32PairRows
public import Gap.Endpoint.DyadicProductPairing
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseP32BaseData
variable {φ:ℝ→ℝ}{hφ:Measurable φ}{hφB:∀v,|φ v|≤1}{h:ℝ}
variable (Y:ActualPhaseP32BaseData P hφ hφB h)




set_option maxHeartbeats 1800000 in
theorem actual_leading_pair_rows_integrable (S:ActualPhaseP18Data P δ C hδ){e:ℝ→ℝ}
    (he:Measurable e){D:ℝ}(hD:0≤D)(hE:∀v,|e v|≤D)(hh:0≤h)
    (hBase:MemLp (Y.base S) 2 ((round (I k).dim).prod (dyadicLogTime P.indices T))):
    let n:=(I k).dim
    let ν:=dyadicLogTime P.indices T
    let Z(z:PhaseProduct n):=e (r.a k z.1/amplitudeLevel z.2.1) • Y.base S z
    let G i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)
    let W i t x:= (risingCutoff (1/3) (2/3) (S.second.F i (t,x))*e (P.list.f i x)) • gradS (P.list.f i) x
    (∀ i∈P.indices,Integrable (fun t=>∫x,⟪(I k).A x (W i t x),G i t x⟫_ℝ∂weighted (I k).ρ) (logTime T))∧
    (∀ i∈P.indices,Integrable (fun t=>∫x,⟪W i t x,G i t x⟫_ℝ∂round n) (logTime T)):=by
  intro n ν Z G W
  let μ:=round n
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let A:=(I k).A
  let a:=r.a k
  let d (z:PhaseProduct n):=e (a z.1/amplitudeLevel z.2.1)
  have hdm:Measurable d:=he.comp (((r.smooth k).2.1.continuous.measurable.comp measurable_fst).div
    ((measurable_of_countable amplitudeLevel).comp measurable_snd.fst))
  have hdB (z:PhaseProduct n):|d z|≤D:=hE _
  have hZ:MemLp Z 2 (μ.prod ν):=(phase_product_scalar_costs (p k) (I k).pair ν (Y.base_measurable S) hBase hdm hD hdB).1
  let A₀:=supportSet S
  have hS:MeasurableSet A₀:=supportSet_measurable S
  have hOver:=supportSet_overlap S
  have hSupp:∀ᵐz∂μ.prod ν,z∉A₀→Z z=0:=ae_of_all _ fun z hz=>by
    unfold Z
    rw [Y.base_support S z hz,smul_zero]
  let q (z:ℕ×ℝ)(x:Amb n):Amb n:=
    (amplitudeLevel z.1*risingCutoff (1/3) (2/3) (S.second.F z.1 (z.2,x))*e (P.list.f z.1 x)) • G z.1 z.2 x
  have hQ:∀ᵐt∂ν,q t=ᵐ[μ] fun x=>Z (x,t):=by
    filter_upwards [ae_dyadic_logTime_mem P.indices T] with t ht
    filter_upwards [Y.grad_ae t.1 t.2 (mul_nonneg hh ht.2.1.le)] with x hx
    unfold q Z base phaseProductValue
    rw [if_pos ht.1,hx]
    simp only [smul_smul]
    congr 1
    have hf:P.list.f t.1 x=a x/amplitudeLevel t.1:=by
      change (amplitudeLevel t.1)⁻¹*a x=_
      rw [div_eq_mul_inv,mul_comm]
    rw [hf]
    ring
  have hgR:MemLp (gradS a) 2 μ:=memLp_roundSupport (round_support n) (contDiff_gradS (r.smooth k).2.1).continuous
  have hgA:MemLp (fun x=>A x (gradS a x)) 2 τ:=
    memLp_roundSupport (I k).pair.2.2.1.2.1 ((I k).pair.2.1.continuous.clm_apply (contDiff_gradS (r.smooth k).2.1).continuous)
  have hZτ:MemLp Z 2 (τ.prod ν):=by
    apply (hZ.smul_measure ENNReal.ofReal_ne_top).mono_measure
    rw [←Measure.prod_smul_left]
    exact Measure.prod_mono (p k).weighted_le le_rfl
  have hτ:τ≪μ:=withDensity_absolutelyContinuous _ _
  have hRe:= (dyadic_product_pairing μ P.indices T hZ A₀ hS hOver hSupp hgR q hQ).1
  have hAe:= (dyadic_product_pairing τ P.indices T hZτ A₀ hS (hτ.ae_le hOver)
    ((hτ.prod Measure.AbsolutelyContinuous.rfl).ae_le hSupp) hgA q (hQ.mono fun _ ht=>hτ.ae_le ht)).1
  have hI₁:Integrable (fun z:ℕ×ℝ=>∫x,⟪A x (gradS a x),Z (x,z)⟫_ℝ∂τ) ν:=hAe.integral_prod_right
  have hI₂:Integrable (fun z:ℕ×ℝ=>∫x,⟪gradS a x,Z (x,z)⟫_ℝ∂μ) ν:=hRe.integral_prod_right
  have hI₁':Integrable (fun z:ℕ×ℝ=>∫x,⟪A x (gradS a x),q z x⟫_ℝ∂τ) ν:=by
    apply hI₁.congr
    filter_upwards [hQ] with z hz
    apply integral_congr_ae
    filter_upwards [hτ.ae_le hz] with x hx
    rw [hx]
  have hI₂':Integrable (fun z:ℕ×ℝ=>∫x,⟪gradS a x,q z x⟫_ℝ∂μ) ν:=by
    apply hI₂.congr
    filter_upwards [hQ] with z hz
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [hx]
  have hTime (f:ℕ×ℝ→ℝ)(hf:Integrable f ν) (i:ℕ)(hi:i∈P.indices):
      Integrable (fun t=>f (i,t)) (logTime T):=by
    change Integrable f ((dyadicCounting P.indices).prod (logTime T)) at hf
    have he:=hf.prod_right_ae
    rw [dyadicCounting,ae_finsetSum_measure_iff] at he
    simpa only [ae_dirac_eq,eventually_pure] using he i hi
  have gradEq i x:gradS a x=amplitudeLevel i • gradS (P.list.f i) x:=by
    change gradS a x=amplitudeLevel i • gradS ((amplitudeLevel i)⁻¹ • a) x
    rw [gradS_smul _ (r.smooth k).2.1,Pi.smul_apply,smul_smul,mul_inv_cancel₀ (amplitudeLevel_pos i).ne',one_smul]
  constructor
  · intro i hi
    have hInt:Integrable (fun t=>∫x,⟪A x (gradS a x),q (i,t) x⟫_ℝ∂τ) (logTime T):=hTime _ hI₁' i hi
    have hI:=hInt.const_mul ((amplitudeLevel i)^2)⁻¹
    apply hI.congr
    apply ae_of_all
    intro t
    have hEq:(∫x,⟪A x (gradS a x),q (i,t) x⟫_ℝ∂τ)=(amplitudeLevel i)^2*(∫x,⟪A x (W i t x),G i t x⟫_ℝ∂τ):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      dsimp only
      unfold q W
      rw [gradEq i x,map_smul,real_inner_smul_left,real_inner_smul_right,map_smul,real_inner_smul_left]
      ring
    dsimp only
    rw [hEq,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (amplitudeLevel_pos i).ne'),one_mul]
  · intro i hi
    have hInt:Integrable (fun t=>∫x,⟪gradS a x,q (i,t) x⟫_ℝ∂μ) (logTime T):=hTime _ hI₂' i hi
    have hI:=hInt.const_mul ((amplitudeLevel i)^2)⁻¹
    apply hI.congr
    apply ae_of_all
    intro t
    have hEq:(∫x,⟪gradS a x,q (i,t) x⟫_ℝ∂μ)=(amplitudeLevel i)^2*(∫x,⟪W i t x,G i t x⟫_ℝ∂μ):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      dsimp only
      unfold q W
      rw [gradEq i x,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left]
      ring
    dsimp only
    rw [hEq,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (amplitudeLevel_pos i).ne'),one_mul]
end ActualPhaseP32BaseData
end YauGap.Recovery
