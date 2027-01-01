module
public import Gap.Recovery.ActualPhaseP31IntegratedGreen
public import Gap.Recovery.ActualPhaseP31IntegratedFisher
public import Gap.Recovery.ActualPhaseP31LateIntegral
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

set_option maxHeartbeats 3000000 in
theorem actual_P31_accumulated_rotation
    (W:ActualP31CommonJet B f){h:ℝ}(hh:0<h){a:ℝ}(ha:0<a)
    (hGrad:MemLp (fun z:Amb n×ℝ=>W.grad z.2 z.1) 2 ((round n).prod (logTime T))):
    let ν:=(logTime T).restrict (Ioi a)
    let U x:=∫t,P31rotatedNormal W h t x∂ν
    let q x:=∫t,P31rotatedScalar W h t x∂ν
    let P x:=∫t,P31rotatedStress W h t x∂ν
    let D x:=∫t,P31rotatedCurrent W h t x∂ν
    Measurable U∧Measurable q∧Measurable P∧Measurable D∧
    MemLp (fun x=>Geometry.tensorCoordinates (U x)) 2 (round n)∧MemLp q 2 (round n)∧MemLp D 2 (round n)∧
    (∃ M≥0,∀ᵐx∂round n,‖Geometry.tensorCoordinates (U x)‖≤M∧‖q x‖≤M∧‖P x‖≤M)∧
    Transfer.projected U q=ᵐ[round n]P∧
    (∀ᵐx∂round n,0≤angle A U q x)∧
    (∀(u:RoundDomain n)(M:ℝ),0≤M→(∀ᵐx∂round n,|roundH2Value u x|≤M)→
      (∫x,roundH2Value u x*⟪Geometry.tensorCoordinates (P x),Geometry.tensorCoordinates (roundH2Hess u x)⟫_ℝ∂round n)=
        -(∫x,roundH2Value u x*⟪D x,roundH2Gradient u x⟫_ℝ∂round n)-
        ∫x,⟪P x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ∂round n) :=by
  intro ν U q P D
  let μ:=round n
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  have hMe:=actual_P31_rotated_fields_measurable W h
  obtain ⟨M,hM,hBound⟩:=actual_P31_rotated_fields_late_bound W hh ha
  let J:=tensorCoordinatesCLM n
  let U₀(z:Amb n×ℝ):=P31rotatedNormal W h z.2 z.1
  let q₀(z:Amb n×ℝ):=P31rotatedScalar W h z.2 z.1
  let P₀(z:Amb n×ℝ):=P31rotatedStress W h z.2 z.1
  let D₀(z:Amb n×ℝ):=P31rotatedCurrent W h z.2 z.1
  have hUm:Measurable U₀:=hMe.1.comp measurable_swap
  have hqm:Measurable q₀:=hMe.2.1.comp measurable_swap
  have hPm:Measurable P₀:=hMe.2.2.1.comp measurable_swap
  have hDm:Measurable D₀:=hMe.2.2.2.1.comp measurable_swap
  have hUL:MemLp (fun z=>J (U₀ z)) 2 (μ.prod ν):=MemLp.of_bound (J.continuous.measurable.comp hUm).aestronglyMeasurable M (hBound.mono fun _ hx=>hx.1)
  have hUL':MemLp U₀ 2 (μ.prod ν):=hUL.norm.mono' hUm.aestronglyMeasurable
    (ae_of_all _ fun _=>le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _))
  have hqL:MemLp q₀ 2 (μ.prod ν):=MemLp.of_bound hqm.aestronglyMeasurable M (hBound.mono fun _ hx=>hx.2.1)
  have hPL:MemLp P₀ 2 (μ.prod ν):=MemLp.of_bound hPm.aestronglyMeasurable M (hBound.mono fun _ hx=>hx.2.2)
  have hDL:MemLp D₀ 2 (μ.prod ν):=actual_P31_rotated_current_prod_memLp W h ha hGrad hh
  have hUi:∀ᵐx∂μ,Integrable (fun t=>U₀ (x,t)) ν:=(hUL'.integrable (by norm_num)).prod_right_ae
  have hqi:∀ᵐx∂μ,Integrable (fun t=>q₀ (x,t)) ν:=(hqL.integrable (by norm_num)).prod_right_ae
  have hPi:∀ᵐx∂μ,Integrable (fun t=>P₀ (x,t)) ν:=(hPL.integrable (by norm_num)).prod_right_ae
  have hDi:∀ᵐx∂μ,Integrable (fun t=>D₀ (x,t)) ν:=(hDL.integrable (by norm_num)).prod_right_ae
  have hU:Measurable U:=hMe.1.stronglyMeasurable.integral_prod_left'.measurable
  have hq:Measurable q:=hMe.2.1.stronglyMeasurable.integral_prod_left'.measurable
  have hP:Measurable P:=hMe.2.2.1.stronglyMeasurable.integral_prod_left'.measurable
  have hD:Measurable D:=hMe.2.2.2.1.stronglyMeasurable.integral_prod_left'.measurable
  have hUE:∀ᵐx∂μ,J (U x)=∫t,J (U₀ (x,t))∂ν:=hUi.mono fun x hx=>(J.integral_comp_comm hx).symm
  have hUE':(fun x=>J (U x))=ᵐ[μ]fun x=>∫t,J (U₀ (x,t))∂ν:=hUE
  refine ⟨hU,hq,hP,hD,(P31_finite_memLp_integral _ hUL).ae_eq hUE'.symm,
    P31_finite_memLp_integral _ hqL,P31_finite_memLp_integral _ hDL,?_,?_,?_,?_⟩
  · refine ⟨M*ν.real univ,by positivity,?_⟩
    have hB:=Measure.ae_ae_of_ae_prod hBound
    filter_upwards [hB,hUE] with x hx hUe
    change ‖J (U x)‖≤_ ∧ ‖q x‖≤_ ∧ ‖P x‖≤_
    rw [hUe]
    refine ⟨norm_integral_le_of_norm_le_const (hx.mono fun t ht=>ht.1),
      norm_integral_le_of_norm_le_const (hx.mono fun t ht=>ht.2.1),
      norm_integral_le_of_norm_le_const (hx.mono fun t ht=>ht.2.2)⟩
  · have he:∀ᵐz∂ν.prod μ,P31rotatedStress W h z.1 z.2=
        P31rotatedScalar W h z.1 z.2 • proj z.2-P31rotatedNormal W h z.1 z.2:=by
      have hSet:MeasurableSet {z:ℝ×Amb n|P31rotatedStress W h z.1 z.2=
        P31rotatedScalar W h z.1 z.2 • proj z.2-P31rotatedNormal W h z.1 z.2}:=
        measurableSet_eq_fun hMe.2.2.1 ((hMe.2.1.smul (continuous_proj.measurable.comp measurable_snd)).sub hMe.1)
      apply (Measure.ae_prod_iff_ae_ae hSet).mpr
      filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht
      filter_upwards [round_support n] with x hx
      exact (actual_projected_heat_eq hn (mul_pos hh ht.1) pair (Measurable.of_uncurry_left W.measurable_val) (W.weak t ht).1 hx).symm
    have he':=Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
    filter_upwards [he',hUi,hqi] with x hx hi hqi
    unfold Transfer.projected P U q
    have heq:(∫t,P31rotatedStress W h t x∂ν)=∫t,P31rotatedScalar W h t x • proj x-P31rotatedNormal W h t x∂ν:=
      integral_congr_ae hx
    rw [heq]
    have hSub:(∫t,P31rotatedScalar W h t x • proj x-P31rotatedNormal W h t x∂ν)=
        (∫t,P31rotatedScalar W h t x • proj x∂ν)-(∫t,P31rotatedNormal W h t x∂ν):=integral_sub (hqi.smul_const (proj x)) hi
    rw [hSub,integral_smul_const]
  · have hSet:MeasurableSet {z:ℝ×Amb n|0≤angle A (P31rotatedNormal W h z.1) (P31rotatedScalar W h z.1) z.2}:=
      measurableSet_le measurable_const (hMe.2.1.sub
        ((J.continuous.measurable.comp ((continuous_complement pair.2.1.continuous).measurable.comp measurable_snd)).inner
         (J.continuous.measurable.comp hMe.1)))
    have he:∀ᵐz∂ν.prod μ,z∈{z:ℝ×Amb n|0≤angle A (P31rotatedNormal W h z.1) (P31rotatedScalar W h z.1) z.2}:=by
      apply (Measure.ae_prod_iff_ae_ae hSet).mpr
      filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht
      exact actual_heat_angle_nonneg hn (mul_pos hh ht.1) pair (Measurable.of_uncurry_left W.measurable_val) (W.weak t ht).1
        (ae_of_all _ fun x=>(W.bounded t x).1)
    have he':=Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
    filter_upwards [he',hUi,hqi,hUE] with x hx hi hqI hUe
    unfold angle q
    change 0≤(∫t,q₀ (x,t)∂ν)-⟪J (complement A x),J (U x)⟫_ℝ
    rw [hUe,←integral_inner (J.integrable_comp hi),←integral_sub hqI ((J.integrable_comp hi).const_inner _)]
    apply integral_nonneg_of_ae
    exact hx
  · intro u M₀ hM₀ hu
    exact P31_integrated_green_general u hM₀ hu hMe.2.2.1 hDL hM (hBound.mono fun _ hx=>hx.2.2)
      (by filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht
          exact actual_projected_weak_green hn (mul_pos hh ht.1) pair (Measurable.of_uncurry_left W.measurable_val)
            (Measurable.of_uncurry_left W.measurable_grad) (W.weak t ht) u hM₀ hu)
end YauGap.Recovery
