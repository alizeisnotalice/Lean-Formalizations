module
public import Gap.Recovery.Section10.PhaseTransportGraphValue
public import Gap.Endpoint.RoundHeatSmoothingBudget

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter InnerProductSpace Geometry Moving Selection Endpoint Heat YauGap.Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace Interval
variable {n:ℕ}

/-- Scalar spectral inequality for any retained positive-time subinterval:
the full right endpoint l controls the H¹ norm, with no dependence on a. -/
theorem phase_annulus_graph_energy (hn:0<n){a l:ℝ}(ha:0≤a)(hal:a≤l)(hl:0<l)(f:RoundL2 n):
    let u:=roundPrimitiveGraphMap hn hl.le f-roundPrimitiveGraphMap hn ha f
    l⁻¹*‖roundH2Value u‖^2+‖roundH2Gradient u‖^2≤2*⟪f,roundH2Value u⟫_ℝ:=by
  intro u
  let P:=roundHeatL2At hn
  let J:=roundH2Value u
  have hJ:J=∫r in a..l,P r f:=phase_primitive_graph_difference_L2 hn ha hal f
  have hD:roundH2D n u=P a f-P l f:=by
    unfold u
    rw [map_sub,(roundPrimitiveGraphMap_spec hn hl.le f).2,(roundPrimitiveGraphMap_spec hn ha f).2]
    abel
  have hI:IntervalIntegrable (fun r=>P r f) volume a l:=roundHeatOperator_intervalIntegrable hn (actual_heat_kernel hn) f ha hal
  let μ:=volume.restrict (Ioc a l)
  let _ : IsFiniteMeasure μ:=Real.isFiniteMeasure_restrict_Ioc _ _
  let X r:=‖P r f‖
  let H r:=⟪f,P r f⟫_ℝ
  have hX:MemLp X 2 μ:=by
    have hC:Continuous X:=(roundHeatL2At_continuous hn f).norm
    exact MemLp.of_bound hC.aestronglyMeasurable ‖f‖ (Eventually.of_forall fun r=>by
      change ‖‖P r f‖‖≤‖f‖
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact roundHeatOperator_norm_apply_le (actual_heat_kernel hn) r f)
  have hH:Integrable H μ:=((continuous_const.inner (roundHeatL2At_continuous hn f)).intervalIntegrable a l).1
  have hMono {r t:ℝ}(hr:0≤r)(hrt:r≤t):‖P t f‖≤‖P r f‖:=by
    have ht:0≤t-r:=sub_nonneg.mpr hrt
    rw [show t=t-r+r by ring,roundHeatL2At_comp_apply hn ht hr]
    exact roundHeatOperator_norm_apply_le (actual_heat_kernel hn) _ _
  have hInner {r t:ℝ}(hr:0≤r)(ht:0≤t):
      ⟪P r f,P t f⟫_ℝ=‖P ((r+t)/2) f‖^2:=by
    rw [roundHeatOperator_symmetric (actual_heat_kernel hn) r,←roundHeatL2At_comp_apply hn hr ht,
      show r+t=2*((r+t)/2) by ring,roundHeatL2At_inner_double hn (by positivity),real_inner_self_eq_norm_sq]
    change ‖P ((r+t)/2) f‖^2=‖P (2*((r+t)/2)/2) f‖^2
    rw [show (2*((r+t)/2)/2)=((r+t)/2) by ring]
  have hDouble {r:ℝ}(hr:0≤r):H r=‖P (r/2) f‖^2:=by
    unfold H
    rw [show r=2*(r/2) by ring,roundHeatL2At_inner_double hn (div_nonneg hr (by norm_num)),real_inner_self_eq_norm_sq]
    change ‖P (r/2) f‖^2=‖P (2*(r/2)/2) f‖^2
    rw [show (2*(r/2)/2)=r/2 by ring]
  have hXH:(∫r,X r^2∂μ)≤∫r,H r∂μ:=by
    apply integral_mono_ae hX.integrable_sq hH
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h₀:0≤r:=ha.trans hr.1.le
    rw [hDouble h₀]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMono (div_nonneg h₀ (by norm_num)) (by linarith)) 2
  have hPair:⟪f,J⟫_ℝ=∫r,H r∂μ:=by
    rw [hJ]
    change (innerSL ℝ f) (∫r in a..l,P r f)=_
    rw [←(innerSL ℝ f).intervalIntegral_comp_comm hI,intervalIntegral.integral_of_le hal]
    rfl
  have hCs:=integral_abs_mul_le_sqrt_mul_sqrt hX (memLp_const (μ:=μ) (p:=2) (1:ℝ))
  have hμ:μ.real univ=l-a:=by simp [μ,Measure.real,sub_nonneg.mpr hal]
  have hCs':(∫r,X r∂μ)≤Real.sqrt (∫r,X r^2∂μ)*Real.sqrt (l-a):=by
    simpa only [X,abs_of_nonneg (norm_nonneg _),abs_one,mul_one,one_pow,integral_const,smul_eq_mul,hμ] using hCs
  have hMass:‖J‖^2≤l*⟪f,J⟫_ℝ:=by
    have hJnorm:‖J‖≤∫r,X r∂μ:=by rw [hJ,intervalIntegral.integral_of_le hal];exact norm_integral_le_integral_norm _
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (hJnorm.trans hCs') 2
    rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _),Real.sq_sqrt (sub_nonneg.mpr hal)] at hh
    rw [hPair]
    have hH₀:0≤ᵐ[μ] H:=by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      change 0≤H r
      rw [hDouble (ha.trans hr.1.le)]
      positivity
    exact (hh.trans (mul_le_mul_of_nonneg_right hXH (sub_nonneg.mpr hal))).trans
      (by nlinarith only [mul_nonneg ha (integral_nonneg_of_ae hH₀)])
  have hPair₁ (r:ℝ)(hr:0≤r):
      ⟪J,P r f⟫_ℝ=∫t,⟪P t f,P r f⟫_ℝ∂μ:=by
    rw [hJ,real_inner_comm]
    change (innerSL ℝ (P r f)) (∫t in a..l,P t f)=_
    rw [←(innerSL ℝ (P r f)).intervalIntegral_comp_comm hI,intervalIntegral.integral_of_le hal]
    apply integral_congr_ae
    exact Eventually.of_forall fun t=>by change ⟪P r f,P t f⟫_ℝ=⟪P t f,P r f⟫_ℝ;exact real_inner_comm _ _
  have hNonneg:0≤⟪J,P l f⟫_ℝ:=by
    rw [hPair₁ l hl.le]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [hInner (ha.trans hr.1.le) hl.le]
    positivity
  have hUpper:⟪J,P a f⟫_ℝ≤⟪f,J⟫_ℝ:=by
    rw [hPair₁ a ha,hPair]
    apply integral_mono_ae
    · exact ((roundHeatL2At_continuous hn f).inner continuous_const).intervalIntegrable a l |>.1
    · exact hH
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht₀:0≤t:=ha.trans ht.1.le
      rw [hInner ht₀ ha,hDouble ht₀]
      exact pow_le_pow_left₀ (norm_nonneg _) (hMono (div_nonneg ht₀ (by norm_num)) (by linarith)) 2
  have hGrad:‖roundH2Gradient u‖^2≤⟪f,J⟫_ℝ:=by
    rw [←real_inner_self_eq_norm_sq,←round_graph_green hn u u,hD,inner_sub_right]
    change ⟪J,P a f⟫_ℝ-⟪J,P l f⟫_ℝ≤_
    linarith only [hUpper,hNonneg]
  have hMass':l⁻¹*‖J‖^2≤⟪f,J⟫_ℝ:=by
    rw [←div_eq_inv_mul,div_le_iff₀ hl]
    simpa only [mul_comm l] using hMass
  exact (add_le_add hMass' hGrad).trans_eq (by ring)
end YauGap.Recovery
