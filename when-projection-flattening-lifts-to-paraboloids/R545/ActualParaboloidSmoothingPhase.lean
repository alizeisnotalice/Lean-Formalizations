module
public import R545.ActualBallSmoothingLaw
public import R545.ActualFejerFourier
public import R545.ActualCompactFourierLipschitz

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_graphAppend_norm_le {d:ℕ}(x:EVec d)(a:ℝ):
    ‖graphAppend x a‖≤‖x‖+|a|:=by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw[graphAppend_norm_sq,add_sq,sq_abs]
  nlinarith [mul_nonneg (norm_nonneg x) (abs_nonneg a)]

theorem actual_paraboloid_uniform_shift {d:ℕ}(x z:EVec d){L h:ℝ}(hL:1 ≤ L)(hh:0 < h)(hh1:h ≤ 1)
    (hx:‖x‖≤L)(hz:‖z‖≤h):
    ‖paraboloidMap (x+z)-paraboloidMap x‖≤4*L*h:=by
  rw[paraboloidMap,graphMap_difference,add_sub_cancel_left]
  have hT:|‖x+z‖^2-‖x‖^2|≤2*L*h+h^2:=by
    rw[norm_add_sq_real]
    have H:=abs_add_le (2*⟪x,z⟫) (‖z‖^2)
    rw[abs_of_nonneg (sq_nonneg ‖z‖),abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
    have hInner:|⟪x,z⟫|≤L*h:=(abs_real_inner_le_norm x z).trans
      (mul_le_mul hx hz (norm_nonneg _) (by linarith))
    have hSq:=pow_le_pow_left₀ (norm_nonneg _) hz 2
    convert H.trans (show 2*|⟪x,z⟫|+‖z‖^2 ≤ 2*L*h+h^2 by linarith) using 1
    congr 1;ring
  refine (actual_graphAppend_norm_le _ _).trans ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) hh.le,mul_nonneg (sub_nonneg.mpr hh1) hh.le]

theorem actual_paraboloid_phase_shift {d:ℕ}(x z:EVec d)(ξ:EVec (d+1))
    {L h R:ℝ}(hL:1 ≤ L)(hh:0 < h)(hh1:h ≤ 1)(hR:1 ≤ R)
    (hx:‖x‖≤L)(hz:‖z‖≤h)(hξ:‖ξ‖≤R):
    ‖phase ξ (paraboloidMap (x+z))-phase ξ (paraboloidMap x)‖≤16*Real.pi*R*L*h:=by
  unfold phase
  refine (complex_unit_exp_difference _ _).trans ?_
  rw[←inner_sub_left,real_inner_smul_right,abs_mul,abs_neg,abs_of_nonneg (by positivity:0 ≤ 2*Real.pi)]
  have H:=abs_real_inner_le_norm (paraboloidMap (x+z)-paraboloidMap x) ξ
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity)) (by positivity)).trans ?_
  have H':‖paraboloidMap (x+z)-paraboloidMap x‖*‖ξ‖≤(4*L*h)*R:=
    mul_le_mul (actual_paraboloid_uniform_shift x z hL hh hh1 hx hz) hξ (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left H' Real.pi_pos.le]

/-- Actual physical lift transform is uniformly approximated by the
actual positive compact ball smoothing of a bounded input law. -/
theorem actual_paraboloid_smoothed_fourier_approx {d:ℕ}(ν:Measure (EVec d))[IsFiniteMeasure ν]
    (hMass:ν univ ≤ 1){L h R:ℝ}(hL:1 ≤ L)(hh:0 < h)(hh1:h ≤ 1)(hR:1 ≤ R)
    (hSupp:∀ᵐx∂ν,‖x‖≤L)(ξ:EVec (d+1))(hξ:‖ξ‖≤R):
    ‖fourierMeasure ((ballSmoothedMeasure ν h).map (paraboloidMap (d:=d))) ξ-
      fourierMeasure (ν.map (paraboloidMap (d:=d))) ξ‖≤16*Real.pi*R*L*h:=by
  let β:=actualUniformBall d h
  letI:IsProbabilityMeasure β:=actualUniformBall_probability hh
  let G:=fun p:EVec d×EVec d=>phase ξ (paraboloidMap (p.1+p.2))
  let H:=fun p:EVec d×EVec d=>phase ξ (paraboloidMap p.1)
  have hF:Measurable (paraboloidMap (d:=d)):=(paraboloidMap_continuous d).measurable
  have hCont:Continuous (phase ξ):=by unfold phase;fun_prop
  have hG:Continuous G:=hCont.comp ((paraboloidMap_continuous d).comp (by fun_prop))
  have hH:Continuous H:=hCont.comp ((paraboloidMap_continuous d).comp continuous_fst)
  have hNorm(p:EVec d×EVec d):‖G p‖=1:=by dsimp[G,phase];exact Complex.norm_exp_ofReal_mul_I _
  have hNormH(p:EVec d×EVec d):‖H p‖=1:=by dsimp[H,phase];exact Complex.norm_exp_ofReal_mul_I _
  have hI:Integrable G (ν.prod β):=(integrable_const (1:ℝ)).mono hG.aestronglyMeasurable
    (Eventually.of_forall fun p=>by rw[hNorm,norm_one])
  have hIH:Integrable H (ν.prod β):=(integrable_const (1:ℝ)).mono hH.aestronglyMeasurable
    (Eventually.of_forall fun p=>by rw[hNormH,norm_one])
  have hEq1:fourierMeasure ((ballSmoothedMeasure ν h).map (paraboloidMap (d:=d))) ξ=∫p,G p∂ν.prod β:=by
    rw[actual_ball_smoothing_map ν hh,fourierMeasure,charFun_apply,
      Measure.map_map hF (by fun_prop),integral_map (by fun_prop) (by fun_prop)]
    rfl
  have hEq2:fourierMeasure (ν.map (paraboloidMap (d:=d))) ξ=∫p,H p∂ν.prod β:=by
    rw[integral_prod _ hIH,fourierMeasure,charFun_apply,integral_map hF.aemeasurable (by fun_prop)]
    simp [H,phase]
  rw[hEq1,hEq2,←integral_sub hI hIH]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hAE:∀ᵐp∂ν.prod β,‖G p-H p‖≤16*Real.pi*R*L*h:=by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (hG.sub hH).norm.measurable measurable_const)).2
    filter_upwards[hSupp] with x hx
    filter_upwards[actualUniformBall_supported (d:=d) (h:=h)] with z hz
    exact actual_paraboloid_phase_shift x z ξ hL hh hh1 hR hx hz hξ
  have Hbound:=integral_mono_ae (hI.sub hIH).norm (integrable_const _) hAE
  refine Hbound.trans ?_
  rw[integral_const,smul_eq_mul,Measure.real,←univ_prod_univ,Measure.prod_prod,show β univ=1 from measure_univ,mul_one]
  exact (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hMass))
    (by positivity)).trans_eq (one_mul _)

end
end R545.Actual
