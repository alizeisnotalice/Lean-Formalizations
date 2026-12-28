module
public import R545.ActualBallSmoothing
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000


theorem actual_ball_smoothing_translation {d:ℕ}(h:ℝ)(f:EVec d → ℝ≥0∞)(y:EVec d):
    ∫⁻x in closedBall y h,f x=∫⁻z in closedBall 0 h,f (y+z):=by
  rw[←lintegral_indicator measurableSet_closedBall,←lintegral_indicator measurableSet_closedBall,
    ←lintegral_add_left_eq_self ((closedBall y h).indicator f) y]
  apply lintegral_congr
  intro z
  have he:y+z∈closedBall y h↔z∈closedBall 0 h:=by
    rw[mem_closedBall,mem_closedBall,dist_eq_norm,dist_zero_right,add_sub_cancel_left]
  by_cases hz:z∈closedBall 0 h
  · rw[indicator_of_mem hz,indicator_of_mem (he.2 hz)]
  · rw[indicator_of_notMem hz,indicator_of_notMem (fun h=>hz (he.1 h))]

/-- Genuine finite positive smoothing is the image of the independent
original law and the actual normalized compact ball under vector addition. -/
theorem actual_ball_smoothing_map {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h):
    ballSmoothedMeasure μ h=(μ.prod (actualUniformBall d h)).map (fun p:EVec d×EVec d=>p.1+p.2):=by
  letI:=actualUniformBall_probability (d:=d) hh
  apply Measure.ext
  intro S hS
  let F:=S.indicator (fun _ : EVec d=>(1:ℝ≥0∞))
  have hF:Measurable F:=measurable_const.indicator hS
  have hAdd:Measurable (fun p:EVec d×EVec d=>p.1+p.2):=by fun_prop
  rw[←setLIntegral_one,←lintegral_indicator hS,actual_ball_smoothing_test μ hh F hF,
    ←setLIntegral_one,←lintegral_indicator hS,lintegral_map hF hAdd]
  have hFA:Measurable (fun p:EVec d×EVec d=>F (p.1+p.2)):=hF.comp hAdd
  rw[lintegral_prod (fun p:EVec d×EVec d=>F (p.1+p.2)) hFA.aemeasurable]
  let V:=ballSmoothVolume d h
  let U:=fun y:EVec d=>∫⁻x in closedBall y h,F x
  have hU:Measurable U:=by
    let K:=fun p:EVec d×EVec d=>ballSmoothIndicator h p.1 p.2*F p.2
    have hK:Measurable K:=(ballSmoothIndicator_measurable h).mul (hF.comp measurable_snd)
    have H:Measurable (fun y=>∫⁻x,K (y,x)):=hK.lintegral_prod_right
    convert H using 1
    funext y
    dsimp[U]
    rw[←lintegral_indicator measurableSet_closedBall]
    apply lintegral_congr;intro x
    unfold K ballSmoothIndicator
    by_cases hx:x∈closedBall y h
    · rw[indicator_of_mem hx,indicator_of_mem hx,one_mul]
    · rw[indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  change V⁻¹*(∫⁻y,U y∂μ)=∫⁻y,∫⁻z,F (y+z)∂actualUniformBall d h∂μ
  rw[←lintegral_const_mul'' V⁻¹ hU.aemeasurable]
  apply lintegral_congr;intro y
  unfold actualUniformBall
  rw[lintegral_smul_measure,smul_eq_mul]
  change V⁻¹*U y=V⁻¹*(∫⁻z in closedBall 0 h,F (y+z))
  rw[←actual_ball_smoothing_translation h F y]

theorem actual_ball_smoothing_support {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h L:ℝ}(hh:0 < h)(hSupp:∀ᵐx∂μ,‖x‖≤L):
    ∀ᵐx∂ballSmoothedMeasure μ h,‖x‖≤L+h:=by
  letI:=actualUniformBall_probability (d:=d) hh
  rw[actual_ball_smoothing_map μ hh,ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop : Measurable (fun p:EVec d×EVec d=>‖p.1+p.2‖)) measurable_const)).2
  filter_upwards [hSupp] with x hx
  filter_upwards [actualUniformBall_supported (d:=d) (h:=h)] with z hz
  exact (norm_add_le _ _).trans (add_le_add hx hz)

def ballSmoothRealDensity {d:ℕ}(μ:Measure (EVec d))(h:ℝ)(x:EVec d):ℝ:=
  (ballSmoothDensity μ h x).toReal

theorem ballSmoothRealDensity_nonneg {d:ℕ}(μ:Measure (EVec d))(h:ℝ)(x:EVec d):
    0 ≤ ballSmoothRealDensity μ h x:=ENNReal.toReal_nonneg

theorem ballSmoothRealDensity_measurable {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ](h:ℝ):
    Measurable (ballSmoothRealDensity μ h):=(ballSmoothDensity_measurable μ h).ennreal_toReal

theorem ballSmoothRealDensity_integrable {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h):Integrable (ballSmoothRealDensity μ h):=by
  refine ⟨(ballSmoothRealDensity_measurable μ h).aestronglyMeasurable,?_⟩
  rw[hasFiniteIntegral_iff_norm,show (fun x:EVec d=>ENNReal.ofReal ‖ballSmoothRealDensity μ h x‖)=ballSmoothDensity μ h from by
    funext x
    rw[Real.norm_of_nonneg (ballSmoothRealDensity_nonneg μ h x),ballSmoothRealDensity,
      ENNReal.ofReal_toReal (actual_ball_smoothing_density_finite μ hh x)]]
  have hMass:=actual_ball_smoothing_mass μ hh
  rw[ballSmoothedMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hMass
  rw[hMass];exact measure_lt_top _ _

theorem actual_ballSmoothRealDensity_memLp2 {d:ℕ}(μ:Measure (EVec d))[IsFiniteMeasure μ]
    {h:ℝ}(hh:0 < h)(hE:(∫⁻x,(ballSmoothDensity μ h x)^2)<∞):
    MemLp (ballSmoothRealDensity μ h) 2 volume:=by
  rw[←integrable_norm_rpow_iff (ballSmoothRealDensity_measurable μ h).aestronglyMeasurable (by norm_num) (by simp)]
  simp only[ENNReal.toReal_ofNat,Real.rpow_two]
  refine ⟨((ballSmoothRealDensity_measurable μ h).norm.pow_const _).aestronglyMeasurable,?_⟩
  rw[hasFiniteIntegral_iff_norm]
  convert hE using 1
  apply lintegral_congr
  intro x
  rw[norm_pow,Real.norm_of_nonneg (ballSmoothRealDensity_nonneg μ h x),Real.norm_of_nonneg (ballSmoothRealDensity_nonneg μ h x),ENNReal.ofReal_pow (ballSmoothRealDensity_nonneg μ h x),
    ballSmoothRealDensity,ENNReal.ofReal_toReal (actual_ball_smoothing_density_finite μ hh x)]

end
end R545.Actual
