module
public import R532.ActualBesselWeightTail
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualImproperPositiveRay (g:ℝ→ℂ):ℂ:=limUnder atTop (fun R:ℝ=>∫y in 0..R,g y)

/-- Absolute convergence is not assumed. True uniform oscillatory
finite-interval tails give the actual improper integral and its tail. -/
theorem actualImproperPositiveRay_exists (g:ℝ→ℂ)(hg:Continuous g){D a:ℝ}(hD:0≤D)(ha:0<a)
    (hTail:∀R≥1,∀S≥R,‖∫y in R..S,g y‖≤D*R^(-a)):
    Tendsto (fun R:ℝ=>∫y in 0..R,g y) atTop (𝓝 (actualImproperPositiveRay g)):=by
  have hC:CauchySeq (fun R:ℝ=>∫y in 0..R,g y):=by
    rw [Metric.cauchySeq_iff']
    intro e he
    have H:Tendsto (fun R:ℝ=>D*R^(-a)) atTop (𝓝 0):=by simpa using (tendsto_rpow_neg_atTop ha).const_mul D
    obtain ⟨T,hT⟩:=eventually_atTop.1 (H.eventually (Iio_mem_nhds he))
    let R:=max 1 T
    have hR:1≤R:=le_max_left _ _
    refine ⟨R,fun S hS=>?_⟩
    rw [dist_eq_norm,←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 R)
      (hg.intervalIntegrable R S),add_sub_cancel_left]
    exact (hTail R hR S hS).trans_lt (hT R (le_max_right _ _))
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hC)

theorem actualImproperPositiveRay_error (g:ℝ→ℂ)(hg:Continuous g){D a:ℝ}(hD:0≤D)(ha:0<a)
    (hTail:∀R≥1,∀S≥R,‖∫y in R..S,g y‖≤D*R^(-a))
    {R:ℝ}(hR:1≤R):
    ‖actualImproperPositiveRay g-(∫y in 0..R,g y)‖≤D*R^(-a):=by
  have H: Tendsto (fun S:ℝ=>(∫y in 0..S,g y)-(∫y in 0..R,g y)) atTop
      (𝓝 (actualImproperPositiveRay g-(∫y in 0..R,g y))):=
    (actualImproperPositiveRay_exists g hg hD ha hTail).sub_const _
  apply le_of_tendsto H.norm
  filter_upwards [eventually_ge_atTop R] with S hS
  change ‖(∫y in 0..S,g y)-(∫y in 0..R,g y)‖≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 R)
      (hg.intervalIntegrable R S),add_sub_cancel_left]
  exact hTail R hR S hS

def actualBesselOscillation (s γ κ τ N y:ℝ):ℂ:=
  (actualBesselWeight s γ κ τ N y:ℂ)*actualPhaseExp id y

def actualBesselNormalizedIntegral (s γ κ τ N:ℝ):ℂ:=
  actualImproperPositiveRay (actualBesselOscillation s γ κ τ N)

theorem actualBesselOscillation_continuous (s γ κ τ N:ℝ):
    Continuous (actualBesselOscillation s γ κ τ N):=by
  unfold actualBesselOscillation actualPhaseExp
  exact (Complex.continuous_ofReal.comp (actualBesselWeight_smooth s γ κ τ N).continuous).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

theorem actualBesselOscillation_local_limit {s ε C R:ℝ}(hs:0<s)(hε:0<ε)(hsε:s+ε<1)(hC:0<C)
    (γ κ τ:ℝ)(hR:0<R)
    (hEnv:∀N≥1,∀y>0,(y≤1→actualBesselWeight s γ κ τ N y≤C*y^(-s-ε))∧
      (1≤y→actualBesselWeight s γ κ τ N y≤C*y^(-s+ε))):
    Tendsto (fun N:ℝ=>∫y in 0..R,actualBesselOscillation s γ κ τ N y) atTop
      (𝓝 (∫y in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) y)):=by
  simp_rw [intervalIntegral.integral_of_le hR.le]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y:ℝ=>C*y^(-s-ε)+C*y^(-s+ε))
  · exact Eventually.of_forall (fun N=>(actualBesselOscillation_continuous s γ κ τ N).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    have hy0:0<y:=hy.1
    unfold actualBesselOscillation
    rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (actualBesselWeight_pos s γ κ τ N y)]
    rcases le_total y 1 with h|h
    · exact ((hEnv N hN y hy0).1 h).trans (le_add_of_nonneg_right (mul_nonneg hC.le (Real.rpow_nonneg hy0.le _)))
    · exact ((hEnv N hN y hy0).2 h).trans (le_add_of_nonneg_left (mul_nonneg hC.le (Real.rpow_nonneg hy0.le _)))
  · have H1:=intervalIntegral.intervalIntegrable_rpow' (r:= -s-ε) (a:=0) (b:=R) (by linarith : -1< -s-ε)
    have H2:=intervalIntegral.intervalIntegrable_rpow' (r:= -s+ε) (a:=0) (b:=R) (by linarith : -1< -s+ε)
    exact (H1.1.const_mul C).add (H2.1.const_mul C)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    have hy0:0<y:=hy.1
    have H:Tendsto (fun N:ℝ=>(actualBesselWeight s γ κ τ N y:ℂ)) atTop (𝓝 ((y^(-s):ℝ):ℂ)):=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (actualBesselWeight_limit s γ κ τ hy0)
    have HH:=H.mul_const (actualPhaseExp id y)
    unfold actualBesselOscillation
    convert HH using 1
    unfold actualGammaLaplaceIntegrand actualPhaseExp
    rw [neg_neg,mul_comm Complex.I]
    rfl

/-- The actual oscillatory normalized zero-time kernel integral,
including every original signed logarithmic weight. -/
theorem actual_bessel_normalized_limit {s:ℝ}(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    Tendsto (actualBesselNormalizedIntegral s γ κ τ) atTop (𝓝 (actualGammaOscConstant s)):=by
  let ε:=min s (1-s)/2
  have hε:0<ε:=by unfold ε;positivity
  have hεs:ε<s:=by dsimp[ε];linarith [min_le_left s (1-s)]
  have hsε:s+ε<1:=by dsimp[ε];linarith [min_le_right s (1-s)]
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs hε γ κ τ
  let D:=4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))
  have hD:0≤D:=by dsimp[D];positivity
  have hRate:Tendsto (fun R:ℝ=>D*R^(-s+ε)) atTop (𝓝 0):=by
    have H:= (tendsto_rpow_neg_atTop (show 0<s-ε by linarith)).const_mul D
    simpa only [neg_sub,mul_zero,show ε-s= -s+ε by ring] using H
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨T,hT⟩:=eventually_atTop.1 (hRate.eventually (Iio_mem_nhds (show 0<e/3 by positivity)))
  obtain ⟨U,hU⟩:=Metric.tendsto_atTop.mp (actualGammaOscillatory_limit hs hs1) (e/3) (by positivity)
  let R:=max 1 (max T U)
  have hR:1≤R:=le_max_left _ _
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hTR:T≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have hUR:U≤R:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A,hA⟩:=Metric.tendsto_atTop.mp (actualBesselOscillation_local_limit hs hε hsε hC γ κ τ hR0 hEnv)
    (e/3) (by positivity)
  refine ⟨max 1 A,fun N hN=>?_⟩
  have hN1:1≤N:=(le_max_left _ _).trans hN
  have hN2:A≤N:=(le_max_right _ _).trans hN
  let f:=actualBesselOscillation s γ κ τ N
  have hE:=actualImproperPositiveRay_error f (actualBesselOscillation_continuous s γ κ τ N) hD
    (show 0<s-ε by linarith)
    (fun r hr S hS=>by
      have H:=actualBesselWeight_interval_tail hs hε hεs hC γ κ τ hN1 hr hS
        (fun y hy=>(hEnv N hN1 y (zero_lt_one.trans_le hy)).2 hy)
      change ‖∫y in r..S,(actualBesselWeight s γ κ τ N y:ℂ)*actualPhaseExp id y‖≤D*r^(-(s-ε))
      rw [show -(s-ε)= -s+ε by ring]
      exact H) hR
  have h1:dist (actualBesselNormalizedIntegral s γ κ τ N) (∫y in 0..R,f y)<e/3:=by
    rw [dist_eq_norm]
    have H:=hT R hTR
    rw [show -(s-ε)= -s+ε by ring] at hE
    exact hE.trans_lt H
  have h2:=hA N hN2
  have h3:=hU R hUR
  have H:=dist_triangle (actualBesselNormalizedIntegral s γ κ τ N) (∫y in 0..R,f y) (actualGammaOscConstant s)
  have H':=dist_triangle (∫y in 0..R,f y) (∫y in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) y)
    (actualGammaOscConstant s)
  change dist (∫y in 0..R,f y) (∫y in 0..R,actualGammaLaplaceIntegrand (-s) (-Complex.I) y)<e/3 at h2
  linarith

end
end R532
