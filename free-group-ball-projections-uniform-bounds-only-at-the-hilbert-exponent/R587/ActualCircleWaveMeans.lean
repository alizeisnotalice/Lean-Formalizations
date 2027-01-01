module
public import R587.ActualUnitaryCircleCFC
public import Mathlib.Analysis.Complex.MeanValue
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Complex Metric
open scoped ENNReal

theorem blaschke_den_ne_disk {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){z:ℂ}(hz:‖z‖≤1):
    1-(1-(δ:ℂ))*z≠0:=by
  intro he
  have hh:(1-(δ:ℂ))*z=1:=by linear_combination -he
  have H:=congrArg norm hh
  rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith:0≤1-δ)] at H
  norm_num at H
  nlinarith [mul_nonneg (show 0≤1-δ by linarith) (sub_nonneg.mpr hz)]

theorem blaschkeWave_diffOnCl {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){a:ℂ}(ha:‖a‖=1):
    DiffContOnCl ℂ (fun z=>blaschkeWave δ (a*z)) (ball 0 1):=by
  have H:∀z∈closedBall (0:ℂ) 1,1-(1-(δ:ℂ))*(a*z)≠0:=by
    intro z hz
    apply blaschke_den_ne_disk hδ hδ1
    rw [norm_mul,ha,one_mul]
    simpa only [mem_closedBall,dist_zero_right] using hz
  have hd:DifferentiableOn ℂ (fun z:ℂ=>blaschkeWave δ (a*z)) (closedBall 0 1):=by
    unfold blaschkeWave
    apply DifferentiableOn.div
    · fun_prop
    · fun_prop
    · exact H
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball (0:ℂ) (show (1:ℝ)≠0 by norm_num)]
  exact hd

def circleWave (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):C(Circle,ℂ):=
  ⟨fun z=>blaschkeWave δ (toeplitzPhase s*(z:ℂ)),by
    unfold blaschkeWave
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro z
      apply blaschke_den_ne hδ hδ1
      rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one]⟩

def circleWaveReverse (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):C(Circle,ℂ):=
  (circleWave δ s hδ hδ1).comp ⟨fun z=>z⁻¹,continuous_inv⟩

def circleWavePair (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):C(Circle,ℂ):=
  1+circleWave δ s hδ hδ1+circleWaveReverse δ s hδ hδ1

theorem blaschkeWave_conj (δ:ℝ)(z:ℂ):
    star (blaschkeWave δ z)=blaschkeWave δ (star z):=by simp [blaschkeWave,Complex.star_def]

theorem toeplitzPhase_mul_add (s t:ℝ):toeplitzPhase s*toeplitzPhase t=toeplitzPhase (s+t):=by
  unfold toeplitzPhase
  rw [←Complex.exp_add]
  push_cast
  ring_nf

theorem toeplitzPhase_neg (s:ℝ):toeplitzPhase (-s)=star (toeplitzPhase s):=by
  unfold toeplitzPhase
  rw [Complex.star_def,←Complex.exp_conj]
  congr 1
  simp

theorem circleProbability_analytic_mean (f:ℂ→ℂ)(hf:DiffContOnCl ℂ f (ball 0 1))
    (F:C(Circle,ℂ))(hF:∀z,F z=f z):
    ∫z,F z ∂circleProbability=f 0:=by
  rw [circleProbability_integral]
  have hf' :DiffContOnCl ℂ f (ball 0 |(1:ℝ)|):=by simpa using hf
  have H:=hf'.circleAverage (c:=0) (R:=1)
  rw [Real.circleAverage_def] at H
  have he:∀θ:ℝ,F (Circle.exp θ)=f (circleMap 0 1 θ):=by
    intro θ
    rw [hF]
    congr 1
    simp [circleMap,Circle.coe_exp,mul_comm]
  simp_rw [he]
  exact H

theorem circleWave_mean (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ∫z,circleWave δ s hδ hδ1 z ∂circleProbability=-(δ:ℂ):=by
  rw [circleProbability_analytic_mean _ (blaschkeWave_diffOnCl hδ hδ1 (toeplitzPhase_norm s))
    _ (fun _=>rfl)]
  simp [blaschkeWave]

theorem circleWaveReverse_neg_star (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    star (circleWaveReverse δ s hδ hδ1)=circleWave δ (-s) hδ hδ1:=by
  ext z
  change star (blaschkeWave δ (toeplitzPhase s*((z⁻¹:Circle):ℂ)))=
    blaschkeWave δ (toeplitzPhase (-s)*(z:ℂ))
  rw [blaschkeWave_conj,star_mul',Complex.star_def,Circle.coe_inv_eq_conj,Complex.conj_conj,←Complex.star_def,←toeplitzPhase_neg]

theorem circleWave_cross_mean (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    (∫z,circleWave δ s hδ hδ1 z*star (circleWaveReverse δ s hδ hδ1 z) ∂circleProbability)=(δ:ℂ)^2:=by
  have H:=circleProbability_analytic_mean
    (fun z=>blaschkeWave δ (toeplitzPhase s*z)*blaschkeWave δ (toeplitzPhase (-s)*z))
    (show DiffContOnCl ℂ _ (ball 0 1) from ⟨
      (blaschkeWave_diffOnCl hδ hδ1 (toeplitzPhase_norm s)).differentiableOn.mul (blaschkeWave_diffOnCl hδ hδ1 (toeplitzPhase_norm (-s))).differentiableOn,
      (blaschkeWave_diffOnCl hδ hδ1 (toeplitzPhase_norm s)).continuousOn.mul (blaschkeWave_diffOnCl hδ hδ1 (toeplitzPhase_norm (-s))).continuousOn⟩)
    (circleWave δ s hδ hδ1 * circleWave δ (-s) hδ hδ1) (fun _=>rfl)
  simp only [mul_zero,blaschkeWave,add_zero,sub_zero,mul_one,div_one,neg_mul_neg] at H
  have he:∀z:Circle,star (circleWaveReverse δ s hδ hδ1 z)=circleWave δ (-s) hδ hδ1 z:=
    fun z=>congrArg (fun f:C(Circle,ℂ)=>f z) (circleWaveReverse_neg_star δ s hδ hδ1)
  simp_rw [he]
  exact H.trans (by ring)

theorem circleWave_mass (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ∫z,‖circleWave δ s hδ hδ1 z‖^2 ∂circleProbability=2*δ:=by
  let A:=circleWave δ s hδ hδ1
  have hf:∀z:Circle,‖A z‖^2=-2*(A z).re:=by
    intro z
    have hu:‖1+A z‖=1:=blaschke_unit_offset hδ hδ1 (by
      change ‖toeplitzPhase s*(z:ℂ)‖=1;rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one])
    have H:Complex.normSq (1+A z)=1:=by rw [Complex.normSq_eq_norm_sq,hu];norm_num
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im] at H ⊢
    nlinarith
  change ∫z,‖A z‖^2 ∂circleProbability=2*δ
  simp_rw [hf]
  rw [integral_const_mul]
  have hI:=A.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ:=circleProbability)
  rw [show (∫ z, (A z).re ∂circleProbability)=(∫z,A z ∂circleProbability).re from Complex.reCLM.integral_comp_comm hI]
  rw [circleWave_mean]
  simp

theorem circleWaveReverse_mass (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ∫z,‖circleWaveReverse δ s hδ hδ1 z‖^2 ∂circleProbability=2*δ:=by
  have H:=circleWaveReverse_neg_star δ s hδ hδ1
  have he:∀z:Circle,‖circleWaveReverse δ s hδ hδ1 z‖=‖circleWave δ (-s) hδ hδ1 z‖:=by
    intro z
    rw [←norm_star]
    exact congrArg norm (congrArg (fun f:C(Circle,ℂ)=>f z) H)
  simp_rw [he]
  exact circleWave_mass δ (-s) hδ hδ1

theorem circleWavePair_point (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1)(z:Circle):
    ‖circleWavePair δ s hδ hδ1 z‖^2-1=
      2*(circleWave δ s hδ hδ1 z*star (circleWaveReverse δ s hδ hδ1 z)).re:=by
  apply blaschke_two_wave_identity
  · apply blaschke_unit_offset hδ hδ1
    rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one]
  · apply blaschke_unit_offset hδ hδ1
    rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one]

theorem circleWavePair_mass (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ∫z,‖circleWavePair δ s hδ hδ1 z‖^2 ∂circleProbability=1+2*δ^2:=by
  let W:=circleWavePair δ s hδ hδ1
  let A:=circleWave δ s hδ hδ1
  let B:=circleWaveReverse δ s hδ hδ1
  have hi:Integrable (fun z:Circle=>‖W z‖^2) circleProbability:=
    (W.continuous.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (fun z:Circle=>A z*star (B z)) circleProbability:=
    (A.continuous.mul B.continuous.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H:∫z,‖W z‖^2-1 ∂circleProbability=∫z,2*(A z*star (B z)).re ∂circleProbability:=by
    apply integral_congr_ae
    exact ae_of_all _ (circleWavePair_point δ s hδ hδ1)
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_const_mul] at H
  rw [show (∫ z, (A z*star (B z)).re ∂circleProbability)=(∫ z,A z*star (B z) ∂circleProbability).re from Complex.reCLM.integral_comp_comm hj,
    circleWave_cross_mean δ s hδ hδ1] at H
  rw [←Complex.ofReal_pow,Complex.ofReal_re] at H
  linarith

end R587
