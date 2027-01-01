module
public import R587.ActualCircleWaveMeans
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory Complex

def circleWaveNormSq (δ:ℝ):ℝ:=1+2*δ^2

def circleNormalizedWave (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):C(Circle,ℂ):=
  (((Real.sqrt (circleWaveNormSq δ))⁻¹:ℝ):ℂ)•circleWavePair δ s hδ hδ1

def circleWaveVariance (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):ℝ:=
  ∫z,(‖circleNormalizedWave δ s hδ hδ1 z‖^2-1)^2 ∂circleProbability

theorem circleWaveNormSq_pos (δ:ℝ):0<circleWaveNormSq δ:=by unfold circleWaveNormSq;nlinarith [sq_nonneg δ]

theorem circleNormalizedWave_sq (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1)(z:Circle):
    ‖circleNormalizedWave δ s hδ hδ1 z‖^2=‖circleWavePair δ s hδ hδ1 z‖^2/circleWaveNormSq δ:=by
  simp only [circleNormalizedWave,ContinuousMap.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,Real.sq_sqrt (circleWaveNormSq_pos δ).le]
  ring

theorem circleNormalizedWave_mass (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    ∫z,‖circleNormalizedWave δ s hδ hδ1 z‖^2 ∂circleProbability=1:=by
  simp_rw [circleNormalizedWave_sq]
  rw [integral_div,circleWavePair_mass,←circleWaveNormSq,div_self (circleWaveNormSq_pos δ).ne']

theorem circleWavePair_bound (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1)(z:Circle):
    ‖circleWavePair δ s hδ hδ1 z‖≤5:=by
  change ‖1+circleWave δ s hδ hδ1 z+circleWaveReverse δ s hδ hδ1 z‖≤5
  have hA:‖circleWave δ s hδ hδ1 z‖≤2:=blaschkeWave_norm_le hδ hδ1 (by
    change ‖toeplitzPhase s*(z:ℂ)‖=1;rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one])
  have hB:‖circleWaveReverse δ s hδ hδ1 z‖≤2:=blaschkeWave_norm_le hδ hδ1 (by
    change ‖toeplitzPhase s*((z⁻¹:Circle):ℂ)‖=1;rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one])
  have H:=norm_add_le (1+circleWave δ s hδ hδ1 z) (circleWaveReverse δ s hδ hδ1 z)
  have H':=norm_add_le (1:ℂ) (circleWave δ s hδ hδ1 z)
  rw [norm_one] at H'
  linarith

theorem circleNormalizedWave_bound (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1)(z:Circle):
    ‖circleNormalizedWave δ s hδ hδ1 z‖≤5:=by
  have H:=circleNormalizedWave_sq δ s hδ hδ1 z
  have hB:1≤circleWaveNormSq δ:=by unfold circleWaveNormSq;nlinarith [sq_nonneg δ]
  have hp:=circleWavePair_bound δ s hδ hδ1 z
  have H':‖circleNormalizedWave δ s hδ hδ1 z‖^2≤25:=by
    rw [H]
    apply (div_le_iff₀ (circleWaveNormSq_pos δ)).mpr
    nlinarith [norm_nonneg (circleWavePair δ s hδ hδ1 z)]
  nlinarith [norm_nonneg (circleNormalizedWave δ s hδ hδ1 z)]

/-- Normalization removes the constant mean shift, rather than introducing
a pointwise error larger than the sharp small variance. -/
theorem circleWaveVariance_centered_bound (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    circleWaveVariance δ s hδ hδ1≤
      ∫z,(‖circleWavePair δ s hδ hδ1 z‖^2-1)^2 ∂circleProbability:=by
  let W:=circleWavePair δ s hδ hδ1
  let b:=circleWaveNormSq δ
  have hb:0<b:=circleWaveNormSq_pos δ
  have hb1:1≤b:=by unfold b circleWaveNormSq;nlinarith [sq_nonneg δ]
  have hMean:∫z,‖W z‖^2 ∂circleProbability=b:=circleWavePair_mass δ s hδ hδ1
  have hS:Integrable (fun z:Circle=>‖W z‖^2) circleProbability:=
    (W.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI:Integrable (fun z:Circle=>(‖W z‖^2-1)^2) circleProbability:=
    ((W.continuous.norm.pow 2).sub continuous_const |>.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ:Integrable (fun z:Circle=>(‖W z‖^2-b)^2) circleProbability:=
    ((W.continuous.norm.pow 2).sub continuous_const |>.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he:∀z:Circle,(‖W z‖^2-b)^2=(‖W z‖^2-1)^2-2*(b-1)*(‖W z‖^2-1)+(b-1)^2:=by intro z;ring
  have hEq:(∫z,(‖W z‖^2-b)^2 ∂circleProbability)=
      (∫z,(‖W z‖^2-1)^2 ∂circleProbability)-(b-1)^2:=by
    simp_rw [he]
    have hF:Integrable (fun z:Circle=>2*(b-1)*(‖W z‖^2-1)) circleProbability:=
      (hS.sub (integrable_const (1:ℝ))).const_mul (2*(b-1))
    have hG:Integrable (fun z:Circle=>(‖W z‖^2-1)^2-2*(b-1)*(‖W z‖^2-1)) circleProbability:=hI.sub hF
    rw [integral_add hG (integrable_const _),integral_sub hI hF,integral_const_mul,
      integral_sub hS (integrable_const _),hMean]
    simp
    ring
  unfold circleWaveVariance
  simp_rw [circleNormalizedWave_sq]
  have hEq':∀z:Circle,(‖W z‖^2/b-1)^2=(‖W z‖^2-b)^2/b^2:=by
    intro z
    field_simp
    <;> ring
  change ∫z,(‖W z‖^2/b-1)^2 ∂circleProbability≤_
  simp_rw [hEq']
  rw [integral_div,hEq]
  apply (div_le_iff₀ (by positivity:b^2>0)).mpr
  have hN:0≤∫z,(‖W z‖^2-1)^2 ∂circleProbability:=integral_nonneg (fun _=>sq_nonneg _)
  have hB:1≤b^2:=by nlinarith
  nlinarith [mul_nonneg hN (sub_nonneg.mpr hB),sq_nonneg (b-1)]

theorem toeplitzPhase_chord_lower_small {s:ℝ}(hs:|s|≤1/10):
    |s|/2≤‖1-toeplitzPhase s‖:=by
  have hSin:|s|/2≤Real.sin |s|:=by
    let x:=|s|
    have hx:0≤x:=abs_nonneg _
    have hx1:x≤1/10:=hs
    change x/2≤Real.sin x
    have H:=Real.sin_ge_sub_cube (x:=x) hx
    have hsq:x^2≤1:=by nlinarith
    have hcube:=mul_nonneg hx (sub_nonneg.mpr hsq)
    nlinarith
  have hsin' : |Real.sin s|=Real.sin |s|:=Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_gt_three])
  calc
    _≤Real.sin |s|:=hSin
    _=|(1-toeplitzPhase s).im|:=by rw [Complex.sub_im,Complex.one_im,toeplitzPhase_im,zero_sub,abs_neg,hsin']
    _≤_:=Complex.abs_im_le_norm _

theorem circleWave_separated_chord {h s:ℝ}(hh:0<h)(hh1:h≤1/100)(hs:2*h≤|s|)(hs2:|s|≤4*h)(z:Circle):
    h≤‖1-toeplitzPhase s*(z:ℂ)‖ ∨ h≤‖1-toeplitzPhase s*((z⁻¹:Circle):ℂ)‖:=by
  let a:=toeplitzPhase s*(z:ℂ)
  let b:=toeplitzPhase s*((z⁻¹:Circle):ℂ)
  have ha:‖a‖=1:=by dsimp [a];rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one]
  have he:a*b=toeplitzPhase (2*s):=by
    change (toeplitzPhase s*(z:ℂ))*(toeplitzPhase s*((z⁻¹:Circle):ℂ))=_
    rw [Circle.coe_inv,show (toeplitzPhase s*(z:ℂ))*(toeplitzPhase s*(z:ℂ)⁻¹)=
      (toeplitzPhase s*toeplitzPhase s)*((z:ℂ)*(z:ℂ)⁻¹) by ring,
      mul_inv_cancel₀ z.coe_ne_zero,mul_one,toeplitzPhase_mul_add,←two_mul]
  have hL:=toeplitzPhase_chord_lower_small (s:=2*s) (by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith)
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),←he] at hL
  have H:‖1-a*b‖≤‖1-a‖+‖1-b‖:=by
    rw [show (1:ℂ)-a*b=(1-a)+a*(1-b) by ring]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,ha,one_mul])
  by_contra hn
  push_neg at hn
  change ‖1-a‖<h ∧ ‖1-b‖<h at hn
  linarith


end R587
