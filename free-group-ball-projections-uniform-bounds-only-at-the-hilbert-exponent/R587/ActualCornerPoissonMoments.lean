module
public import R587.PublicPaperVocabulary
public import R587.ActualCircleWaveMeans
public import Mathlib.Analysis.Complex.Poisson
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Complex Metric

-- R587.cornerDensityDen is defined in the literal public mathematical vocabulary.

theorem cornerDensityDen_pos {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(θ:ℝ):0<cornerDensityDen σ θ:=by
  unfold cornerDensityDen
  have H:=blaschke_den_ne (δ:=1-σ) (by linarith) (by linarith) (toeplitzPhase_norm (2*θ))
  have he:1-(1-((1-σ:ℝ):ℂ))*toeplitzPhase (2*θ)=1-(σ:ℂ)*toeplitzPhase (2*θ):=by push_cast;ring
  rw [he] at H
  exact sq_pos_of_pos (norm_pos_iff.mpr H)

theorem cornerDensityDen_cont (σ:ℝ):Continuous (cornerDensityDen σ):=by
  unfold cornerDensityDen toeplitzPhase
  fun_prop

theorem cornerDensityDen_phase_sub {σ:ℝ}(θ:ℝ):
    ‖toeplitzPhase (2*θ)-(σ:ℂ)‖^2=cornerDensityDen σ θ:=by
  have H:Complex.normSq (toeplitzPhase (2*θ))=1:=by rw [Complex.normSq_eq_norm_sq,toeplitzPhase_norm];norm_num
  unfold cornerDensityDen
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
     Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im] at H ⊢
  nlinarith [congrArg (fun x:ℝ=> (1-σ^2)*x) H]

theorem cornerPoisson_phase (σ θ:ℝ):
    poissonKernel 0 (σ:ℂ) (toeplitzPhase (2*θ))=(1-σ^2)/cornerDensityDen σ θ:=by
  rw [poissonKernel_def,sub_zero,sub_zero,toeplitzPhase_norm,one_pow,cornerDensityDen_phase_sub]
  simp [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem cornerPoisson_even_integral {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(j:ℕ):
    ∫θ in (0:ℝ)..Real.pi, Real.cos ((2*(j:ℝ))*θ)/cornerDensityDen σ θ =
      Real.pi*σ^j/(1-σ^2):=by
  have hball:(σ:ℂ)∈ball (0:ℂ) 1:=by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ]
    exact hσ1
  have hd:DiffContOnCl ℂ (fun z:ℂ=>z^j) (ball 0 1):=(differentiable_id.pow j).diffContOnCl
  have H:=hd.circleAverage_poissonKernel_smul hball
  rw [Real.circleAverage_def] at H
  have he:∀t:ℝ,(poissonKernel (0:ℂ) (σ:ℂ) • (fun z:ℂ=>z^j)) (circleMap 0 1 (2*t))=
      ((1-σ^2)/cornerDensityDen σ t:ℝ)•toeplitzPhase (2*t)^j:=by
    intro t
    have hmap:circleMap (0:ℂ) 1 (2*t)=toeplitzPhase (2*t):=by
      simp [circleMap,toeplitzPhase,mul_comm]
    rw [hmap,Pi.smul_apply',cornerPoisson_phase]
  have hScale:=intervalIntegral.integral_comp_mul_right (f:=fun t:ℝ=>
      (poissonKernel (0:ℂ) (σ:ℂ) • (fun z:ℂ=>z^j)) (circleMap 0 1 t))
      (a:=0) (b:=Real.pi) (show (2:ℝ)≠0 by norm_num)
  simp only [zero_mul,mul_comm Real.pi] at hScale
  simp only [mul_comm _ (2:ℝ)] at hScale
  have hNorm: (2*Real.pi)⁻¹ • (2:ℝ) •
      (∫ θ in (0:ℝ)..Real.pi, ((1-σ^2)/cornerDensityDen σ θ:ℝ)•toeplitzPhase (2*θ)^j)=(σ:ℂ)^j:=by
    simp_rw [he] at hScale
    rw [←H,hScale,smul_smul (2:ℝ),show (2:ℝ)*2⁻¹=1 by norm_num,one_smul]
  have hI:IntervalIntegrable (fun θ:ℝ=>((1-σ^2)/cornerDensityDen σ θ:ℝ)•toeplitzPhase (2*θ)^j) volume 0 Real.pi:=
    (((continuous_const.div (cornerDensityDen_cont σ) (fun θ=>(cornerDensityDen_pos hσ hσ1 θ).ne')).smul
      ((by unfold toeplitzPhase;fun_prop : Continuous (fun θ:ℝ=>toeplitzPhase (2*θ))).pow j))).intervalIntegrable _ _
  have hr:=congrArg Complex.re hNorm
  simp only [Complex.smul_re,←Complex.ofReal_pow,Complex.ofReal_re] at hr
  change (2*Real.pi)⁻¹*(2*((∫ θ in (0:ℝ)..Real.pi, ((1-σ^2)/cornerDensityDen σ θ:ℝ)•toeplitzPhase (2*θ)^j)).re)=(σ^j:ℝ) at hr
  have hRe:(∫ θ in (0:ℝ)..Real.pi,((1-σ^2)/cornerDensityDen σ θ:ℝ)•toeplitzPhase (2*θ)^j).re=
      ∫ θ in (0:ℝ)..Real.pi,((1-σ^2)/cornerDensityDen σ θ)*Real.cos ((2*(j:ℝ))*θ):=by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le Real.pi_pos.le]
    rw [←show (∫ θ in Ioc (0:ℝ) Real.pi,(((1-σ^2)/cornerDensityDen σ θ:ℝ)•toeplitzPhase (2*θ)^j).re)=
       (∫ θ in Ioc (0:ℝ) Real.pi,((1-σ^2)/cornerDensityDen σ θ:ℝ)•toeplitzPhase (2*θ)^j).re from
       Complex.reCLM.integral_comp_comm hI.1]
    apply integral_congr_ae
    exact ae_of_all _ fun θ=>by
      dsimp only
      rw [Complex.smul_re,←zpow_natCast (toeplitzPhase (2*θ)) j,toeplitzPhase_pow]
      have H':(toeplitzPhase (((j:ℤ):ℝ)*(2*θ))).re=Real.cos ((2*(j:ℝ))*θ):=by
        unfold toeplitzPhase
        rw [Complex.exp_re]
        push_cast
        simp [Complex.mul_im]
        ring_nf
      rw [H',smul_eq_mul]
  rw [hRe] at hr
  have hE:∀θ:ℝ,((1-σ^2)/cornerDensityDen σ θ)*Real.cos (2*(j:ℝ)*θ)=
      (1-σ^2)*(Real.cos (2*(j:ℝ)*θ)/cornerDensityDen σ θ):=by intro θ;ring
  simp_rw [hE] at hr
  rw [intervalIntegral.integral_const_mul] at hr
  have hd₀:0<1-σ^2:=by nlinarith [mul_nonneg hσ (sub_nonneg.mpr hσ1.le)]
  field_simp [Real.pi_ne_zero,hd₀.ne'] at hr ⊢
  nlinarith

end R587
