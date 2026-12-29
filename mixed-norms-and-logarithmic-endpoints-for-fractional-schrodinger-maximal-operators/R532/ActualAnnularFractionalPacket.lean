module
public import R532.ActualAnnularFractionalGlobal
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def fractionalNormalizedPacket (g:LinePacket)(N:ℝ)(hN:0<N):LinePacket:=
  ((2*Real.pi:ℝ):ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2*Real.pi/N) (div_pos Real.two_pi_pos hN).ne') : ℝ≃L[ℝ]ℝ) g

theorem fractionalNormalizedPacket_apply (g:LinePacket)(N:ℝ)(hN:0<N)(y:ℝ):
    fractionalNormalizedPacket g N hN y=((2*Real.pi:ℝ):ℂ)*g ((2*Real.pi/N)*y):=by
  simp[fractionalNormalizedPacket,Units.smul_def,smul_eq_mul,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

theorem fractionalNormalizedPacket_fourier (g:LinePacket)(N:ℝ)(hN:0<N)(ξ:ℝ):
    (𝓕 (fractionalNormalizedPacket g N hN)) ξ=(N:ℂ)*angularFourier g (N*ξ):=by
  rw[←SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simp_rw[fractionalNormalizedPacket_apply]
  let a:=2*Real.pi/N
  have ha:0<a:=div_pos Real.two_pi_pos hN
  have he:(fun y:ℝ=>Complex.exp (((-(2*Real.pi)*(y*ξ):ℝ):ℂ)*Complex.I)*(((2*Real.pi:ℝ):ℂ)*g (a*y)))=
      fun y=>((2*Real.pi:ℝ):ℂ)*(Complex.exp (↑(-(a*y)*(N*ξ))*Complex.I)*g (a*y)):=by
    funext y
    have H:-(2*Real.pi)*(y*ξ)=-(a*y)*(N*ξ):=by unfold a;field_simp
    rw[H]
    ring
  simp only [smul_eq_mul]
  simp_rw[show ∀y:ℝ,-2*Real.pi*y*ξ=-(2*Real.pi)*(y*ξ) from fun y=>by ring]
  change (∫y,Complex.exp (((-(2*Real.pi)*(y*ξ):ℝ):ℂ)*Complex.I)*(((2*Real.pi:ℝ):ℂ)*g (a*y)))=_
  rw[he,integral_const_mul,Measure.integral_comp_mul_left (fun x=>Complex.exp (↑(-x*(N*ξ))*Complex.I)*g x) a,
    abs_of_pos (inv_pos.mpr ha),Complex.real_smul]
  unfold angularFourier a
  push_cast
  have hp:((Real.pi:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn:(N:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hN.ne'
  field_simp[hp,hn]
  congr 1
  funext y
  congr 2
  ring

theorem fractionalNormalizedPacket_mass (g:LinePacket)(N p:ℝ)(hN:0<N):
    physicalPMass p ((fractionalNormalizedPacket g N hN).toLp 2)=
      (2*Real.pi)^(p-1)*N*(∫y,‖g y‖^p):=by
  unfold physicalPMass
  have he:(fun y:ℝ=>‖((fractionalNormalizedPacket g N hN).toLp 2:ℝ→ℂ) y‖^p)=ᵐ[volume] fun y=>‖fractionalNormalizedPacket g N hN y‖^p:=by
    filter_upwards[SchwartzMap.coeFn_toLp (fractionalNormalizedPacket g N hN) (by norm_num:(2:ℝ≥0∞)≠0) volume] with y hy
    rw[hy]
  rw[integral_congr_ae he]
  simp_rw[fractionalNormalizedPacket_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg Real.two_pi_pos.le]
  simp_rw[show ∀y:ℝ, ((2*Real.pi)*‖g (2*Real.pi/N*y)‖)^p=(2*Real.pi)^p*‖g (2*Real.pi/N*y)‖^p from fun y=>Real.mul_rpow Real.two_pi_pos.le (norm_nonneg _)]
  rw[integral_const_mul,Measure.integral_comp_mul_left (fun y=>‖g y‖^p) (2*Real.pi/N),
    abs_of_pos (inv_pos.mpr (div_pos Real.two_pi_pos hN)),smul_eq_mul]
  rw[show (2*Real.pi/N)⁻¹=N/(2*Real.pi) by field_simp]
  have H:(2*Real.pi)^(p-1)=(2*Real.pi)^p/(2*Real.pi):=by rw[Real.rpow_sub Real.two_pi_pos,Real.rpow_one]
  rw[H]
  ring

theorem fractionalNormalizedPacket_memLp (g:LinePacket)(N p:ℝ)(hN:0<N)(hp:0<p):
    MemLp ((fractionalNormalizedPacket g N hN).toLp 2:ℝ→ℂ) (ENNReal.ofReal p):=
  ((fractionalNormalizedPacket g N hN).memLp (ENNReal.ofReal p) (by simpa [ENNReal.ofReal_eq_zero] using hp) volume).congr_norm
    (Lp.aestronglyMeasurable _) (by
      filter_upwards[SchwartzMap.coeFn_toLp (fractionalNormalizedPacket g N hN) (by norm_num:(2:ℝ≥0∞)≠0) volume] with x hx
      rw[hx])
end
end R532
