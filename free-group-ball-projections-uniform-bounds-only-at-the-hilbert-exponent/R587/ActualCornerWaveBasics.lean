module
public import R587.ActualCornerSpectralSupport
public import R587.ActualCircleVarianceBounds
@[expose] public section
noncomputable section
namespace R587
open Complex

theorem blaschkeWave_sub_formula {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){z w:ℂ}(hz:‖z‖=1)(hw:‖w‖=1):
    blaschkeWave δ z-blaschkeWave δ w=
      (-(δ:ℂ))*(2-(δ:ℂ))*(z-w)/((1-(1-(δ:ℂ))*z)*(1-(1-(δ:ℂ))*w)):=by
  unfold blaschkeWave
  rw [div_sub_div _ _ (blaschke_den_ne hδ hδ1 hz) (blaschke_den_ne hδ hδ1 hw)]
  congr 1
  ring

theorem blaschkeWave_sub_far {δ d:ℝ}(hδ:0<δ)(hδ1:δ≤1/2)(hd:0<d)
    {z w:ℂ}(hz:‖z‖=1)(hw:‖w‖=1)(hzD:d≤‖1-z‖)(hwD:d≤‖1-w‖):
    ‖blaschkeWave δ z-blaschkeWave δ w‖≤8*δ*‖z-w‖/d^2:=by
  rw [blaschkeWave_sub_formula hδ (by linarith) hz hw,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,
    ←Complex.ofReal_ofNat,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤2-δ),norm_mul]
  have hZ:0<‖1-(1-(δ:ℂ))*z‖:=norm_pos_iff.mpr (blaschke_den_ne hδ (by linarith) hz)
  have hW:0<‖1-(1-(δ:ℂ))*w‖:=norm_pos_iff.mpr (blaschke_den_ne hδ (by linarith) hw)
  have hzLower: d/2≤‖1-(1-(δ:ℂ))*z‖:=(div_le_div_of_nonneg_right hzD (by norm_num)).trans (blaschke_den_chord hδ1 hz)
  have hwLower: d/2≤‖1-(1-(δ:ℂ))*w‖:=(div_le_div_of_nonneg_right hwD (by norm_num)).trans (blaschke_den_chord hδ1 hw)
  apply (div_le_div_iff₀ (mul_pos hZ hW) (sq_pos_of_pos hd)).mpr
  have hDen:=mul_le_mul hzLower hwLower (by positivity:0≤d/2) (norm_nonneg (1-(1-(δ:ℂ))*z))
  nlinarith [mul_nonneg (sq_nonneg d) (mul_nonneg (sq_nonneg δ) (norm_nonneg (z-w))),
    mul_nonneg (mul_nonneg hδ.le (norm_nonneg (z-w))) (sub_nonneg.mpr hDen)]

theorem cornerPhase_diff_norm (u θ:ℝ):
    ‖toeplitzPhase (u+θ)-toeplitzPhase (u-θ)‖=2*|Real.sin θ|:=by
  rw [show u-θ=u+(-θ) by ring,←toeplitzPhase_mul_add,←toeplitzPhase_mul_add,←mul_sub,norm_mul,toeplitzPhase_norm,one_mul]
  have H:toeplitzPhase θ-toeplitzPhase (-θ)=(2*Real.sin θ:ℝ)•Complex.I:=by
    apply Complex.ext <;> simp [toeplitzPhase,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.real_smul,Real.sin_neg,Real.cos_neg] <;> try rw [←Complex.ofReal_sin,Complex.ofReal_re] <;> ring
  rw [H,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),Complex.norm_I,mul_one]

theorem cornerDensityDen_lower {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1/3)(θ:ℝ):
    (2/3:ℝ)^2≤cornerDensityDen σ θ:=by
  have H:1-σ≤‖1-(σ:ℂ)*toeplitzPhase (2*θ)‖:=by
    have h:=norm_sub_norm_le (1:ℂ) ((σ:ℂ)*toeplitzPhase (2*θ))
    simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ,toeplitzPhase_norm,mul_one] at h
    linarith
  unfold cornerDensityDen
  exact pow_le_pow_left₀ (by norm_num) (show (2:ℝ)/3≤‖1-(σ:ℂ)*toeplitzPhase (2*θ)‖ by linarith) 2

theorem cornerDensity_upper {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1/3)(θ:ℝ):
    cornerDensity σ θ≤2:=by
  have hD:=cornerDensityDen_lower hσ hσ1 θ
  have hd:0<cornerDensityDen σ θ:=by linarith
  unfold cornerDensity
  apply (div_le_iff₀ hd).mpr
  have hS:Real.sin θ^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.cos θ)]
  have hC:2*(1+σ)/Real.pi≤8/9:=by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_three]
  calc
    _≤2*(1+σ)/Real.pi*1:=mul_le_mul_of_nonneg_left hS (by positivity)
    _≤2*cornerDensityDen σ θ:=by linarith

theorem cornerDensity_central_lower {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1/3){θ:ℝ}(hS:1/2≤Real.sin θ):
    1/32≤cornerDensity σ θ:=by
  have hD:cornerDensityDen σ θ≤(4/3:ℝ)^2:=by
    unfold cornerDensityDen
    have h:=norm_sub_le (1:ℂ) ((σ:ℂ)*toeplitzPhase (2*θ))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hσ,toeplitzPhase_norm,mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hd:=cornerDensityDen_pos hσ (by linarith) θ
  unfold cornerDensity
  apply (le_div_iff₀ hd).mpr
  have hSin: (1/4:ℝ)≤Real.sin θ^2:=by nlinarith
  have hC:(1/2:ℝ)≤2*(1+σ)/Real.pi:=by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_four]
  have H:=mul_le_mul hC hSin (by norm_num:0≤(1/4:ℝ)) (by positivity:0≤2*(1+σ)/Real.pi)
  linarith

end R587
