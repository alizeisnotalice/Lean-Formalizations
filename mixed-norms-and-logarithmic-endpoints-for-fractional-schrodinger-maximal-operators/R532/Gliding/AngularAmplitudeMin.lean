module
public import R532.Gliding.AngularAmplitude
@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem glideAngularAmplitude_bound_of_min {s γ κ D U V x N:ℝ}(hs:0≤s)(hx:0<x)(hU:0<D)(hxU:D≤x)
    (hW:actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    actualLogWeight 0 γ κ N*|glideAngularAmplitude s γ κ U V x|≤2*D^(-s):=by
  unfold glideAngularAmplitude
  rw [abs_mul,abs_of_pos (glidePowerAmplitude_pos _ _ _ _),glidePowerAmplitude_eq]
  have hJ:D≤actualJapanese x:=hxU.trans ((le_abs_self _).trans (actualJapanese_abs_le _))
  have hJpow:actualJapanese x^(-s)≤D^(-s):=Real.rpow_le_rpow_of_nonpos hU hJ (by linarith)
  calc
    _=(actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x)*actualJapanese x^(-s)*|glideAngularCutoff U V x|:=by ring
    _≤2*D^(-s)*1:=mul_le_mul (mul_le_mul hW hJpow (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _) (by norm_num)) (glideAngularCutoff_bounds _ _ _) (abs_nonneg _) (by positivity)
    _=_:=mul_one _

theorem glideAngularAmplitude_deriv_bound_of_min {s γ κ D U V x N:ℝ}(hs:0≤s)(hx:0<x)(hU:0<D)(hxU:D≤x)
    (hW:actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    actualLogWeight 0 γ κ N*|deriv (glideAngularAmplitude s γ κ U V) x|≤
      (|s|+|γ|+|κ|+2*glideCutoffConstant)*(2*D^(-s))/x:=by
  let C:=|s|+|γ|+|κ|+2*glideCutoffConstant
  have hP:0<glidePowerAmplitude s γ κ x:=glidePowerAmplitude_pos _ _ _ _
  have hJ:D≤actualJapanese x:=hxU.trans ((le_abs_self _).trans (actualJapanese_abs_le _))
  have hB:actualLogWeight 0 γ κ N*glidePowerAmplitude s γ κ x≤2*D^(-s):=by
    rw [glidePowerAmplitude_eq]
    calc
      _=(actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x)*actualJapanese x^(-s):=by ring
      _≤_:=mul_le_mul hW (Real.rpow_le_rpow_of_nonpos hU hJ (by linarith)) (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _) (by norm_num)
  have h₁: x*|deriv (glidePowerAmplitude s γ κ) x*glideAngularCutoff U V x|≤
      (|s|+|γ|+|κ|)*glidePowerAmplitude s γ κ x:=by
    rw [abs_mul,← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hx.le (abs_nonneg _)) (glideAngularCutoff_bounds _ _ _)).trans (glidePowerAmplitude_deriv_bound hx s γ κ)
  have h₂:x*|glidePowerAmplitude s γ κ x*deriv (glideAngularCutoff U V) x|≤
      2*glideCutoffConstant*glidePowerAmplitude s γ κ x:=by
    rw [abs_mul,abs_of_pos hP,mul_left_comm,mul_comm (2*glideCutoffConstant)]
    exact mul_le_mul_of_nonneg_left (glideAngularCutoff_deriv_bound (U:=U) (V:=V) hx) hP.le
  have hD:x*|deriv (glideAngularAmplitude s γ κ U V) x|≤C*glidePowerAmplitude s γ κ x:=by
    rw [glideAngularAmplitude_derivative]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le).trans ?_
    rw [mul_add];unfold C;linarith only [h₁,h₂]
  have hC:0≤C:=by unfold C;linarith [abs_nonneg s,abs_nonneg γ,abs_nonneg κ,glideCutoffConstant_nonneg]
  apply (le_div_iff₀ hx).mpr
  calc
    _=actualLogWeight 0 γ κ N*(x*|deriv (glideAngularAmplitude s γ κ U V) x|):=by ring
    _≤actualLogWeight 0 γ κ N*(C*glidePowerAmplitude s γ κ x):=mul_le_mul_of_nonneg_left hD (actualLogWeight_pos _ _ _ _).le
    _=C*(actualLogWeight 0 γ κ N*glidePowerAmplitude s γ κ x):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hB hC

end
end R532
