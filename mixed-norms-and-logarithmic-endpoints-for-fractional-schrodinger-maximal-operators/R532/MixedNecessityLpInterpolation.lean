module
public import R532.MixedNecessityBesselTransfer

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessity_Lp_from_two_top (g:GlideSchwartz){C:ℝ}(hC:0<C){p:ℝ≥0∞}(hp:2≤p)
    (h2:(eLpNorm g 2 volume).toReal≤C)(hInf:(eLpNorm g ⊤ volume).toReal≤C):
    (eLpNorm g p volume).toReal≤C:=by
  by_cases htop:p=⊤
  · simpa [htop] using hInf
  have hp0:p≠0:=(lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2) hp).ne'
  let P:=p.toReal
  have hP:2≤P:=by
    have H:=ENNReal.toReal_mono htop hp
    simpa [P] using H
  have hP0:0<P:=by linarith
  have h2real:(∫x,‖g x‖^(2:ℝ))^((2:ℝ)⁻¹)≤C:=by
    rw [toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) g.continuous.aestronglyMeasurable] at h2
    simpa only [ENNReal.toReal_ofNat] using h2
  have hI2:0≤(∫x,‖g x‖^(2:ℝ)):=by apply integral_nonneg;intro x;positivity
  have h2sq:(∫x,‖g x‖^(2:ℝ))≤C^(2:ℝ):=by
    have H:=Real.rpow_le_rpow (Real.rpow_nonneg hI2 _) h2real (by norm_num:0≤(2:ℝ))
    rw [←Real.rpow_mul hI2,inv_mul_cancel₀ (by norm_num : (2:ℝ)≠0),Real.rpow_one] at H
    exact H
  have hAe:∀ᵐ x∂(volume:Measure ℝ),‖g x‖≤C:=
    (ae_le_lpNorm_exponent_top (g.memLp ⊤ (by simp) volume)).mono (fun x h=>h.trans hInf)
  have hIntp:= (g.memLp p hp0 volume).integrable_norm_rpow hp0 htop
  have hInt2:= (g.memLp 2 (by norm_num) volume).integrable_norm_rpow (by norm_num) (by simp)
  have hInt2':Integrable (fun x=>‖g x‖^(2:ℝ)):=by simpa only [ENNReal.toReal_ofNat] using hInt2
  have hPow:(∫x,‖g x‖^P)≤C^P:=by
    calc
      _≤∫x,C^(P-2)*‖g x‖^(2:ℝ):=by
        apply integral_mono_ae hIntp (hInt2'.const_mul _)
        filter_upwards [hAe] with x hx
        have H:=Real.rpow_le_rpow (norm_nonneg (g x)) hx (by linarith : 0≤P-2)
        calc
          _=‖g x‖^(P-2)*‖g x‖^(2:ℝ):=by
            rw [←Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num)]
            congr 1
            ring
          _≤_:=mul_le_mul_of_nonneg_right H (by positivity)
      _=C^(P-2)*(∫x,‖g x‖^(2:ℝ)):=integral_const_mul _ _
      _≤C^(P-2)*C^(2:ℝ):=mul_le_mul_of_nonneg_left h2sq (by positivity)
      _=_:=by rw [←Real.rpow_add hC,sub_add_cancel]
  rw [toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal hp0 htop g.continuous.aestronglyMeasurable]
  change (∫x,‖g x‖^P)^P⁻¹≤C
  refine (Real.rpow_le_rpow (integral_nonneg (fun _=>by positivity)) hPow (by positivity)).trans_eq ?_
  rw [←Real.rpow_mul hC.le,mul_inv_cancel₀ hP0.ne',Real.rpow_one]

end
end R532
