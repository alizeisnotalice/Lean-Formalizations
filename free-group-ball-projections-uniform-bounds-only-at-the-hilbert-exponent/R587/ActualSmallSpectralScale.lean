module
public import R587.ActualSmallSpectralMass
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory intervalIntegral Set
lemma gppwD_le_four (θ:ℝ) : gppwD θ≤4 := by unfold gppwD; nlinarith
lemma gppwWeight_le_sq (θ:ℝ) : gppwWeight θ≤θ^2 := by
  unfold gppwWeight
  rw [div_le_iff₀ (gppwD_pos θ)]
  exact (Real.sin_sq_le_sq).trans (by nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr (gppwD_ge θ))])
lemma gppw_sin_lower_half {θ:ℝ} (h0:0≤θ) (hπ:θ≤Real.pi/2) : θ/2≤Real.sin θ := by
  have h:=Real.mul_le_sin h0 hπ
  have hpi : (1/2:ℝ)≤2/Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  exact (by nlinarith [mul_le_mul_of_nonneg_right hpi h0] : θ/2≤2/Real.pi*θ).trans h
lemma gppwWeight_lower_sq {θ:ℝ} (h0:0≤θ) (hπ:θ≤Real.pi/2):
    θ^2/16 ≤gppwWeight θ := by
  unfold gppwWeight
  rw [le_div_iff₀ (gppwD_pos θ)]
  have h:=gppw_sin_lower_half h0 hπ
  have hs:=sq_le_sq₀ (by positivity : 0≤θ/2) ((show 0≤θ/2 by positivity).trans h) |>.mpr h
  nlinarith [mul_le_mul_of_nonneg_left (gppwD_le_four θ) (show 0≤θ^2/16 by positivity)]


theorem radialAngleMass_cubic {a:ℝ}(ha:a∈Icc 0 (Real.pi/2)):
    a^3/(8*Real.pi)≤radialAngleMass a ∧ radialAngleMass a≤2*a^3/Real.pi:=by
  have h₁:(∫ x in (0:ℝ)..a,x^2/16)≤∫ x in (0:ℝ)..a,gppwWeight x:=by
    apply intervalIntegral.integral_mono_on ha.1
    · exact (by fun_prop : Continuous (fun x:ℝ=>x^2/16)).intervalIntegrable _ _
    · exact gppwWeight_cont.intervalIntegrable _ _
    · intro x hx
      exact gppwWeight_lower_sq hx.1 (hx.2.trans ha.2)
  have h₂:(∫ x in (0:ℝ)..a,gppwWeight x)≤∫ x in (0:ℝ)..a,x^2:=by
    apply intervalIntegral.integral_mono_on ha.1
    · exact gppwWeight_cont.intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun x:ℝ=>x^2)).intervalIntegrable _ _
    · intro x hx
      exact gppwWeight_le_sq x
  rw [intervalIntegral.integral_div,integral_pow] at h₁
  rw [integral_pow] at h₂
  norm_num at h₁ h₂
  unfold radialAngleMass
  rw [gppwWeightMass_exact]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    have hp:Real.pi≠0:=Real.pi_ne_zero
    field_simp [hp]
    linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    field_simp [Real.pi_ne_zero]
    linarith

theorem radialAngleMass_quantile_scale {k:ℕ}(hk:2≤k){a:ℝ}
    (ha:a∈Icc 0 (Real.pi/2))(hm:radialAngleMass a=1/(k:ℝ)):
    Real.pi/(2*(k:ℝ))≤a^3 ∧ a^3≤8*Real.pi/k:=by
  have hp:(0:ℝ)<k:=by exact_mod_cast (show 0<k by omega)
  obtain ⟨h₁,h₂⟩:=radialAngleMass_cubic ha
  rw [hm] at h₁ h₂
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    apply (le_div_iff₀ Real.pi_pos).mp at h₂
    field_simp [hp.ne'] at h₂
    nlinarith
  · exact (div_le_iff₀ (by positivity : 0<8*Real.pi)).mp h₁ |>.trans (by ring_nf; rfl)

end R587
