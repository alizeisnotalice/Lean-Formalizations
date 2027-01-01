module

public import Gap.Geometry.CommonGradientLawM6
public import Gap.Geometry.CommonM6GradientLog

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1400000 in
/-- Convert the actual common W19 gradient budget to the exact normalized
stress energy and original logarithmic time measure of (M:6). -/
theorem common_m6_log_to_physical_gradient (X : CommonPhysicalSources hn p pair s ι)
    {c C T K : ℝ} (B : Transport.Range X c C T) :
    (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal
      ((movingPrimitiveEnergy A X.scale (Real.exp w) x+
        ⟪A x (gradS (X.scale (Real.exp w)) x),gradS (X.scale (Real.exp w)) x⟫_ℝ)/s)
      ∂X.law.restrict (centralBand c C s X.scale (Real.exp w))) ≤ ENNReal.ofReal (s*K) →
    commonScaleGradientBudget B ≤ ENNReal.ofReal K := by
  intro h
  let U t := centralBand c C s X.scale t
  let μ := volume.restrict (Iic (Real.log T))
  let K₀ := ENNReal.ofReal s⁻¹
  have hK₀ : K₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hS : ∀ᵐ x ∂X.law, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  rw [common_scale_gradient_budget_law,Components.time_map B.hT,
    Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map]
  have hSet : {w : ℝ | Real.exp w ≤ T} = Iic (Real.log T) :=
    Set.ext fun _ => (Real.le_log_iff_exp_le B.hT).symm
  rw [hSet]
  have hmul : K₀ * ENNReal.ofReal (s*K) = ENNReal.ofReal K := by
    dsimp only [K₀]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr B.hs.le),← mul_assoc,inv_mul_cancel₀ B.hs.ne',one_mul]
  refine le_trans ?_ ((mul_le_mul_right h K₀).trans_eq hmul)
  rw [← lintegral_const_mul' _ _ hK₀]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
  let t := Real.exp w
  change (∫⁻ x,ENNReal.ofReal (commonNormalizedScaleStressEnergy X t x) ∂X.law.restrict (U t)) ≤
    K₀*(∫⁻ x,ENNReal.ofReal ((movingPrimitiveEnergy A X.scale t x+
        ⟪A x (gradS (X.scale t) x),gradS (X.scale t) x⟫_ℝ)/s) ∂X.law.restrict (U t))
  rw [← lintegral_const_mul' _ _ hK₀]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (s := U t) hS] with x hx
  rw [show K₀ = ENNReal.ofReal s⁻¹ from rfl,← ENNReal.ofReal_mul (inv_nonneg.mpr B.hs.le)]
  apply ENNReal.ofReal_le_ofReal
  have hPi : 0 ≤ movingPrimitiveEnergy A X.scale t x := (pair.2.2.2 x hx).2.1.2.2.1 _
  dsimp only [commonNormalizedScaleStressEnergy]
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  have he : s⁻¹*(s⁻¹*⟪A x (gradS (X.scale t) x),gradS (X.scale t) x⟫_ℝ) =
      s⁻¹*(⟪A x (gradS (X.scale t) x),gradS (X.scale t) x⟫_ℝ/s) := by ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_add_of_nonneg_left hPi) B.hs.le)
    (inv_nonneg.mpr B.hs.le)

end YauGap.Geometry
