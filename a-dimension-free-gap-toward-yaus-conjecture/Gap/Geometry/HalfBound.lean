module

public import Gap.Core.Normalization
public import Gap.Geometry.GraphContractions

/-! # The unconditional half bound for all smooth positive pairs -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

/-- The half-endpoint bound of Section 2 for every dimension and every
smooth positive pair, via the actual closed weighted graph. -/
theorem regularHalfBound : RegularBound 0 := by
  intro n hn ρ A h f hf
  have hn0 : 0 < n := by omega
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  obtain ⟨p⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  let z := smoothRoundH2 (round n) (round_support n) f hf
  let V := weightedH2Value p
  let L := weightedH2L p A h.2.1.continuous
  let C := weightedCenteredValue p
  let μ := weighted ρ
  have hV : V z =ᵐ[μ] f := weightedH2Value_smooth_ae p hf
  have hL : L z =ᵐ[μ] Lop A f := weightedH2L_smooth_ae p h.2.1.continuous hf
  have hc : lpMean μ (V z) = ∫ x, f x ∂μ := lpMean_ae_eq _ _ hV
  have hC : ‖C z‖ ^ 2 = variance μ f := by
    rw [show C z = V z - lpMean μ (V z) • lpOne μ from weightedCenteredValue_apply p z]
    have hF : V z - lpMean μ (V z) • lpOne μ =ᵐ[μ] fun x => f x - lpMean μ (V z) := by
      filter_upwards [hV, Lp.coeFn_sub (V z) (lpMean μ (V z) • lpOne μ),
        Lp.coeFn_smul (lpMean μ (V z)) (lpOne μ), lpOne_ae μ] with x hx hy hw ho
      rw [hy, Pi.sub_apply, hx, hw, Pi.smul_apply, ho, smul_eq_mul, mul_one]
    rw [lp_norm_sq_eq_of_ae _ _ hF, variance, hc]
    simp only [Real.norm_eq_abs, sq_abs]
  have hE : ⟪L z,V z⟫_ℝ = energy μ A f := by
    have he : ⟪L z,V z⟫_ℝ = ∫ x, f x * Lop A f x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hV, hL] with x hx hy
      rw [hx,hy]
      rfl
    rw [he, ← mixedEnergy_eq_integral_Lop hn0 h hf hf]
    rfl
  have hbound := weighted_graph_half hn0 h p z
  change ‖C z‖ ^ 2 / 2 ≤ ⟪L z,V z⟫_ℝ at hbound
  rw [hC, hE] at hbound
  simpa only [add_zero, div_eq_mul_inv, one_mul, mul_comm] using hbound

end YauGap.Geometry
