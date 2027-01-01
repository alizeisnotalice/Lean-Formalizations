module

public import Gap.Angular.WeakChargePotential

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

/-- The same absolute potential bound holds for every physical L² charge. -/
theorem weak_charge_potential_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (hn₀ : 0 < n)
      (ρ : Amb n → ℝ) (A : Amb n → End n) (h : SmoothPair ρ A),
    letI := h.2.2.1.1
    ∀ (p : RoundDensityBounds ρ) (G : RoundL2 n),
      ‖roundH2Gradient (centeredRoundPoisson hn₀ (weakChargeLoad h G)).val‖ ≤
        C * ‖p.volumeToWeighted G‖ := by
  obtain ⟨C,hC,hBound⟩ := charge_potential_gradient_bound
  refine ⟨C,hC,?_⟩
  intro n hn hn₀ ρ A h
  letI := h.2.2.1.1
  intro p G
  let U (G : RoundL2 n) := (centeredRoundPoisson hn₀ (weakChargeLoad h G)).val
  let S : Set (RoundL2 n) := {g | ‖roundH2Gradient (U g)‖ ≤ C * ‖p.volumeToWeighted g‖}
  have hS : IsClosed S := isClosed_le
    (roundH2Gradient.continuous.comp (continuous_subtypeVal.comp
      ((centeredRoundPoisson hn₀).continuous.comp (weakChargeLoad_continuous h)))).norm
    (p.volumeToWeighted.continuous.norm.const_mul C)
  let L (φ : Limit.SmoothSphereTests n) := smoothRoundH2 (round n) (round_support n) φ.val φ.property
  have hDense : DenseRange (fun φ ↦ roundH2Value (L φ)) :=
    (denseRange_roundH2Value hn₀).comp (smoothRoundH2_denseRange (round_support n))
      roundH2Value.continuous
  change G ∈ S
  apply closure_minimal _ hS (hDense G)
  rintro _ ⟨φ,rfl⟩
  let g := φ.val
  let q := roundH2Value (L φ)
  have hg : ContDiff ℝ ∞ g := φ.property
  have hq : q =ᵐ[round n] g := (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
  obtain ⟨u,hu,hm,hD⟩ := angular_charge_potential hn₀ h hg
  have hD' (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      -lapS u x = (ρ*g) x - ∫ y, (ρ*g) y ∂round n := by
    rw [hD x hx,weighted_integral_eq_mul h]
    change -((∫ (y : Amb n), ρ y*g y ∂round n)-ρ x*g x) =
      ρ x*g x-(∫ (y : Amb n), ρ y*g y ∂round n)
    ring
  have hU : U q = smoothRoundH2 (round n) (round_support n) u hu :=
    centeredRoundPoisson_smooth hn₀ (weakCharge_representatives h hq).1 hu hm hD'
  have hU' : roundH2Gradient (U q) =ᵐ[round n] gradS u := by
    rw [hU]
    exact (memLp_roundSupport (round_support n) (contDiff_roundGrad hu).continuous).coeFn_toLp
  have hp : p.volumeToWeighted q =ᵐ[weighted ρ] g :=
    (p.volumeToWeighted_ae q).trans ((Measure.absolutelyContinuous_of_le_smul p.weighted_le) hq)
  have h1 := lp_norm_sq_eq_of_ae _ _ hU'
  have h2 : ‖p.volumeToWeighted q‖^2 = massSq (weighted ρ) g := by
    simpa only [massSq,Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ _ hp
  have he := hBound n hn ρ A h u g hu hg hm hD
  rw [← h1,← h2,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at he
  exact he

end YauGap.Geometry
