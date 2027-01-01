module

public import Gap.Moving.WeakObstacleTestLimit
public import Gap.Moving.UniformJetMeasurable

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The exact cutoff Green identity underlying (W:17). The regulated
field and test may be genuine uniform first-jet limits. -/
theorem weak_obstacle_cutoff_energy_identity (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (u : RoundDomain n) (b M : ℝ)
    (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    {χ J : Amb n → ℝ} {dχ dJ : Amb n → Amb n}
    (hχ : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |χ x-f x| ≤ δ ∧ ‖dχ x-gradS f x‖ ≤ δ)
    (hJ : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |J x-f x| ≤ δ ∧ ‖dJ x-gradS f x‖ ≤ δ) :
    let τ := weighted ρ
    let D := obstacleWeightedGrad b p u
    let W := obstacleWeight b (weightedH2Value p u)
    let L := obstacleStressExpression b p pair u
    (∫ y, ⟪χ y • D y+W y • dχ y,A y (dJ y)⟫_ℝ ∂τ) =
      (∫ y, L y*(χ y*J y) ∂τ) - (∫ y, J y*⟪D y,A y (dχ y)⟫_ℝ ∂τ) +
        ∫ y, W y*⟪dχ y,A y (dJ y)⟫_ℝ ∂τ := by
  let τ := weighted ρ
  let D := obstacleWeightedGrad b p u
  let W := obstacleWeight b (weightedH2Value p u)
  let L := obstacleStressExpression b p pair u
  let Q₁ := fun y => χ y*⟪D y,A y (dJ y)⟫_ℝ
  let Q₂ := fun y => J y*⟪D y,A y (dχ y)⟫_ℝ
  let Q₃ := fun y => W y*⟪dχ y,A y (dJ y)⟫_ℝ
  have hτ := pair.2.2.1.2.1
  have hWi := obstacleWeight_integrable p pair u b M hu
  have hDi := obstacleWeightedGrad_integrable p pair u (b := b) hu
  have hLm := uniform_jet_aestronglyMeasurable hτ hJ
  have hCm := uniform_jet_aestronglyMeasurable hτ hχ
  obtain ⟨B,hB,hB₀⟩ := uniform_jet_bounded hχ
  obtain ⟨C,hC,hC₀⟩ := uniform_jet_bounded hJ
  obtain ⟨R,hR₀⟩ := norm_ae_bounded_round hτ pair.2.1.continuous.continuousOn
  let K := max 0 R
  have hK : 0 ≤ K := le_max_left _ _
  have hK₀ : ∀ᵐ x ∂τ, ‖A x‖ ≤ K := hR₀.mono fun _ hx => hx.trans (le_max_right _ _)
  have hb : 0 ≤ B := zero_le_one.trans hB.le
  have hc : 0 ≤ C := zero_le_one.trans hC.le
  have hAp {V : Amb n → Amb n} (hm : AEStronglyMeasurable V τ) :
      AEStronglyMeasurable (fun y => A y (V y)) τ :=
    (show Continuous (fun p : End n × Amb n => p.1 p.2) from continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (pair.2.1.continuous.aestronglyMeasurable.prodMk hm)
  have hVb (x : Amb n) (hx : ‖A x‖ ≤ K) {z : Amb n} {G : ℝ} (hz : ‖z‖ ≤ G) :
      ‖A x z‖ ≤ K*G := ((A x).le_opNorm _).trans (mul_le_mul hx hz (norm_nonneg _) hK)
  have h₁ : Integrable Q₁ τ := by
    refine (hDi.norm.const_mul (B*K*C)).mono'
      (hCm.1.mul (hDi.aestronglyMeasurable.inner (hAp hLm.2))) ?_
    filter_upwards [hτ,hK₀] with y hy hKy
    change ‖χ y*⟪D y,A y (dJ y)⟫_ℝ‖ ≤ (B*K*C)*‖D y‖
    rw [norm_mul,Real.norm_eq_abs]
    have h := (norm_inner_le_norm (𝕜 := ℝ) (D y) (A y (dJ y))).trans
      (mul_le_mul_of_nonneg_left (hVb y hKy (hC₀ y hy).2) (norm_nonneg _))
    exact (mul_le_mul (hB₀ y hy).1 h (norm_nonneg _) hb).trans_eq (by ring)
  have h₂ : Integrable Q₂ τ := by
    refine (hDi.norm.const_mul (C*K*B)).mono'
      (hLm.1.mul (hDi.aestronglyMeasurable.inner (hAp hCm.2))) ?_
    filter_upwards [hτ,hK₀] with y hy hKy
    change ‖J y*⟪D y,A y (dχ y)⟫_ℝ‖ ≤ (C*K*B)*‖D y‖
    rw [norm_mul,Real.norm_eq_abs]
    have h := (norm_inner_le_norm (𝕜 := ℝ) (D y) (A y (dχ y))).trans
      (mul_le_mul_of_nonneg_left (hVb y hKy (hB₀ y hy).2) (norm_nonneg _))
    exact (mul_le_mul (hC₀ y hy).1 h (norm_nonneg _) hc).trans_eq (by ring)
  have h₃ : Integrable Q₃ τ := by
    refine (hWi.norm.const_mul (B*K*C)).mono' (hWi.aestronglyMeasurable.mul (hCm.2.inner (hAp hLm.2))) ?_
    filter_upwards [hτ,hK₀] with y hy hKy
    change ‖W y*⟪dχ y,A y (dJ y)⟫_ℝ‖ ≤ (B*K*C)*‖W y‖
    rw [norm_mul]
    have h := (norm_inner_le_norm (𝕜 := ℝ) (dχ y) (A y (dJ y))).trans (mul_le_mul
      (hB₀ y hy).2 (hVb y hKy (hC₀ y hy).2) (norm_nonneg _) hb)
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have hGreen := weak_obstacle_first_green_approx hn p pair u b M hu
    (F := fun x => χ x*J x) (G := fun x => χ x • dJ x+J x • dχ x)
    (fun _ hδ => uniform_first_jet_approx_mul hχ hJ hδ)
  change (∫ y, ⟪D y,A y (χ y • dJ y+J y • dχ y)⟫_ℝ ∂τ) =
    ∫ y, L y*(χ y*J y) ∂τ at hGreen
  have hAe (y : Amb n) : ⟪D y,A y (χ y • dJ y+J y • dχ y)⟫_ℝ = Q₁ y+Q₂ y := by
    rw [map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simp_rw [hAe,integral_add h₁ h₂] at hGreen
  have hMain (y : Amb n) : ⟪χ y • D y+W y • dχ y,A y (dJ y)⟫_ℝ = Q₁ y+Q₃ y := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  change (∫ y, ⟪χ y • D y+W y • dχ y,A y (dJ y)⟫_ℝ ∂τ) =
    (∫ y, L y*(χ y*J y) ∂τ) - (∫ y, Q₂ y ∂τ)+(∫ y, Q₃ y ∂τ)
  simp_rw [hMain,integral_add h₁ h₃,← hGreen,add_sub_cancel_right]

end YauGap.Moving
