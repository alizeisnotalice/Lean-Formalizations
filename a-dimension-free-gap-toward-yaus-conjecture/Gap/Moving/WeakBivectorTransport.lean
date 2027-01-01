module

public import Gap.Moving.MovingBivector
public import Gap.Moving.WeakProjectedMovingScore

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped ContDiff TensorProduct RealInnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The true tangential-stress source of the heated weak quartic in the
fixed bivector realization. -/
def weakQuarticTangentialVector (p : RoundDensityBounds ρ) (A : Amb n → End n)
    (u : RoundDomain n) (b l : ℝ) (x : Amb n) : Amb n ⊗[ℝ] Amb n :=
  ∫ y, kernel n l x y • sphereBivector n y (A y (obstacleWeightedGrad b p u y)) ∂weighted ρ

set_option maxHeartbeats 900000 in
/-- The weak quartic's actual heat gradient splits into its tangential
gradient and complementary normal-score sources. -/
theorem stressHeatApply_quartic_bivector (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l)
    (u : RoundDomain n) (b M : ℝ) (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    (x : Amb n) :
    let W := obstacleWeight b (weightedH2Value p u)
    sphereBivector n x (gradS (fun z => stressHeatApply (weighted ρ) W l z) x) =
      weakQuarticTangentialVector p A u b l x+normalScoreVector n (weighted ρ) A W l x := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := h.2.2.1.1
  let K := kernel n l x
  let W := obstacleWeight b (weightedH2Value p u)
  let D := obstacleWeightedGrad b p u
  let g := gradS K
  let P := fun y => K y • sphereBivector n y (A y (D y))
  let N := fun y => W y • sphereBivector n y (complement A y (g y))
  have hWi := obstacleWeight_integrable p h u b M hu
  have hk := kernel_slice hn hl x
  have hNc : Continuous (fun y => sphereBivector n y (complement A y (g y))) :=
    sphereBivector_continuous continuous_id
      ((continuous_complement h.2.1.continuous).clm_apply (contDiff_gradS hk).continuous)
  obtain ⟨C₁,hC₁⟩ := norm_ae_bounded_round h.2.2.1.2.1 hNc.continuousOn
  have hNi : Integrable N τ := hWi.smul_bdd C₁ hNc.aestronglyMeasurable hC₁
  let G := roundH2Gradient u
  let Gw := weightedH2Gradient p u
  let a := fun y => 4*(max (weightedH2Value p u y-b) 0)^3
  have ha : AEStronglyMeasurable a τ := by
    dsimp only [a]
    fun_prop
  have haB : ∀ᵐ y ∂τ, ‖a y‖ ≤ 4*(max (M-b) 0)^3 := by
    filter_upwards [hu] with y hy
    have hnon : 0 ≤ a y := by dsimp only [a]; positivity
    rw [Real.norm_of_nonneg hnon]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub_right hy _) le_rfl) 3) (by norm_num)
  have hDi : Integrable D τ := by
    have hGw : Integrable Gw τ := (Lp.memLp Gw).integrable (by norm_num)
    apply (hGw.bdd_smul _ ha haB).congr
    filter_upwards [weightedH2Gradient_ae p u] with y hy
    change a y • Gw y = a y • G y
    rw [show Gw y = G y from hy]
  let T := fun y => (K y) • ((sphereBivectorCLM n y).comp (A y))
  have hT : Continuous T := hk.continuous.smul
    ((sphereBivectorCLM_continuous n).clm_comp h.2.1.continuous)
  obtain ⟨C₂,hC₂⟩ := norm_ae_bounded_round (F := Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n)
    h.2.2.1.2.1 hT.continuousOn
  have hPi : Integrable P τ := by
    have hTm : AEStronglyMeasurable (fun y => T y (D y)) τ :=
      (show Continuous (fun p : (Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n) × Amb n => p.1 p.2) from
        continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hT.aestronglyMeasurable.prodMk hDi.aestronglyMeasurable)
    refine (hDi.norm.const_mul C₂).mono' hTm ?_
    filter_upwards [hC₂] with y hy
    change ‖T y (D y)‖ ≤ C₂*‖D y‖
    exact ((T y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hPairing (a d : Amb n) (F : Amb n → Amb n ⊗[ℝ] Amb n) (hF : Integrable F τ) :
      ⟪∫ y, F y ∂τ, a ⊗ₜ[ℝ] d⟫ = ∫ y, ⟪F y,a ⊗ₜ[ℝ] d⟫ ∂τ := by
    simp_rw [real_inner_comm (a ⊗ₜ[ℝ] d) _]
    exact ((innerSL ℝ (a ⊗ₜ[ℝ] d)).integral_comp_comm hF).symm
  change sphereBivector n x (gradS (fun z => stressHeatApply τ W l z) x) =
    (∫ y, P y ∂τ)+(-(∫ y, N y ∂τ))
  apply tensor_eq_of_pairings
  intro a d
  rw [sphereBivector_pairing,inner_gradS_planeKilling,stressHeatApply_quartic_Killing hn p h hl u b M hu x a d,
    inner_add_left,inner_neg_left,hPairing _ _ _ hPi,hPairing _ _ _ hNi,← sub_eq_add_neg,mul_sub,
    ← integral_const_mul,← integral_const_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [h.2.2.1.2.2.2.1] with y hy
    change _ = ⟪K y • sphereBivector n y (A y (D y)),a ⊗ₜ[ℝ] d⟫
    rw [real_inner_smul_left _ (a ⊗ₜ[ℝ] d) (K y),sphereBivector_pairing,← hy.2.1,real_inner_comm (planeKilling a d y) (A y (D y))]
    dsimp only [K]
    ring
  · apply integral_congr_ae
    filter_upwards [h.2.2.1.2.2.2.1] with y hy
    change _ = ⟪W y • sphereBivector n y (complement A y (g y)),a ⊗ₜ[ℝ] d⟫
    rw [real_inner_smul_left _ (a ⊗ₜ[ℝ] d) (W y),sphereBivector_pairing,← complement_symmetric hy,
      real_inner_comm (planeKilling a d y) (complement A y (g y))]
    dsimp only [W]
    ring

end YauGap.Moving
