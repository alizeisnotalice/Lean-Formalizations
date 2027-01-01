module

public import Gap.Moving.WeakKillingTransport
public import Gap.Moving.WeakCutoffKillingLimit
public import Gap.Moving.UniformJetMeasurable
public import Gap.Moving.WeakBivectorTransport

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace TensorProduct
open scoped Topology InnerProductSpace RealInnerProductSpace TensorProduct ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Recovery YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Transport any first-order Killing identity through the real heat. -/
theorem stressHeatApply_weak_Killing (hn : 0 < n) (pair : SmoothPair ρ A)
    {F : Amb n → ℝ} {D : Amb n → Amb n} (hF : Integrable F (weighted ρ))
    {l : ℝ} (hl : 0 < l) (x a d : Amb n)
    (hWeak : ∀ {k : Amb n → ℝ}, ContDiff ℝ ∞ k →
      (∫ y, F y * fderiv ℝ k y (A y (planeKilling a d y)) ∂weighted ρ) =
        -(∫ y, k y*⟪D y,A y (planeKilling a d y)⟫_ℝ ∂weighted ρ)) :
    let K := kernel n l x
    let S := planeKilling a d
    fderiv ℝ (fun z => stressHeatApply (weighted ρ) F l z) x (S x) =
      (∫ y, K y * ⟪D y,A y (S y)⟫_ℝ ∂weighted ρ) -
        ∫ y, F y * ⟪gradS K y,complement A y (S y)⟫_ℝ ∂weighted ρ := by
  let K := kernel n l x
  let S := planeKilling a d
  let τ := weighted ρ
  have hK : ContDiff ℝ ∞ K := kernel_slice hn hl x
  have hA : Continuous (fun y => fderiv ℝ K y (A y (S y))) :=
    (hK.continuous_fderiv (by simp)).clm_apply (pair.2.1.continuous.clm_apply S.continuous)
  have hB : Continuous (fun y => fderiv ℝ K y (complement A y (S y))) :=
    (hK.continuous_fderiv (by simp)).clm_apply
      ((continuous_complement pair.2.1.continuous).clm_apply S.continuous)
  obtain ⟨C₁,hC₁⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hA.continuousOn
  obtain ⟨C₂,hC₂⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hB.continuousOn
  have hAi := hF.mul_bdd hA.aestronglyMeasurable hC₁
  have hBi := hF.mul_bdd hB.aestronglyMeasurable hC₂
  have hsplit : (∫ y, F y * fderiv ℝ K y (S y) ∂τ) =
      (∫ y, F y * fderiv ℝ K y (A y (S y)) ∂τ) +
      ∫ y, F y * fderiv ℝ K y (complement A y (S y)) ∂τ := by
    rw [← integral_add hAi hBi]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      have hsum : A y (S y) + complement A y (S y) = S y := by
        have htang : ⟪y,S y⟫_ℝ = 0 := (real_inner_comm _ _).trans (planeKilling_tangent a d y)
        have hp : proj y (S y) = S y := by rw [proj_apply,htang,zero_smul,smul_zero,sub_zero]
        change A y (S y) + (proj y (S y) - A y (S y)) = S y
        rw [hp,add_sub_cancel]
      change F y * fderiv ℝ K y (S y) =
        F y * fderiv ℝ K y (A y (S y)) + F y * fderiv ℝ K y (complement A y (S y))
      rw [← mul_add, ← map_add, hsum]
  have hNB : (∫ y, F y * fderiv ℝ K y (complement A y (S y)) ∂τ) =
      ∫ y, F y * ⟪gradS K y,complement A y (S y)⟫_ℝ ∂τ := by
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
    have hB0 : complement A y y = 0 := by
      change proj y y - A y y = 0
      rw [proj_apply_radial_zero hn hy,hAy.1,sub_zero]
    have htang : ⟪y,complement A y (S y)⟫_ℝ = 0 := by
      rw [← complement_symmetric hAy,hB0,inner_zero_left]
    change F y * fderiv ℝ K y (complement A y (S y)) = _
    have he : fderiv ℝ K y (complement A y (S y)) =
        ⟪gradS K y,complement A y (S y)⟫_ℝ :=
      (inner_gradS_tangent htang).symm.trans (real_inner_comm _ _)
    rw [he]
  change fderiv ℝ (fun z => stressHeatApply τ F l z) x (S x) = _
  rw [stressHeatApply_fderiv_Killing hn pair hl hF x a d]
  change -(∫ y, F y * fderiv ℝ K y (S y) ∂τ) = _
  rw [hsplit,hNB]
  have hGreen := hWeak (k := K) hK
  change (∫ y, F y * fderiv ℝ K y (A y (S y)) ∂τ) = _ at hGreen
  rw [hGreen]
  ring

/-- The vector Killing decomposition for the actual heat of a weak source. -/
theorem stressHeatApply_weak_bivector (hn : 0 < n) (h : SmoothPair ρ A)
    {F : Amb n → ℝ} {D : Amb n → Amb n} (hWi : Integrable F (weighted ρ)) (hDi : Integrable D (weighted ρ))
    {l : ℝ} (hl : 0 < l) (x : Amb n)
    (hWeak : ∀ (a d : Amb n) {k : Amb n → ℝ}, ContDiff ℝ ∞ k →
      (∫ y, F y * fderiv ℝ k y (A y (planeKilling a d y)) ∂weighted ρ) =
        -(∫ y, k y*⟪D y,A y (planeKilling a d y)⟫_ℝ ∂weighted ρ)) :
    let τ := weighted ρ
    sphereBivector n x (gradS (stressHeatApply τ F l) x) =
      (∫ y, kernel n l x y • sphereBivector n y (A y (D y)) ∂τ)+normalScoreVector n τ A F l x := by
  let τ := weighted ρ
  let K := kernel n l x
  let g := gradS K
  let P := fun y => K y • sphereBivector n y (A y (D y))
  let N := fun y => F y • sphereBivector n y (complement A y (g y))
  have hk := kernel_slice hn hl x
  have hNc : Continuous (fun y => sphereBivector n y (complement A y (g y))) :=
    sphereBivector_continuous continuous_id
      ((continuous_complement h.2.1.continuous).clm_apply (contDiff_gradS hk).continuous)
  obtain ⟨C₁,hC₁⟩ := norm_ae_bounded_round h.2.2.1.2.1 hNc.continuousOn
  have hNi : Integrable N τ := hWi.smul_bdd C₁ hNc.aestronglyMeasurable hC₁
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
  change sphereBivector n x (gradS (fun z => stressHeatApply τ F l z) x) =
    (∫ y, P y ∂τ)+(-(∫ y, N y ∂τ))
  apply tensor_eq_of_pairings
  intro a d
  rw [sphereBivector_pairing,inner_gradS_planeKilling,stressHeatApply_weak_Killing hn h hWi hl x a d (hWeak a d),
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
    change _ = ⟪F y • sphereBivector n y (complement A y (g y)),a ⊗ₜ[ℝ] d⟫
    rw [real_inner_smul_left _ (a ⊗ₜ[ℝ] d) (F y),sphereBivector_pairing,← complement_symmetric hy,
      real_inner_comm (planeKilling a d y) (complement A y (g y))]
    ring

end YauGap.Moving
