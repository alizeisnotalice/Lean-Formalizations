module

public import Gap.Angular.WeakCaccioppoli

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem round_weak_weighted_multiplier (hn : 0 < n) (h : SmoothPair ρ A)
    (u : RoundDomain n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    {s B C : ℝ} (hs : 0 < s) {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hB : ∀ᵐ x ∂round n, 0 ≤ φ (roundH2Value u x) ∧ φ (roundH2Value u x) ≤ B)
    (hP : ∀ᵐ x ∂round n, s*roundComposedWeakLaplacian u φ x ≤ C*ρ x) :
    let W x := φ (roundH2Value u x)
    let dW x := deriv φ (roundH2Value u x) • roundH2Gradient u x
    (∫ x, (η x)^2*‖dW x‖^2 ∂round n) ≤
      (2*C/s)*(∫ x, W x*(η x)^2 ∂weighted ρ) + 4*B^2*(∫ x, ‖gradS η x‖^2 ∂round n) := by
  let μ := round n
  let U := roundH2Value u
  let W x := φ (U x)
  let dW x := deriv φ (U x) • roundH2Gradient u x
  let P := roundComposedWeakLaplacian u φ
  let E x := ‖gradS η x‖^2
  have hM : AEStronglyMeasurable W μ := hφ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U)
  obtain ⟨Bw,_,hBw⟩ := exists_abs_bound_of_compact_support hφ.continuous hφC
  have hWb : ∀ᵐ x ∂μ, ‖W x‖ ≤ Bw := Eventually.of_forall fun x ↦ hBw (U x)
  have hφd := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨M₁,_,hM₁⟩ := exists_abs_bound_of_compact_support hφd.continuous hφC.deriv
  obtain ⟨M₂,_,hM₂⟩ :=
    exists_abs_bound_of_compact_support hφd.continuous_deriv_one hφC.deriv.deriv
  have hPi : Integrable P μ := by
    unfold P roundComposedWeakLaplacian
    refine Integrable.sub ?_ ?_
    · exact ((Lp.memLp (roundH2D n u)).integrable (by norm_num)).bdd_mul
        (hφd.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
        (Eventually.of_forall fun x ↦ hM₁ (U x))
    · exact ((Lp.memLp (roundH2Gradient u)).integrable_norm_pow (by norm_num)).bdd_mul
        (hφd.continuous_deriv_one.comp_aestronglyMeasurable (Lp.aestronglyMeasurable U))
        (Eventually.of_forall fun x ↦ hM₂ (U x))
  have hηc := hη.continuous.pow 2
  obtain ⟨Mf,hMf⟩ := norm_ae_bounded_round (round_support n) hηc.continuousOn
  have hA : Integrable (fun x ↦ P x*W x*(η x)^2) μ :=
    (hPi.mul_bdd hM hWb).mul_bdd hηc.aestronglyMeasurable hMf
  let hVol := isotropic_round_stress hn
  have hEi : Integrable E μ := hVol.integrable ((contDiff_gradS hη).continuous.norm.pow 2)
  have hEW : Integrable (fun x ↦ (W x)^2*E x) μ := hEi.bdd_mul (hM.pow _) (by
    filter_upwards [hWb] with x hx
    change ‖(W x)^2‖ ≤ Bw^2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hInt₀ : s*(∫ x,P x*W x*(η x)^2 ∂μ) ≤ C*(∫ x,W x*(η x)^2 ∂weighted ρ) := by
    rw [← integral_const_mul,weighted_integral_eq_mul h,← integral_const_mul]
    have hρM := hVol.integrable ((h.1.continuous.mul hηc).const_mul C)
    have hRi : Integrable (fun x ↦ C*(ρ x*(W x*(η x)^2))) μ := by
      apply (hρM.mul_bdd hM hWb).congr
      exact ae_of_all _ fun x ↦ by change (C*(ρ x*(η x)^2))*W x = _; ring
    apply integral_mono_ae (hA.const_mul s) hRi
    filter_upwards [hB,hP] with x hx hpx
    change s*(P x*W x*(η x)^2) ≤ C*(ρ x*(W x*(η x)^2))
    have he := mul_le_mul_of_nonneg_right hpx (mul_nonneg hx.1 (sq_nonneg (η x)))
    linarith only [he]
  have hInt₁ : (∫ x,(W x)^2*E x ∂μ) ≤ B^2*(∫ x,E x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hEW (hEi.const_mul _)
    filter_upwards [hB] with x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg _)
  have hA₀ := (le_div_iff₀ hs).mpr ((mul_comm _ s).trans_le hInt₀)
  change (∫ x, η x^2*‖dW x‖^2 ∂μ) ≤
    (2*C/s)*(∫ x,W x*η x^2 ∂weighted ρ)+4*B^2*(∫ x,E x ∂μ)
  refine (round_weak_caccioppoli hn u hφ hφC hη).trans ?_
  linarith only [hA₀,hInt₁,
    show 2 * ((C*(∫ x,W x*η x^2 ∂weighted ρ))/s) =
      (2*C/s)*(∫ x,W x*η x^2 ∂weighted ρ) by ring]

end YauGap.Geometry
