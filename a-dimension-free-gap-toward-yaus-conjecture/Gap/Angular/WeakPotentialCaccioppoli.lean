module

public import Gap.Angular.WeakPotentialTest

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- Local gradient estimate for a nonnegative weak potential of bounded
height on the value and gradient supports of the cutoff. -/
theorem weak_potential_caccioppoli {V H : Amb n → ℝ} {D : Amb n → Amb n}
    (hV : VolumeHOne V D) (hPos : ∀ᵐ x ∂round n, 0 ≤ V x)
    (hH : Integrable H (round n)) (hHpos : ∀ᵐ x ∂round n, 0 ≤ H x)
    (hApprox : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n → |V x-f x| ≤ δ ∧ ‖D x-gradS f x‖ ≤ δ)
    {S : Set (Amb n)}
    (hDist : ∀ {ψ : Amb n → ℝ}, ContDiff ℝ ∞ ψ → (∀ᵐ x ∂round n, 0 ≤ ψ x) →
      (∀ x ∉ S, ψ x = 0) → (∫ x, ⟪D x,gradS ψ x⟫_ℝ ∂round n) ≤
        ∫ x, H x*ψ x ∂round n)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) (hηS : ∀ x ∉ S, η x = 0)
    {N : ℝ} (hN : 0 ≤ N)
    (hVB : ∀ᵐ x ∂round n, (η x ≠ 0 ∨ gradS η x ≠ 0) → V x ≤ N) :
    (∫ x, (η x)^2*‖D x‖^2 ∂round n) ≤
      2*N*(∫ x, H x*(η x)^2 ∂round n)+4*N^2*(∫ x, ‖gradS η x‖^2 ∂round n) := by
  let μ := round n
  let L := η*η
  let J x := (η x)^2*‖D x‖^2
  let K x := L x • D x+V x • gradS L x
  let P x := ⟪D x,K x⟫_ℝ
  let G x := ‖gradS η x‖^2
  let F x := H x*(V x*L x)
  let B x := H x*L x
  have hL : ContDiff ℝ ∞ L := hη.mul hη
  have hLH (x : Amb n) : L x = (η x)^2 := (pow_two _).symm
  have hLD (x : Amb n) : gradS L x = (2*η x) • gradS η x := by
    rw [gradS_product_apply hη hη,two_mul,add_smul]
  have hT := volumeHOne_mul_smooth hV hL
  have hI : (∫ x,P x ∂μ) ≤ ∫ x,F x ∂μ := weak_potential_test_self_cutoff hV hPos hH hApprox
    (fun {_} hψ hz hs ↦ hDist hψ hz hs) hL (fun x hx ↦ by simp [L,hηS x hx])
    (ae_of_all μ (fun x ↦ by rw [hLH]; exact sq_nonneg _))
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hη.continuous.continuousOn
  have hηB : ∀ᵐ x ∂μ, ‖L x‖ ≤ |C|^2 := hC.mono fun x hx ↦ by
    exact (norm_mul _ _).trans_le (by
      rw [pow_two]
      exact mul_le_mul (hx.trans (le_abs_self _)) (hx.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
  have hJI : Integrable J μ := by
    have h := (hV.2.1.integrable_norm_pow (by norm_num : 2 ≠ 0)).bdd_mul hL.continuous.aestronglyMeasurable hηB
    simpa only [hLH] using h
  have hGI : Integrable G μ :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hη).continuous).integrable_norm_pow (by norm_num)
  have hBI : Integrable B μ := by
    simpa only [B,mul_comm] using hH.bdd_mul hL.continuous.aestronglyMeasurable hηB
  have hFI : Integrable F μ := by
    have hProduct : AEStronglyMeasurable (fun x ↦ V x*L x) μ :=
      hV.1.aestronglyMeasurable.mul hL.continuous.aestronglyMeasurable
    suffices hBound : ∀ᵐ x ∂μ, ‖V x*L x‖ ≤ N*|C|^2 by
      simpa only [F,mul_comm (H _) (_*_)] using hH.bdd_mul hProduct hBound
    filter_upwards [hVB,hPos,hηB] with x hx hp hb
    by_cases hz : η x = 0
    · rw [hLH,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,norm_zero]
      positivity
    · rw [norm_mul,Real.norm_of_nonneg hp]
      exact mul_le_mul (hx (Or.inl hz)) hb (norm_nonneg _) hN
  have hPI : Integrable P μ := by
    let V' := hV.2.1.toLp D
    let K' := hT.2.1.toLp K
    refine (L2.integrable_inner (𝕜 := ℝ) V' K').congr ?_
    filter_upwards [hV.2.1.coeFn_toLp,hT.2.1.coeFn_toLp] with x hx hy
    change ⟪V' x,K' x⟫_ℝ = ⟪D x,K x⟫_ℝ
    rw [show V' x = D x from hx,show K' x = K x from hy]
  have hF_le : (∫ x,F x ∂μ) ≤ N*(∫ x,B x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hFI (hBI.const_mul N)
    filter_upwards [hVB,hHpos] with x hx hp
    by_cases hz : η x = 0
    · simp [F,B,hLH,hz]
    · have hB := mul_le_mul_of_nonneg_right (hx (Or.inl hz)) (mul_nonneg hp (sq_nonneg (η x)))
      dsimp only [F,B,Pi.mul_apply]
      rw [hLH]
      linarith only [hB]
  have hP_le : (∫ x,(1/2)*J x ∂μ) ≤ ∫ x,P x+2*N^2*G x ∂μ := by
    apply integral_mono_ae (hJI.const_mul _) (hPI.add (hGI.const_mul _))
    filter_upwards [hVB,hPos] with x hx hp
    have hNorm := sq_nonneg ‖η x • D x+(2*V x) • gradS η x‖
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right] at hNorm
    have hGle : (V x)^2*G x ≤ N^2*G x := by
      by_cases hz : gradS η x = 0
      · simp [G,hz]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (hx (Or.inr hz)) 2) (sq_nonneg _)
    change (1/2)*J x ≤ P x+2*N^2*G x
    simp only [J,P,K,hLD,hLH,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,G]
    dsimp only [G] at hGle
    nlinarith only [hNorm,hGle]
  rw [integral_const_mul,integral_add hPI (hGI.const_mul _),integral_const_mul] at hP_le
  have hBE : (∫ x,H x*(η x)^2 ∂μ) = ∫ x,B x ∂μ :=
    integral_congr_ae (ae_of_all μ fun x ↦ by simp [B,hLH])
  rw [hBE]
  change (∫ x,J x ∂μ) ≤ 2*N*(∫ x,B x ∂μ)+4*N^2*(∫ x,G x ∂μ)
  linarith only [hP_le,hI,hF_le]

end YauGap.Geometry
