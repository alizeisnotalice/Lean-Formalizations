module

public import Gap.Angular.LocalQuadraticConvergence

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem volumeHOne_congr_ae {W W' : Amb n → ℝ} {D D' : Amb n → Amb n}
    (h : VolumeHOne W D) (hW : W =ᵐ[round n] W') (hD : D =ᵐ[round n] D') :
    VolumeHOne W' D' := by
  obtain ⟨hWlp,hDlp,f,hf,hM,hG⟩ := h
  refine ⟨(memLp_congr_ae hW).mp hWlp,(memLp_congr_ae hD).mp hDlp,f,hf,?_,?_⟩
  · exact hM.congr fun j ↦ integral_congr_ae (hW.mono fun x hx ↦ by simp only [hx])
  · exact hG.congr fun j ↦ integral_congr_ae (hD.mono fun x hx ↦ by simp only [hx])

theorem volumeHOne_mul_smooth {W : Amb n → ℝ} {D : Amb n → Amb n}
    (h : VolumeHOne W D) {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    VolumeHOne (W*η) (fun x ↦ η x • D x+W x • gradS η x) := by
  let μ := round n
  let E x := η x • D x+W x • gradS η x
  obtain ⟨hW,hD,f,hf,hM,hG⟩ := h
  obtain ⟨C₀,hC₀⟩ := norm_ae_bounded_round (round_support n) hη.continuous.continuousOn
  obtain ⟨C₁,hC₁⟩ := norm_ae_bounded_round (round_support n) (contDiff_gradS hη).continuous.continuousOn
  let C := max 0 (max C₀ C₁)
  have hC : 0 ≤ C := le_max_left _ _
  have h₀ : ∀ᵐ x ∂μ, ‖η x‖ ≤ C := hC₀.mono fun _ hx ↦ hx.trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₁ : ∀ᵐ x ∂μ, ‖gradS η x‖ ≤ C := hC₁.mono fun _ hx ↦ hx.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMul : MemLp (W*η) 2 μ := by
    refine ((hW.norm).const_mul C).mono' (hW.aestronglyMeasurable.mul hη.continuous.aestronglyMeasurable) ?_
    filter_upwards [h₀] with x hx
    rw [Pi.mul_apply,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hDL : MemLp (fun x ↦ η x • D x) 2 μ := by
    refine (hD.norm.const_mul C).mono' (hη.continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable) ?_
    filter_upwards [h₀] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hDR : MemLp (fun x ↦ W x • gradS η x) 2 μ := by
    refine (hW.norm.const_mul C).mono' (hW.aestronglyMeasurable.smul (contDiff_gradS hη).continuous.aestronglyMeasurable) ?_
    filter_upwards [h₁] with x hx
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hProd (j : ℕ) : ContDiff ℝ ∞ (f j*η) := (hf j).mul hη
  refine ⟨hMul,hDL.add hDR,(fun j ↦ f j*η),hProd,?_,?_⟩
  · have hUp := hM.const_mul (C^2)
    rw [mul_zero] at hUp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    rw [← integral_const_mul]
    have hF : MemLp (f j*η) 2 μ := memLp_roundSupport (round_support n) (hProd j).continuous
    have hF' : MemLp (f j) 2 μ := memLp_roundSupport (round_support n) (hf j).continuous
    apply integral_mono_ae (by exact ((hF.sub hMul).integrable_sq))
      (by exact ((hF'.sub hW).integrable_sq).const_mul _)
    filter_upwards [h₀] with x hx
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [Real.norm_eq_abs,sq_abs] at hsq
    change ((f j x)*(η x)-W x*η x)^2 ≤ C^2*(f j x-W x)^2
    rw [show ((f j x)*(η x)-W x*η x)^2 = (η x)^2*(f j x-W x)^2 by ring]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · have hUp := (hG.add hM).const_mul (2*C^2)
    simp only [zero_add,mul_zero] at hUp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    have hF : MemLp (f j) 2 μ := memLp_roundSupport (round_support n) (hf j).continuous
    have hF' : MemLp (gradS (f j)) 2 μ :=
      memLp_roundSupport (round_support n) (contDiff_gradS (hf j)).continuous
    have hGrad : MemLp (gradS (f j*η)) 2 μ :=
      memLp_roundSupport (round_support n) (contDiff_gradS (hProd j)).continuous
    have hR₀ : Integrable (fun x ↦ ‖gradS (f j) x-D x‖^2) μ := (hF'.sub hD).integrable_norm_pow (by norm_num)
    have hR₁ : Integrable (fun x ↦ (f j x-W x)^2) μ := (hF.sub hW).integrable_sq
    change (∫ x,‖gradS (f j*η) x-E x‖^2 ∂μ) ≤
      (2*C^2)*((∫ x,‖gradS (f j) x-D x‖^2 ∂μ)+(∫ x,(f j x-W x)^2 ∂μ))
    rw [← integral_add hR₀ hR₁,← integral_const_mul]
    apply integral_mono_ae ((hGrad.sub (hDL.add hDR)).integrable_norm_pow (by norm_num)) ((hR₀.add hR₁).const_mul _)
    filter_upwards [h₀,h₁] with x hx hy
    let a := gradS (f j) x-D x
    let d := gradS η x
    let r := f j x-W x
    have hEq : gradS (f j*η) x-E x = η x • a+r • d := by
      rw [gradS_product_apply (hf j) hη]
      unfold E a r d
      rw [smul_sub,sub_smul]
      abel
    change ‖gradS (f j*η) x-E x‖^2 ≤ (2*C^2)*(‖a‖^2+r^2)
    rw [hEq]
    have hN := sq_nonneg ‖η x • a-r • d‖
    have hK : ‖η x • a+r • d‖^2 ≤ 2*‖η x • a‖^2+2*‖r • d‖^2 := by
      rw [norm_add_sq_real]
      rw [norm_sub_sq_real] at hN
      linarith only [hN]
    have hA : ‖η x • a‖^2 ≤ C^2*‖a‖^2 := by
      rw [norm_smul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    have hB : ‖r • d‖^2 ≤ C^2*r^2 := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _)
    change _ ≤ (2*C^2)*(‖a‖^2+r^2)
    linarith only [hK,hA,hB]

end YauGap.Geometry
