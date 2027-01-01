module

public import Gap.Geometry.TensorDivergence

/-! # The classical divergence identity for the corrected Hessian -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem round_open_pos (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    {U : Set (Amb n)} (hU : IsOpen U) (hUx : x ∈ U) :
    0 < round n U := by
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hm : Continuous (fun y : Amb n => r • y) := continuous_id.const_smul r
  have hOp : IsOpen ((fun y : Amb n => r • y) ⁻¹' U) := hU.preimage hm
  have hnorm : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hx, inv_mul_cancel₀ hr.ne']
  have hmem : r⁻¹ • x ∈ (fun y : Amb n => r • y) ⁻¹' U := by
    simpa only [mem_preimage, smul_inv_smul₀ hr.ne'] using hUx
  have hup : 0 < Harmonic.sphereVolume n ((fun y : Amb n => r • y) ⁻¹' U) :=
    Harmonic.sphereVolume_pos_of_mem_open hOp hnorm hmem
  rw [round_eq_map_sphereVolume, Measure.map_apply hm.measurable hU.measurableSet, smul_apply,
    smul_eq_mul]
  let : IsFiniteMeasure (Harmonic.sphereVolume n) := Harmonic.finite_sphereVolume n
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hup.ne'

private theorem tangent_hessS {Y : Amb n → ℝ} (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u : Amb n) : ⟪hessS Y x u, x⟫_ℝ = 0 :=
  proj_tangent hn hx _

private theorem corrected_tangent (hn : 0 < n) (h : SmoothPair ρ A) {s : ℝ}
    {f g : Amb n → ℝ} {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u : Amb n) :
    ⟪correctedTensor ρ A s f g x u, x⟫_ℝ = 0 := by
  have hA := (h.2.2.2 x hx).2.1
  change ⟪s • hessS f x u + (ρ x * g x) • (proj x u - A x u), x⟫_ℝ = _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    tangent_hessS hn hx, proj_tangent hn hx, hA.2.1 u x, hA.1, inner_zero_right]
  ring

private theorem corrected_symmetric (hn : 0 < n) (h : SmoothPair ρ A) {s : ℝ}
    {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u v : Amb n) :
    ⟪correctedTensor ρ A s f g x u, v⟫_ℝ = ⟪u, correctedTensor ρ A s f g x v⟫_ℝ := by
  change ⟪s • hessS f x u + (ρ x * g x) • complement A x u, v⟫_ℝ =
    ⟪u, s • hessS f x v + (ρ x * g x) • complement A x v⟫_ℝ
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, hessS_symmetric hn hx hf,
    complement_symmetric (h.2.2.2 x hx).2.1]

/-- Pointwise divergence of the corrected Hessian on the actual sphere. -/
theorem corrected_divergence (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hgSmooth : ContDiff ℝ ∞ g)
    (hg : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * g x = -s * lapS f x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor (correctedTensor ρ A s f g) x = s • gradS f x - ρ x • A x (gradS g x) := by
  let T := correctedTensor ρ A s f g
  let V := fun y => s • gradS f y - ρ y • A y (gradS g y)
  let W := fun y => divTensor T y - V y
  have hT : ContDiff ℝ ∞ T := by
    change ContDiff ℝ ∞ (fun y => s • hessS f y + (ρ y * g y) • (proj y - A y))
    exact ((contDiff_covD (contDiff_gradS hf)).const_smul s).add
      ((h.1.mul hgSmooth).smul (contDiff_proj.sub h.2.1))
  have hV : ContDiff ℝ ∞ V :=
    ((contDiff_gradS hf).const_smul s).sub (h.1.smul (h.2.1.clm_apply (contDiff_gradS hgSmooth)))
  have hW : ContDiff ℝ ∞ W := (contDiff_divTensor hT).sub hV
  have hWT (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : ⟪W y, y⟫_ℝ = 0 := by
    have hA := (h.2.2.2 y hy).2.1
    change ⟪divTensor T y - (s • gradS f y - ρ y • A y (gradS g y)), y⟫_ℝ = 0
    rw [inner_sub_left, inner_sub_left, divTensor_tangent hn T hy,
      real_inner_smul_left, real_inner_smul_left, hA.2.1 (gradS g y) y, hA.1, inner_zero_right]
    change 0 - (s * ⟪proj y (gradient f y), y⟫_ℝ - ρ y * 0) = _
    rw [proj_tangent hn hy]
    ring
  have hrTan (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : T y y = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hs := corrected_symmetric hn h (s := s) (g := g) hf hy y (T y y)
    change ⟪T y y, T y y⟫_ℝ = ⟪y, T y (T y y)⟫_ℝ at hs
    rw [hs, real_inner_comm (T y (T y y)) y]
    exact corrected_tangent hn h hy _
  have hIBP := divTensor_green hn hT hW hWT (fun y hy => corrected_tangent hn h hy)
    hrTan (fun y hy => corrected_symmetric hn h hf hy)
  have hw := corrected_divergence_weak hn h hf hgSmooth hg hW hWT
  have he : (∫ y, ⟪divTensor T y, W y⟫_ℝ ∂round n) =
      (∫ y, ⟪V y, W y⟫_ℝ ∂round n) := neg_injective (hIBP.symm.trans hw)
  have hR := isotropic_round_stress hn
  have hi : Integrable (fun y => ⟪divTensor T y, W y⟫_ℝ) (round n) :=
    hR.integrable ((contDiff_divTensor hT).continuous.inner hW.continuous)
  have hj : Integrable (fun y => ⟪V y, W y⟫_ℝ) (round n) :=
    hR.integrable (hV.continuous.inner hW.continuous)
  have hzero : (∫ y, ‖W y‖ ^ 2 ∂round n) = 0 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    change (∫ y, ⟪divTensor T y - V y, W y⟫_ℝ ∂round n) = 0
    simp only [inner_sub_left]
    rw [integral_sub hi hj, he, sub_self]
  have hwae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y => sq_nonneg ‖W y‖)
    (hR.integrable (hW.continuous.norm.pow 2))).mp hzero
  have hpoint : W x = 0 := by
    by_contra hne
    have hU : IsOpen {y | ‖W y‖ ^ 2 ≠ 0} :=
      (isClosed_singleton.preimage (hW.continuous.norm.pow 2)).isOpen_compl
    have hpos := round_open_pos hn hx hU (show ‖W x‖ ^ 2 ≠ 0 from pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
    exact hpos.ne' (ae_iff.mp hwae)
  exact sub_eq_zero.mp hpoint

end YauGap.Geometry
