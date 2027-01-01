module

public import Gap.Geometry.TensorLengthLieTrace
public import Gap.Geometry.LocalTensorPrimitives
public import Gap.Selection.RotationTensorDualHeat

/-! # The localized curvature charge in the actual rank-two volume dual -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Heat YauGap.Moving YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def localCurvatureCoefficient (A : Amb n → End n) (x : Amb n) : End n :=
  (n : ℝ)⁻¹ • (((n : ℝ)+1) • complement A x - proj x)

theorem localCurvatureCoefficient_smooth (h : SmoothPair ρ A) :
    ContDiff ℝ ∞ (localCurvatureCoefficient A) := by
  have hB : ContDiff ℝ ∞ (complement A) := contDiff_proj.sub h.2.1
  exact ((hB.const_smul ((n : ℝ)+1)).sub contDiff_proj).const_smul (n : ℝ)⁻¹

theorem curvatureCharge_source_eq (hn : 0 < n) (h : SmoothPair ρ A) (g : Amb n → ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    tensorCurvatureSource (normalChargeTensor ρ A g) x =
      (ρ x*g x) • localCurvatureCoefficient A x := by
  have hP := normalChargeTensor_trace hn h g hx
  unfold tensorCurvatureSource localCurvatureCoefficient
  rw [hP]
  change (n : ℝ)⁻¹ • (((n : ℝ)+1) • ((ρ x*g x) • complement A x) - (ρ x*g x) • proj x) =
    (ρ x*g x) • ((n : ℝ)⁻¹ • (((n : ℝ)+1) • complement A x-proj x))
  module

theorem localCurvatureCoefficient_norm_le (hn : 2 ≤ n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖tensorCoordinates (localCurvatureCoefficient A x)‖ ≤ 3 := by
  have hn₀ : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  let J := (tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n)
  have hB : ‖J (complement A x)‖ ≤ 1 := by
    have h := complement_hsSq_le_one hn₀ hx (h.2.2.2 x hx).2.1
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
      change hsSq (complement A x) ≤ 1^2
      simpa only [one_pow] using h)
  have hP : ‖J (proj x)‖ ≤ (n : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) hnR.le).mp
    change hsSq (proj x) ≤ (n : ℝ)^2
    rw [hsSq_proj_eq hn₀ hx]
    nlinarith only [hnr,mul_nonneg (sub_nonneg.mpr hnr) (show 0 ≤ (n : ℝ)+1 by positivity)]
  unfold localCurvatureCoefficient
  rw [map_smul,map_sub,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnR.le)]
  rw [mul_comm ((n : ℝ)⁻¹),← div_eq_mul_inv,div_le_iff₀ hnR]
  calc
    _ ≤ ‖((n : ℝ)+1) • J (complement A x)‖ + ‖J (proj x)‖ := norm_sub_le _ _
    _ = ((n : ℝ)+1)*‖J (complement A x)‖ + ‖J (proj x)‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
    _ ≤ ((n : ℝ)+1)*1+(n : ℝ) := add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) hP
    _ ≤ 3*(n : ℝ) := by linarith only [hnr]

set_option maxHeartbeats 720000 in
/-- The trace-free curvature source of (M.17) has the same short-scale
gain as the localized scalar charge, with an absolute norm factor. -/
theorem local_curvature_source_dual (hn : 2 ≤ n) (pair : SmoothPair ρ A)
    {W g : Amb n → ℝ} {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W)
    (hg : Measurable g) (hW₀ : ∀ᵐ x ∂(weighted ρ).restrict B, 0 ≤ W x)
    (hgB : ∀ᵐ x ∂weighted ρ, x ∉ B → g x = 0)
    (hg0 : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → g x = 0)
    (hBudget : Integrable (fun x => g x^2/W x) (weighted ρ))
    (hMass : Integrable W ((weighted ρ).restrict B))
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂centralDensityLaw (weighted ρ) W B) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
    TensorDualBound (h*t) (tensorCurvatureSource (normalChargeTensor ρ A g))
      (3*Real.sqrt (C*D*s*h^(49/100 : ℝ)*(∫ x, g x^2/W x ∂weighted ρ))) := by
  let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
  let M := C*D*s*h^(49/100 : ℝ)
  let I := ∫ x, g x^2/W x ∂weighted ρ
  let σ := centralDensityLaw (weighted ρ) W B
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  have hn₀ : 0 < n := by omega
  have hM : 0 ≤ M := by unfold M C; positivity
  have hI : 0 ≤ I := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_iff' hB |>.mp hW₀,hgB] with x hx hgz
    by_cases hb : x ∈ B
    · exact div_nonneg (sq_nonneg _) (hx hb)
    · rw [hgz hb,zero_pow (by norm_num : (2 : ℕ) ≠ 0),zero_div]
      exact le_rfl
  let : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hMass.2
  have hSupport : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae pair.2.2.1.2.1)
  change TensorDualBound (h*t) (tensorCurvatureSource (normalChargeTensor ρ A g)) (3*Real.sqrt (M*I))
  intro V hV
  let j : Amb n → ℝ := fun x => ⟪J (localCurvatureCoefficient A x),J (V x)⟫_ℝ
  have hJ : ContDiff ℝ ∞ J := J.contDiff
  have hj : ContDiff ℝ ∞ j := (hJ.comp (localCurvatureCoefficient_smooth pair)).inner ℝ (hJ.comp hV)
  have hPair : roundTensorPair n (tensorCurvatureSource (normalChargeTensor ρ A g)) V =
      ∫ x, ρ x*g x*j x ∂round n := by
    unfold roundTensorPair
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [curvatureCharge_source_eq hn₀ pair g hx,map_smul,real_inner_smul_left]
    rfl
  have hJBound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : j x^2 ≤ 9*hsSq (V x) := by
    have hu := abs_real_inner_le_norm (J (localCurvatureCoefficient A x)) (J (V x))
    have hN : ‖J (localCurvatureCoefficient A x)‖ ≤ 3 := localCurvatureCoefficient_norm_le hn pair hx
    have h := hu.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
    change |j x| ≤ 3*‖J (V x)‖ at h
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,show (3 : ℝ)^2=9 by norm_num] at hh
    exact hh
  have hTrace : (∫ x, hsSq (V x) ∂σ) ≤ M*(tensorRoundH1 (h*t) V)^2 :=
    common_restricted_tensor_trace_lie hn₀ hSupport hV hD hs ht hh hh₁ hDensity
  have hJI : Integrable (fun x => j x^2) σ :=
    (memLp_roundSupport hSupport (hj.continuous.pow 2)).integrable (by norm_num)
  have hVI : Integrable (fun x => hsSq (V x)) σ :=
    (memLp_roundSupport hSupport ((hJ.continuous.comp hV.continuous).norm.pow 2)).integrable (by norm_num)
  have hOne := integral_mono_ae hJI (hVI.const_mul 9) (hSupport.mono hJBound)
  rw [integral_const_mul] at hOne
  have hSq := localized_scalar_charge_cauchy pair hB hW hg hW₀ hgB hg0 hBudget hj hMass
  rw [← hPair] at hSq
  have hFin := hSq.trans (mul_le_mul_of_nonneg_left
    (hOne.trans (mul_le_mul_of_nonneg_left hTrace (by norm_num))) hI)
  change (roundTensorPair n (tensorCurvatureSource (normalChargeTensor ρ A g)) V)^2 ≤
    I*(9*(M*(tensorRoundH1 (h*t) V)^2)) at hFin
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) (tensorRoundH1_nonneg _ _))).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hM hI)]
  exact hFin.trans_eq (by ring)

end YauGap.Geometry
