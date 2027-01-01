module

public import Gap.Selection.RotationTensorLocalizedJetTest
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

local notation "tc" => Geometry.tensorCoordinates

private theorem tensorCoords_continuous (V : Amb n → End n) (hV : Continuous V) :
    Continuous (fun x => tc (V x)) :=
  Geometry.tensorCoordinates.toContinuousLinearMap.continuous.comp hV

def tensorScaledCutJet (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → End n) (x : Amb n) :
    WithLp 2 (TensorCoordinates n × TensorLieJet n) :=
  WithLp.toLp 2 ((Real.sqrt t⁻¹*χ x) • tc (U x),χ x • rotationTensorJet U x)

def tensorCutEnergy (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → End n) : ℝ :=
  ∫ x,‖tensorScaledCutJet t χ U x‖^2 ∂round n

theorem tensorScaledCutJet_continuous (t : ℝ) {χ : Amb n → ℝ} (hχ : Continuous χ)
    {U : Amb n → End n} (hU : ContDiff ℝ ∞ U) :
    Continuous (tensorScaledCutJet t χ U) := by
  apply (WithLp.prod_continuous_toLp 2 (TensorCoordinates n) (TensorLieJet n)).comp
  exact ((hχ.const_mul _).smul (tensorCoords_continuous _ hU.continuous)).prodMk (hχ.smul (rotationTensorJet_continuous hU))

theorem tensorScaledCutJet_inner {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U V : Amb n → End n) (x : Amb n) :
    ⟪tensorScaledCutJet t χ U x,tensorScaledCutJet t χ V x⟫_ℝ =
      (χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ + t⁻¹*((χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) := by
  rw [WithLp.prod_inner_apply]
  change ⟪(Real.sqrt t⁻¹*χ x) • tc (U x),(Real.sqrt t⁻¹*χ x) • tc (V x)⟫_ℝ +
    ⟪χ x • rotationTensorJet U x,χ x • rotationTensorJet V x⟫_ℝ = _
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [show (Real.sqrt t⁻¹*χ x)*(Real.sqrt t⁻¹*χ x*⟪tc (U x),tc (V x)⟫_ℝ) =
    (Real.sqrt t⁻¹)^2*((χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) by ring,Real.sq_sqrt (inv_nonneg.mpr ht)]
  ring

theorem tensorScaledCutJet_normSq {t : ℝ} (ht : 0 ≤ t) (χ : Amb n → ℝ)
    (U : Amb n → End n) (x : Amb n) :
    ‖tensorScaledCutJet t χ U x‖^2 =
      (χ x)^2*(‖rotationTensorJet U x‖^2 + t⁻¹*‖tc (U x)‖^2) := by
  have h := tensorScaledCutJet_inner ht χ U U x
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h]
  ring

theorem tensorJetTest_pair_cutJet (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U V : Amb n → End n}
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    roundTensorPair n (tensorJetTest t χ U) V =
      ∫ x,⟪tensorScaledCutJet t χ U x,tensorScaledCutJet t χ V x⟫_ℝ ∂round n := by
  have h₁ : Integrable (fun x => (χ x)^2*⟪rotationTensorJet U x,rotationTensorJet V x⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul
      ((rotationTensorJet_continuous hU).inner (rotationTensorJet_continuous hV)))
  have h₂ : Integrable (fun x => (χ x)^2*⟪tc (U x),tc (V x)⟫_ℝ) (round n) :=
    (Smoothing.round_param n).integrable ((hχ.continuous.pow 2).mul ((tensorCoords_continuous _ hU.continuous).inner (tensorCoords_continuous _ hV.continuous)))
  rw [tensorJetTest_pair hn t hχ hU hV]
  simp_rw [tensorScaledCutJet_inner ht]
  rw [integral_add h₁ (h₂.const_mul t⁻¹),integral_const_mul]

theorem tensorCutEnergy_nonneg (t : ℝ) (χ : Amb n → ℝ) (U : Amb n → End n) :
    0 ≤ tensorCutEnergy t χ U := integral_nonneg fun _ => sq_nonneg _

theorem tensorJetTest_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ) {U : Amb n → End n} (hU : ContDiff ℝ ∞ U)
    (hB : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) :
    TensorDualBound t (tensorJetTest t χ U) (Real.sqrt (tensorCutEnergy t χ U)) := by
  intro V hV
  have hu := (Smoothing.round_param n).integrable ((tensorScaledCutJet_continuous t hχ.continuous hU).norm.pow 2)
  have hv := (Smoothing.round_param n).integrable ((tensorScaledCutJet_continuous t hχ.continuous hV).norm.pow 2)
  have hI : Integrable (fun x => ‖rotationTensorJet V x‖^2+t⁻¹*‖tc (V x)‖^2) (round n) :=
    ((Smoothing.round_param n).integrable ((rotationTensorJet_continuous hV).norm.pow 2)).add
      (((Smoothing.round_param n).integrable ((tensorCoords_continuous _ hV.continuous).norm.pow 2)).const_mul t⁻¹)
  have hVjet : (∫ x,‖tensorScaledCutJet t χ V x‖^2 ∂round n) ≤
      (∫ x,‖rotationTensorJet V x‖^2 ∂round n)+t⁻¹*(∫ x,‖tc (V x)‖^2 ∂round n) := by
    refine (integral_mono_ae hv hI ?_).trans_eq ?_
    · filter_upwards [round_support n] with x hx
      change ‖tensorScaledCutJet t χ V x‖^2 ≤ ‖rotationTensorJet V x‖^2+t⁻¹*‖tc (V x)‖^2
      rw [tensorScaledCutJet_normSq ht]
      have hc : (χ x)^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
      exact mul_le_of_le_one_left (by positivity) hc
    · exact (integral_add (((Smoothing.round_param n).integrable ((rotationTensorJet_continuous hV).norm.pow 2)))
        (((Smoothing.round_param n).integrable ((tensorCoords_continuous _ hV.continuous).norm.pow 2)).const_mul t⁻¹)).trans
        (congrArg _ (integral_const_mul _ _))
  rw [tensorJetTest_pair_cutJet hn ht hχ hU hV]
  exact (integral_inner_abs_le_norm_factors hu hv).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVjet) (Real.sqrt_nonneg _))

end YauGap.Selection
