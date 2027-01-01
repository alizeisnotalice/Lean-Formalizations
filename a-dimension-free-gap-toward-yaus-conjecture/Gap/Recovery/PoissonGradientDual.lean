module

public import Gap.Recovery.AnnulusNormalSource
public import Gap.Core.Poisson.Solution
public import Gap.Selection.UniformPotentialBounds
public import Gap.Angular.TensorBochner

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-- The divergence potential of a genuine tangent test gains a derivative
with absolute constants in the inhomogeneous energy norm. -/
theorem round_divergence_potential_norm (hn : 2 ≤ n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    {l : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) :
    ∃ w : Amb n → ℝ, ContDiff ℝ ∞ w ∧ (∫ x, w x ∂round n) = 0 ∧
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → lapS w x = divS Y x) ∧
      (∫ x, l⁻¹*w x^2 + ‖gradS w x‖^2 ∂round n) ≤
        3*(∫ x, l⁻¹*‖Y x‖^2 + hsSq (covD Y x) ∂round n) := by
  have hn₀ : 0 < n := by omega
  let D := fun x => -(divS Y x)
  have hD : ContDiff ℝ ∞ D := (contDiff_divS hY).neg
  have hD₀ : (∫ x, D x ∂round n) = 0 := by
    change (∫ x, -divS Y x ∂round n) = 0
    rw [integral_neg,integral_divS_eq_zero hn₀ hY hTan,neg_zero]
  obtain ⟨w,hw,hw₀,hPoisson⟩ := smooth_poisson_centered hn₀ hD hD₀
  have hwD (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : lapS w x = divS Y x :=
    neg_injective (hPoisson x hx)
  refine ⟨w,hw,hw₀,hwD,?_⟩
  let U := gradS w
  let E := ∫ x, ‖U x‖^2 ∂round n
  let L := ∫ x, w x^2 ∂round n
  let V := ∫ x, ‖Y x‖^2 ∂round n
  have hU : Continuous U := (contDiff_gradS hw).continuous
  have hG : (∫ x, ⟪U x,Y x⟫_ℝ ∂round n) = E := by
    rw [round_grad_div_green hn₀ hw hY hTan]
    have hEn := round_green hn₀ hw hw
    have hEqG : (∫ x, ⟪U x,U x⟫_ℝ ∂round n) = E :=
      integral_congr_ae (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
    change (∫ x, ⟪U x,U x⟫_ℝ ∂round n) = _ at hEn
    rw [hEqG] at hEn
    have he : (∫ x, w x*divS Y x ∂round n) = ∫ x, w x*lapS w x ∂round n :=
      integral_congr_ae ((round_support n).mono fun x hx => congrArg (w x * ·) (hwD x hx).symm)
    rw [he,← hEn]
  have hEInt : Integrable (fun x => ‖U x‖^2) (round n) :=
    round_integrable_of_continuous (hU.norm.pow 2)
  have hLInt : Integrable (fun x => w x^2) (round n) :=
    round_integrable_of_continuous (hw.continuous.pow 2)
  have hVInt : Integrable (fun x => ‖Y x‖^2) (round n) :=
    round_integrable_of_continuous (hY.continuous.norm.pow 2)
  have hCovInt : Integrable (fun x => hsSq (covD Y x)) (round n) :=
    round_integrable_of_continuous (continuous_hsSq.comp (contDiff_covD hY).continuous)
  have hGInt : Integrable (fun x => ⟪U x,Y x⟫_ℝ) (round n) :=
    round_integrable_of_continuous (hU.inner hY.continuous)
  have hE : E ≤ V := by
    have hPoint (x : Amb n) : 0 ≤ ‖U x‖^2 + ‖Y x‖^2 - 2*⟪U x,Y x⟫_ℝ := by
      have he := sq_nonneg ‖U x-Y x‖
      rw [norm_sub_sq_real] at he
      linarith only [he]
    have hInt : 0 ≤ ∫ x, ‖U x‖^2 + ‖Y x‖^2 - 2*⟪U x,Y x⟫_ℝ ∂round n :=
      integral_nonneg hPoint
    have hAdd : Integrable (fun x => ‖U x‖^2+‖Y x‖^2) (round n) := hEInt.add hVInt
    rw [integral_sub hAdd (hGInt.const_mul 2),integral_add hEInt hVInt,
      integral_const_mul,hG] at hInt
    change 0 ≤ E+V-2*E at hInt
    linarith only [hInt]
  have hPN := round_poincare_absolute hn hw
  have hP : L ≤ 2*E := by
    unfold variance at hPN
    simpa only [hw₀,sub_zero] using hPN
  have hLE : l⁻¹*L ≤ 2*l⁻¹*E := by
    have hh := mul_le_mul_of_nonneg_left hP (inv_nonneg.mpr hl.le)
    linarith only [hh]
  have hEl : E ≤ l⁻¹*E := by
    have hE₀ : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
    have hInv : 1 ≤ l⁻¹ := (le_inv_comm₀ zero_lt_one hl).mpr (by simpa using hl₁)
    simpa using mul_le_mul_of_nonneg_right hInv hE₀
  have hEV : l⁻¹*E ≤ l⁻¹*V := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hl.le)
  have hCov : 0 ≤ ∫ x, hsSq (covD Y x) ∂round n :=
    integral_nonneg fun x => sq_nonneg _
  rw [integral_add (hLInt.const_mul _) hEInt,
    integral_add (hVInt.const_mul _) hCovInt,integral_const_mul,integral_const_mul]
  change l⁻¹*L+E ≤ 3*(l⁻¹*V+∫ x, hsSq (covD Y x) ∂round n)
  linarith only [hLE,hEl,hEV,hCov]

/-- Actual scalar-to-tangent dual gradient bound for the Poisson potential.
Only the centered scalar Green identity and the absolute sphere
Poincaré inequality enter this estimate. -/
theorem round_poisson_gradient_dual (hn : 2 ≤ n) {u f : Amb n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hf : Continuous f)
    {b : ℝ} (hPoisson : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → -lapS u x = f x - b)
    {l M : ℝ} (hl : 0 < l) (hl₁ : l ≤ 1) (hM : 0 ≤ M)
    (hScalar : ∀ w : Amb n → ℝ, ContDiff ℝ ∞ w →
      (∫ x, f x*w x ∂round n)^2 ≤ M*(∫ x, l⁻¹*w x^2 + ‖gradS w x‖^2 ∂round n))
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, ⟪gradS u x,Y x⟫_ℝ ∂round n)^2 ≤
      3*M*(∫ x, l⁻¹*‖Y x‖^2 + hsSq (covD Y x) ∂round n) := by
  have hn₀ : 0 < n := by omega
  obtain ⟨w,hw,hw₀,hwD,hwN⟩ := round_divergence_potential_norm hn hY hTan hl hl₁
  have hPoisson' : (∫ x, w x*lapS u x ∂round n) = -(∫ x, f x*w x ∂round n) := by
    have he : (∫ x, w x*lapS u x ∂round n) = ∫ x, b*w x-f x*w x ∂round n := by
      apply integral_congr_ae
      apply (round_support n).mono
      intro x hx
      change w x*lapS u x = b*w x-f x*w x
      linarith only [congrArg (fun v => w x*v) (hPoisson x hx)]
    have hfW : Integrable (fun x => f x*w x) (round n) :=
      round_integrable_of_continuous (hf.mul hw.continuous)
    rw [he,integral_sub (round_integrable_of_continuous (hw.continuous.const_mul b))
      hfW,integral_const_mul,hw₀,mul_zero,zero_sub]
  have hPair : (∫ x, ⟪gradS u x,Y x⟫_ℝ ∂round n) = ∫ x, f x*w x ∂round n := by
    rw [round_grad_div_green hn₀ hu hY hTan]
    have he : (∫ x, u x*divS Y x ∂round n) = ∫ x, u x*lapS w x ∂round n :=
      integral_congr_ae ((round_support n).mono fun x hx => congrArg (u x * ·) (hwD x hx).symm)
    rw [he,← round_green hn₀ hw hu]
    have hc : (∫ x, ⟪gradS w x,gradS u x⟫_ℝ ∂round n) =
        ∫ x, ⟪gradS u x,gradS w x⟫_ℝ ∂round n :=
      integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
    rw [hc,round_green hn₀ hu hw,hPoisson']
    simp
  rw [hPair]
  calc
    _ ≤ M*(∫ x, l⁻¹*w x^2 + ‖gradS w x‖^2 ∂round n) := hScalar w hw
    _ ≤ M*(3*(∫ x, l⁻¹*‖Y x‖^2 + hsSq (covD Y x) ∂round n)) :=
      mul_le_mul_of_nonneg_left hwN hM
    _ = _ := by ring

end YauGap.Recovery
