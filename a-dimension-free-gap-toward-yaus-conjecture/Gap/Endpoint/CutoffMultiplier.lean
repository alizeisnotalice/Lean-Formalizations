module

public import Gap.Endpoint.ActualRoundHeat
public import Gap.Endpoint.CutoffLaplacian
public import Gap.Recovery.SingleTimeTrace

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter InnerProductSpace Geometry Moving
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-- The Poisson test by (q^2J) in (P:20), with the signed cutoff derivative
term absorbed into the two squared gradients. -/
theorem round_caccioppoli_cutoff (hn : 0 < n) {J q F : Amb n → ℝ}
    (hJ : ContDiff ℝ ∞ J) (hq : ContDiff ℝ ∞ q) (hF : Continuous F)
    (hle : ∀ x, ‖x‖ = Real.sqrt n → -(q x ^ 2 * J x * lapS J x) ≤ F x) :
    (∫ x, q x ^ 2 * ‖gradS J x‖ ^ 2 ∂round n) ≤
      2 * (∫ x, F x ∂round n) + 4 * ∫ x, J x ^ 2 * ‖gradS q x‖ ^ 2 ∂round n := by
  let test := (q*q)*J
  have htest : ContDiff ℝ ∞ test := (hq.mul hq).mul hJ
  let E := fun x => q x ^ 2 * ‖gradS J x‖ ^ 2
  let X := fun x => J x ^ 2 * ‖gradS q x‖ ^ 2
  let Etest := fun x => ⟪gradS J x, gradS test x⟫_ℝ
  have hEg : Continuous E := (hq.continuous.pow 2).mul ((contDiff_gradS hJ).continuous.norm.pow 2)
  have hXg : Continuous X := (hJ.continuous.pow 2).mul ((contDiff_gradS hq).continuous.norm.pow 2)
  have hEt : Continuous Etest :=
    (contDiff_gradS hJ).continuous.inner (contDiff_gradS htest).continuous
  let hRound := isotropic_round_stress hn
  have hpoint (x : Amb n) : E x ≤ 2 * Etest x + 4 * X x := by
    let u := q x • gradS J x
    let v := J x • gradS q x
    have he (x : Amb n) : Etest x = E x + 2 * q x * J x * ⟪gradS J x, gradS q x⟫_ℝ := by
      unfold Etest test E
      rw [round_gradient_product (f := q*q) (hq.mul hq) hJ, round_gradient_product hq hq]
      simp only [Pi.mul_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [he]
    have h2 := norm_add_sq_real u ((2 : ℝ) • v)
    have h3 : 0 ≤ ‖u + (2 : ℝ) • v‖ ^ 2 := sq_nonneg _
    rw [h2] at h3
    dsimp only [u,v] at h3
    simp only [norm_smul, real_inner_smul_right, real_inner_smul_left, mul_pow,
      Real.norm_eq_abs, sq_abs] at h3
    unfold E X
    nlinarith only [h3]
  have hM := integral_mono (hRound.integrable hEg)
    (((hRound.integrable hEt).const_mul 2).add ((hRound.integrable hXg).const_mul 4)) hpoint
  simp only [Pi.add_apply] at hM
  rw [integral_add ((hRound.integrable hEt).const_mul 2) ((hRound.integrable hXg).const_mul 4),
    integral_const_mul, integral_const_mul] at hM
  have hP : (∫ x, Etest x ∂round n) ≤ ∫ x, F x ∂round n := by
    unfold Etest
    rw [round_green hn hJ htest, ← integral_neg]
    refine integral_mono_ae (hRound.integrable
      ((htest.continuous.mul (Geometry.contDiff_lapS hJ).continuous).neg))
      (hRound.integrable hF) ?_
    filter_upwards [round_support n] with x hx
    change -(q x * q x * J x * lapS J x) ≤ F x
    simpa only [pow_two] using hle x hx
  exact hM.trans (add_le_add (mul_le_mul_of_nonneg_left hP (show (0 : ℝ) ≤ 2 by norm_num)) le_rfl)

/-- Version of the actual round positive-trace estimate written for a
continuous nonnegative ambient density, directly in volume. -/
theorem round_positive_trace_continuous_density (hn : 0 < n)
    {F Y : Amb n → ℝ} (hF : Continuous F) (hY : ContDiff ℝ ∞ Y)
    {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hF₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ F x)
    (hKato : ∀ x, ‖x‖ = Real.sqrt n → roundHeatPrimitive n t F x ≤ C) :
    (∫ x, F x * Y x ^ 2 ∂round n) ≤ C / (1 - Real.exp (-1)) *
      ∫ x, t⁻¹ * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  let hLp := memLp_roundSupport (round_support n) hF
  let f := hLp.toLp F
  have hRep : f =ᵐ[round n] F := hLp.coeFn_toLp
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hF.continuousOn
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hBound : ∀ᵐ x ∂round n, 0 ≤ f x ∧ f x ≤ M := by
    filter_upwards [hRep, round_support n] with x hfx hx
    rw [hfx]
    refine ⟨hF₀ x hx, (le_abs_self _).trans ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hM₀ x (by simpa [Metric.mem_sphere] using hx)).trans (le_max_left _ _)
  have hHeat : ∀ᵐ x ∂round n,
      (∫ r in 0..t, Selection.heatApply (Heat.kernel n) r f x) ≤ C := by
    filter_upwards [round_support n] with x hx
    rw [intervalIntegral.integral_of_le ht.le]
    have hEq : (∫ r in Set.Ioc 0 t, Selection.heatApply (Heat.kernel n) r f x) =
        roundHeatPrimitive n t F x := by
      rw [roundHeatPrimitive, intervalIntegral.integral_of_le ht.le]
      apply integral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        congrFun (Recovery.heatApply_congr_ae_of_ne_zero (Heat.kernel n) hr.1.ne' hRep) x
    exact hEq.trans_le (hKato x hx)
  have HH := Recovery.actual_round_positive_trace hn f hY hM ht hC hBound hHeat
  rw [← integral_congr_ae (hRep.mono fun x hx => congrArg (· * Y x ^ 2) hx)]
  exact HH

set_option maxHeartbeats 500000 in
/-- The scalar multiplier estimate (P:20) on the actual round sphere.
The only pointwise heat inputs are the primitive bounds on the cutoff
density and its squared gradient. Their use is through the same
dimension-independent positive trace bound. -/
theorem actual_round_cutoff_multiplier (hn : 0 < n) {ρ p J Y : Amb n → ℝ}
    (hρ : Continuous ρ) (hp : ContDiff ℝ ∞ p) (hJ : ContDiff ℝ ∞ J) (hY : ContDiff ℝ ∞ Y)
    {s t M K Cmass Cgrad : ℝ} (hs : 0 < s) (ht : 0 < t) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hCmass : 0 ≤ Cmass) (hCgrad : 0 ≤ Cgrad)
    (hρ₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hpBound : ∀ x, ‖x‖ = Real.sqrt n → |p x| ≤ 1)
    (hJBound : ∀ x, ‖x‖ = Real.sqrt n → |J x| ≤ M)
    (hDelta : ∀ x, ‖x‖ = Real.sqrt n → p x ≠ 0 → |lapS J x| ≤ K * ρ x / s)
    (hMass : ∀ x, ‖x‖ = Real.sqrt n → roundHeatPrimitive n t (fun y => ρ y * p y ^ 2) x ≤ s * Cmass)
    (hGrad : ∀ x, ‖x‖ = Real.sqrt n → roundHeatPrimitive n t (fun y => ‖gradS p y‖ ^ 2) x ≤ Cgrad) :
    (∫ x, p x ^ 2 * Y x ^ 2 * ‖gradS J x‖ ^ 2 ∂round n) ≤
      (2 * M * K * (Cmass / (1 - Real.exp (-1))) +
        8 * M ^ 2 * (1 + Cgrad / (1 - Real.exp (-1)))) *
      ∫ x, t⁻¹ * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n := by
  let q := p * Y
  let F := fun x => ρ x * p x ^ 2
  let G := fun x => ‖gradS p x‖ ^ 2
  let H := fun x => ‖gradS Y x‖ ^ 2
  let N := ∫ x, t⁻¹ * Y x ^ 2 + H x ∂round n
  let b := 1 - Real.exp (-1)
  have hb : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hF : Continuous F := hρ.mul (hp.continuous.pow 2)
  have hG : Continuous G := (contDiff_gradS hp).continuous.norm.pow 2
  have hH : Continuous H := (contDiff_gradS hY).continuous.norm.pow 2
  let hRound := isotropic_round_stress hn
  let hq : ContDiff ℝ ∞ q := hp.mul hY
  have hTm := round_positive_trace_continuous_density hn hF hY ht (mul_nonneg hs.le hCmass)
    (fun x hx => mul_nonneg (hρ₀ x hx) (sq_nonneg _)) hMass
  have hTg := round_positive_trace_continuous_density hn hG hY ht hCgrad
    (fun _ _ => sq_nonneg _) hGrad
  have hTest : (∫ x, H x ∂round n) ≤ N := by
    apply integral_mono (hRound.integrable hH)
      ((hRound.integrable ((hY.continuous.pow 2).const_mul t⁻¹)).add (hRound.integrable hH))
    intro x
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
  have hForce (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      -(q x ^ 2 * J x * lapS J x) ≤ (M * K / s) * (F x * Y x ^ 2) := by
    by_cases h0 : p x = 0
    · simp [q, F, h0]
    have hmul := mul_le_mul (hJBound x hx) (hDelta x hx h0) (abs_nonneg _ ) hM
    have he := mul_le_mul_of_nonneg_left hmul (sq_nonneg (q x))
    calc
      -(q x ^ 2 * J x * lapS J x) ≤ |q x ^ 2 * J x * lapS J x| := neg_le_abs _
      _ = q x ^ 2 * (|J x| * |lapS J x|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (q x))]
        ring
      _ ≤ _ := by
        refine he.trans_eq ?_
        simp only [q,F,Pi.mul_apply,div_eq_mul_inv]
        ring
  have hlocal := round_caccioppoli_cutoff hn hJ hq ((hF.mul (hY.continuous.pow 2)).const_mul _)
    hForce
  rw [integral_const_mul] at hlocal
  have hpoint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      J x ^ 2 * ‖gradS q x‖ ^ 2 ≤ 2 * M ^ 2 * (G x * Y x ^ 2 + H x) := by
    have hpSq : p x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using (pow_le_pow_left₀ (abs_nonneg _) (hpBound x hx) 2)
    have hJSq : J x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hJBound x hx) 2
    have hQ : ‖gradS q x‖ ^ 2 ≤ 2 * (G x * Y x ^ 2 + H x) := by
      rw [round_gradient_product hp hY]
      let U := p x • gradS Y x
      let V := Y x • gradS p x
      have huv : ‖U + V‖ ^ 2 ≤ 2 * (‖U‖ ^ 2 + ‖V‖ ^ 2) := by
        have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le U V) 2
        nlinarith only [hnorm, sq_nonneg (‖U‖ - ‖V‖)]
      change ‖U+V‖ ^ 2 ≤ _
      apply huv.trans
      dsimp only [U,V,G,H]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hPhi := mul_le_mul_of_nonneg_right hpSq (sq_nonneg ‖gradS Y x‖)
      nlinarith only [hPhi]
    exact (mul_le_mul hJSq hQ (sq_nonneg _) (sq_nonneg M)).trans_eq (by ring)
  have hDerivative := integral_mono_ae
    (hRound.integrable ((hJ.continuous.pow 2).mul ((contDiff_gradS hq).continuous.norm.pow 2)))
    (hRound.integrable (((hG.mul (hY.continuous.pow 2)).add hH).const_mul (2 * M ^ 2)))
    ((round_support n).mono hpoint)
  change (∫ x, J x ^ 2 * ‖gradS q x‖ ^ 2 ∂round n) ≤
    ∫ x, (2 * M ^ 2) * (G x * Y x ^ 2 + H x) ∂round n at hDerivative
  have hGint : Integrable (fun x => G x * Y x ^ 2) (round n) :=
    hRound.integrable (hG.mul (hY.continuous.pow 2))
  rw [integral_const_mul, integral_add hGint (hRound.integrable hH)] at hDerivative
  have hDerivative' : (∫ x, J x ^ 2 * ‖gradS q x‖ ^ 2 ∂round n) ≤
      2 * M ^ 2 * (Cgrad / b * N + N) :=
    hDerivative.trans (mul_le_mul_of_nonneg_left (add_le_add hTg hTest) (by positivity))
  have hTm' : 2 * ((M * K / s) * ∫ x, F x * Y x ^ 2 ∂round n) ≤
      2 * M * K * (Cmass / b) * N := by
    have H := mul_le_mul_of_nonneg_left hTm
      (show 0 ≤ 2 * (M * K / s) by positivity)
    change 2 * (M * K / s) * (∫ x, F x * Y x ^ 2 ∂round n) ≤
      2 * (M * K / s) * (s * Cmass / b * N) at H
    have hcancel : 2 * (M * K / s) * (s * Cmass / b * N) = 2 * M * K * (Cmass / b) * N := by
      field_simp [hs.ne', hb.ne']
    rw [hcancel] at H
    simpa only [mul_assoc] using H
  have hfinal := hlocal.trans (add_le_add hTm'
    (mul_le_mul_of_nonneg_left hDerivative' (show (0 : ℝ) ≤ 4 by norm_num)))
  have hLeft : (∫ x, p x ^ 2 * Y x ^ 2 * ‖gradS J x‖ ^ 2 ∂round n) =
      ∫ x, q x ^ 2 * ‖gradS J x‖ ^ 2 ∂round n := by
    simp only [q, Pi.mul_apply, mul_pow]
  rw [hLeft]
  refine hfinal.trans_eq ?_
  change _ = (2 * M * K * (Cmass / b) + 8 * M ^ 2 * (1 + Cgrad / b)) * N
  ring

end YauGap.Endpoint
