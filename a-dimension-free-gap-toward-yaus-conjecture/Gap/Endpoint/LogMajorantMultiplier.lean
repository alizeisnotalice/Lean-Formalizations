module

public import Gap.Endpoint.CutoffMultiplier
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Geometry InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem round_gradient_reciprocal {M : Amb n → ℝ} (hM : ContDiff ℝ ∞ M)
    {x : Amb n} (hMx : M x ≠ 0) :
    gradS (fun y => (M y)⁻¹) x = (-(M x ^ 2)⁻¹) • gradS M x := by
  have hdiff := hM.differentiable (by simp) x
  have hd := (hasFDerivAt_inv hMx).comp x hdiff.hasFDerivAt
  unfold gradS gradient
  rw [show fderiv ℝ (fun y => (M y)⁻¹) x = _ from hd.fderiv]
  have he :
      (ContinuousLinearMap.toSpanSingleton ℝ (-(M x ^ 2)⁻¹)).comp (fderiv ℝ M x) =
        (-(M x ^ 2)⁻¹) • fderiv ℝ M x := by
    ext1 y
    simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  rw [he, map_smul, map_smul]

/-- The reciprocal test in (P:17) on the round sphere. The density on the
right is charged against the squared cutoff, including any inserted
larger band bump. -/
theorem round_majorant_log_gradient (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {M q ρ : Amb n → ℝ} (hM : ContDiff ℝ ∞ M) (hq : ContDiff ℝ ∞ q) (hρ : Continuous ρ)
    (hMpos : ∀ x, 0 < M x)
    (hSource : ∀ x, ‖x‖ = Real.sqrt n → s * lapS M x ≤ ρ x * M x) :
    (∫ x, q x ^ 2 * ‖gradS M x‖ ^ 2 / M x ^ 2 ∂round n) ≤
      2 * (∫ x, ρ x * q x ^ 2 / s ∂round n) +
        4 * ∫ x, ‖gradS q x‖ ^ 2 ∂round n := by
  let R := fun x => (M x)⁻¹
  let test := (q*q)*R
  let E := fun x => q x ^ 2 * ‖gradS M x‖ ^ 2 / M x ^ 2
  let X := fun x => ‖gradS q x‖ ^ 2
  let F := fun x => ρ x * q x ^ 2 / s
  let T := fun x => ⟪gradS M x, gradS test x⟫_ℝ
  have hR : ContDiff ℝ ∞ R := hM.inv fun x => (hMpos x).ne'
  have htest : ContDiff ℝ ∞ test := (hq.mul hq).mul hR
  have hEc : Continuous E := ((hq.continuous.pow 2).mul
    ((contDiff_gradS hM).continuous.norm.pow 2)).div (hM.continuous.pow 2)
      (fun x => pow_ne_zero _ (hMpos x).ne')
  have hXc : Continuous X := (contDiff_gradS hq).continuous.norm.pow 2
  have hFc : Continuous F := (hρ.mul (hq.continuous.pow 2)).div_const s
  have hTc : Continuous T := (contDiff_gradS hM).continuous.inner (contDiff_gradS htest).continuous
  let hRound := isotropic_round_stress hn
  have hpoint (x : Amb n) : E x ≤ -(2*T x) + 4*X x := by
    have hTex : T x = 2*(q x * (M x)⁻¹)*⟪gradS M x,gradS q x⟫_ℝ - E x := by
      unfold T test
      rw [round_gradient_product (f := q*q) (hq.mul hq) hR, round_gradient_product hq hq]
      change ⟪gradS M x, (q x*q x) • gradS R x +
        R x • (q x • gradS q x + q x • gradS q x)⟫_ℝ = _
      rw [show gradS R x = _ from round_gradient_reciprocal hM (hMpos x).ne']
      simp only [R, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, E, div_eq_mul_inv]
      ring
    let u := (q x * (M x)⁻¹) • gradS M x
    let v := (2 : ℝ) • gradS q x
    have hsq : 0 ≤ ‖u-v‖^2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    dsimp only [u,v] at hsq
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right] at hsq
    have hsquare : (q x)^2 * (M x)⁻¹^2 * ‖gradS M x‖^2 = E x := by
      simp only [E, div_eq_mul_inv, inv_pow]
      ring
    have hXvalue : ‖gradS q x‖ ^ 2 = X x := rfl
    rw [hsquare, hXvalue] at hsq
    linarith only [hTex, hsq]
  have hI := integral_mono (hRound.integrable hEc)
    (((hRound.integrable hTc).const_mul 2).neg.add
      ((hRound.integrable hXc).const_mul 4)) hpoint
  change (∫ x, E x ∂round n) ≤
    ∫ x, (-fun x => 2*T x) x + 4*X x ∂round n at hI
  rw [integral_add ((hRound.integrable hTc).const_mul 2).neg
    ((hRound.integrable hXc).const_mul 4)] at hI
  change (∫ x, E x ∂round n) ≤
    (∫ x, -(2*T x) ∂round n) + ∫ x, 4*X x ∂round n at hI
  rw [integral_neg, integral_const_mul, integral_const_mul] at hI
  have hTrace : -(∫ x, T x ∂round n) ≤ ∫ x, F x ∂round n := by
    unfold T
    rw [round_green hn hM htest, neg_neg]
    apply integral_mono_ae (hRound.integrable
      (htest.continuous.mul (Geometry.contDiff_lapS hM).continuous)) (hRound.integrable hFc)
    filter_upwards [round_support n] with x hx
    have h₁ := mul_le_mul_of_nonneg_left (hSource x hx)
      (mul_nonneg (sq_nonneg (q x)) (inv_nonneg.mpr (hMpos x).le))
    have h₂ : q x ^ 2 * (M x)⁻¹ * (ρ x * M x) = ρ x * q x ^ 2 := by
      field_simp [(hMpos x).ne']
    rw [h₂] at h₁
    apply (le_div_iff₀ hs).2
    change q x * q x * (M x)⁻¹ * lapS M x * s ≤ ρ x * q x ^ 2
    linear_combination h₁
  change (∫ x, E x ∂round n) ≤ 2 * (∫ x, F x ∂round n) + 4 * ∫ x, X x ∂round n
  linarith only [hI, hTrace]

/-- The second reciprocal test in (P:17), with (s D f = ρ b) and both the
source and the solution dominated by the same positive majorant. -/
theorem round_majorant_response_gradient (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {M q ρ f b : Amb n → ℝ} (hM : ContDiff ℝ ∞ M) (hq : ContDiff ℝ ∞ q) (hρ : Continuous ρ)
    (hf : ContDiff ℝ ∞ f) (hMpos : ∀ x, 0 < M x)
    (hρ₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hDom : ∀ x, ‖x‖ = Real.sqrt n → |f x| + |b x| ≤ M x)
    (hSource : ∀ x, ‖x‖ = Real.sqrt n → s * lapS f x = -(ρ x * b x)) :
    (∫ x, q x ^ 2 * ‖gradS f x‖ ^ 2 / M x ^ 2 ∂round n) ≤
      2 * (∫ x, ρ x * q x ^ 2 / s ∂round n) +
        8 * (∫ x, ‖gradS q x‖ ^ 2 ∂round n) +
        8 * ∫ x, q x ^ 2 * ‖gradS M x‖ ^ 2 / M x ^ 2 ∂round n := by
  let R := fun x => (M x)⁻¹
  let Q := q * R
  let E := fun x => q x ^ 2 * ‖gradS M x‖ ^ 2 / M x ^ 2
  let X := fun x => ‖gradS q x‖ ^ 2
  let F := fun x => ρ x * q x ^ 2 / s
  have hR : ContDiff ℝ ∞ R := hM.inv fun x => (hMpos x).ne'
  have hQ : ContDiff ℝ ∞ Q := hq.mul hR
  have hEc : Continuous E := ((hq.continuous.pow 2).mul
    ((contDiff_gradS hM).continuous.norm.pow 2)).div (hM.continuous.pow 2)
      (fun x => pow_ne_zero _ (hMpos x).ne')
  have hXc : Continuous X := (contDiff_gradS hq).continuous.norm.pow 2
  have hFc : Continuous F := (hρ.mul (hq.continuous.pow 2)).div_const s
  have hFbound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |f x| ≤ M x :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hDom x hx)
  have hBbound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |b x| ≤ M x :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hDom x hx)
  have htest := round_caccioppoli_cutoff hn hf hQ hFc (fun x hx => by
    have hFB : f x * b x ≤ M x ^ 2 := calc
      _ ≤ |f x * b x| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, pow_two]
        exact mul_le_mul (hFbound x hx) (hBbound x hx) (abs_nonneg _) (hMpos x).le
    have hmul := mul_le_mul_of_nonneg_left hFB (mul_nonneg (sq_nonneg (Q x)) (hρ₀ x hx))
    change -(Q x ^ 2 * f x * lapS f x) ≤ ρ x * q x ^ 2 / s
    apply (le_div_iff₀ hs).2
    have ht : -(Q x ^ 2 * f x * lapS f x) * s = Q x ^ 2 * ρ x * (f x * b x) := by
      linear_combination - Q x ^ 2 * f x * hSource x hx
    rw [ht]
    refine hmul.trans_eq ?_
    change (q x * (M x)⁻¹)^2 * ρ x * M x ^ 2 = ρ x * q x ^ 2
    field_simp [(hMpos x).ne'])
  have hpoint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      f x ^ 2 * ‖gradS Q x‖ ^ 2 ≤ 2*X x + 2*E x := by
    have hQform : M x • gradS Q x =
        gradS q x - (q x * (M x)⁻¹) • gradS M x := by
      unfold Q
      rw [round_gradient_product hq hR]
      change M x • (q x • gradS R x + R x • gradS q x) = _
      rw [show gradS R x = _ from round_gradient_reciprocal hM (hMpos x).ne']
      simp only [smul_add, smul_smul, R, sub_eq_add_neg, ← neg_smul]
      have ha : M x * (q x * -(M x ^ 2)⁻¹) = -(q x * (M x)⁻¹) := by
        field_simp [(hMpos x).ne']
      have hb : M x * (M x)⁻¹ = 1 := mul_inv_cancel₀ (hMpos x).ne'
      rw [ha,hb,one_smul,add_comm]
    let u := gradS q x
    let v := (q x * (M x)⁻¹) • gradS M x
    have hv : ‖v‖ ^ 2 = E x := by
      simp only [v, E, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← inv_pow, div_eq_mul_inv]
      ring
    have hsq : 0 ≤ ‖u+v‖^2 := sq_nonneg _
    rw [norm_add_sq_real] at hsq
    have hh : ‖u-v‖ ^ 2 ≤ 2*X x + 2*E x := by
      rw [norm_sub_sq_real]
      have hX : ‖u‖ ^ 2 = X x := rfl
      rw [hX,hv] at hsq ⊢
      linarith only [hsq]
    calc
      _ ≤ M x ^ 2 * ‖gradS Q x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hFbound x hx) 2)
          (sq_nonneg _)
      _ = ‖M x • gradS Q x‖^2 := by
        simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      _ = ‖u-v‖^2 := by rw [hQform]
      _ ≤ _ := hh
  let hRound := isotropic_round_stress hn
  have hI := integral_mono_ae
    (hRound.integrable ((hf.continuous.pow 2).mul ((contDiff_gradS hQ).continuous.norm.pow 2)))
    (((hRound.integrable hXc).const_mul 2).add ((hRound.integrable hEc).const_mul 2))
    ((round_support n).mono hpoint)
  simp only [Pi.add_apply] at hI
  rw [integral_add ((hRound.integrable hXc).const_mul 2) ((hRound.integrable hEc).const_mul 2),
    integral_const_mul, integral_const_mul] at hI
  have hLeft :
      (∫ x, Q x ^ 2 * ‖gradS f x‖ ^ 2 ∂round n) =
        ∫ x, q x ^ 2 * ‖gradS f x‖ ^ 2 / M x ^ 2 ∂round n := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (q x * (M x)⁻¹)^2 * ‖gradS f x‖^2 = _
    simp only [mul_pow, ← inv_pow, div_eq_mul_inv]
    ring
  rw [hLeft] at htest
  change (∫ x, f x^2 * ‖gradS Q x‖^2 ∂round n) ≤
    2 * (∫ x, X x ∂round n) + 2 * (∫ x, E x ∂round n) at hI
  change (∫ x, q x ^ 2 * ‖gradS f x‖ ^ 2 / M x ^ 2 ∂round n) ≤
    2 * (∫ x, F x ∂round n) + 8 * (∫ x, X x ∂round n) + 8 * (∫ x, E x ∂round n)
  linarith only [htest,hI]

end YauGap.Endpoint
