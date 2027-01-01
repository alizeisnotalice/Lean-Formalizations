module

public import Gap.Angular.MaskEnergyDerivative
public import Gap.Moving.RoundChain

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap

theorem integrate_amplitudeMask_derivative_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a q : X → ℝ) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ)
    (hq : Integrable q μ) (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hLeft : ∀ l ∈ S, Integrable (fun x ↦ (deriv (amplitudeMask χ j l) (a x))^2*q x) μ)
    (hRight : Integrable (fun x ↦ deriv (amplitudeMaskAggregate χ j S) (a x)*q x) μ) :
    (∑ l ∈ S, ∫ x, (deriv (amplitudeMask χ j l) (a x))^2*q x ∂μ) ≤
      (∫ x, deriv (amplitudeMaskAggregate χ j S) (a x)*q x ∂μ) +
        (5*(L : ℝ)^2/(j*(Real.log 2)^2))*∫ x, q x ∂μ := by
  let d := fun x ↦ deriv (amplitudeMaskAggregate χ j S) (a x)*q x
  let C := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let U (l : ℤ) := fun x ↦ (deriv (amplitudeMask χ j l) (a x))^2*q x
  change (∑ l ∈ S, ∫ x, U l x ∂μ) ≤ (∫ x, d x ∂μ) + C*∫ x, q x ∂μ
  rw [← integral_finsetSum S hLeft,← integral_const_mul,← integral_add hRight (hq.const_mul C)]
  apply integral_mono_ae (integrable_finsetSum S hLeft) (hRight.add (hq.const_mul C))
  filter_upwards [hq0] with x hx
  change (∑ l ∈ S, (deriv (amplitudeMask χ j l) (a x))^2*q x) ≤
    deriv (amplitudeMaskAggregate χ j S) (a x)*q x + C*q x
  rw [← Finset.sum_mul,sum_amplitudeMask_deriv_sq χ hχ hsupp hj S,add_mul]
  have hErr := (amplitudeMaskDerivativeError_le hχ hL hsupp hj S (a x)).2
  exact add_le_add_right (mul_le_mul_of_nonneg_right hErr hx) _

namespace Geometry

open Moving Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem smooth_dyadic_stress_energy_le (h : SmoothPair ρ A) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    let z l := amplitudeMask χ j l ∘ a
    let aS := amplitudeMaskAggregate χ j S ∘ a
    (∑ l ∈ S, energy (weighted ρ) A (z l)) ≤
      mixedEnergy (weighted ρ) A a aS +
        (5*(L : ℝ)^2/(j*(Real.log 2)^2))*energy (weighted ρ) A a := by
  let τ := weighted ρ
  let z l := amplitudeMask χ j l ∘ a
  let aS := amplitudeMaskAggregate χ j S ∘ a
  let q x := ⟪A x (gradient a x),gradient a x⟫_ℝ
  let K (l : ℤ) := ∫ x, (deriv (amplitudeMask χ j l) (a x))^2*q x ∂τ
  have hd := ha.differentiable (by simp)
  have hZ (l : ℤ) := (amplitudeMask_smooth hχ hsupp hj l).differentiable (by simp)
  have hS := (amplitudeMaskAggregate_smooth hχ hsupp hj S).differentiable (by simp)
  have hGrad (l : ℤ) (x : Amb n) : gradient (z l) x =
      deriv (amplitudeMask χ j l) (a x) • gradient a x := ambient_gradient_chain hd (hZ l) x
  have hGradA (x : Amb n) : gradient aS x =
      deriv (amplitudeMaskAggregate χ j S) (a x) • gradient a x := ambient_gradient_chain hd hS x
  have hExpr (l : ℤ) (x : Amb n) : ⟪A x (gradient (z l) x),gradient (z l) x⟫_ℝ =
      (deriv (amplitudeMask χ j l) (a x))^2*q x := by
    rw [hGrad,map_smul,real_inner_smul_left,real_inner_smul_right]
    unfold q
    ring
  have hExprA (x : Amb n) : ⟪A x (gradient a x),gradient aS x⟫_ℝ =
      deriv (amplitudeMaskAggregate χ j S) (a x)*q x := by
    rw [hGradA,real_inner_smul_right]
  have hInt (f g : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      Integrable (fun x ↦ ⟪A x (gradient f x),gradient g x⟫_ℝ) τ :=
    h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient hf).continuous).inner
      (contDiff_gradient hg).continuous)
  have hI₁ (l : ℤ) : Integrable (fun x ↦ (deriv (amplitudeMask χ j l) (a x))^2*q x) τ := by
    simp_rw [← hExpr]
    have hz := (amplitudeMask_smooth hχ hsupp hj l).comp ha
    exact hInt (z l) (z l) hz hz
  have hI₂ : Integrable (fun x ↦ deriv (amplitudeMaskAggregate χ j S) (a x)*q x) τ := by
    simp_rw [← hExprA]
    exact hInt a aS ha ((amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha)
  have h0 : ∀ᵐ x ∂τ, 0 ≤ q x := h.2.2.1.2.2.2.1.mono (fun _ hx ↦ hx.2.2.1 _)
  have hBudget := integrate_amplitudeMask_derivative_sq_le τ a q hχ hL hsupp hj S
    (hInt a a ha ha) h0 (fun l _ ↦ hI₁ l) hI₂
  have hEq (l : ℤ) : energy τ A (z l) = K l := by unfold energy K; simp_rw [hExpr]
  change (∑ l ∈ S, energy τ A (z l)) ≤ mixedEnergy τ A a aS + _*energy τ A a
  simp only [hEq]
  have hB : mixedEnergy τ A a aS =
      ∫ x, deriv (amplitudeMaskAggregate χ j S) (a x)*q x ∂τ :=
    integral_congr_ae (ae_of_all _ hExprA)
  rw [hB]
  exact hBudget

theorem smooth_dyadic_volume_energy_le (hn : 0 < n) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    let z l := amplitudeMask χ j l ∘ a
    let aS := amplitudeMaskAggregate χ j S ∘ a
    (∑ l ∈ S, roundGradSq n (z l)) ≤
      (∫ x, ⟪gradS a x,gradS aS x⟫_ℝ ∂round n) +
        (5*(L : ℝ)^2/(j*(Real.log 2)^2))*roundGradSq n a := by
  let z l := amplitudeMask χ j l ∘ a
  let aS := amplitudeMaskAggregate χ j S ∘ a
  let q x := ‖gradS a x‖^2
  have hd := ha.differentiable (by simp)
  have hZ (l : ℤ) := (amplitudeMask_smooth hχ hsupp hj l).differentiable (by simp)
  have hS := (amplitudeMaskAggregate_smooth hχ hsupp hj S).differentiable (by simp)
  have hGrad (l : ℤ) (x : Amb n) : gradS (z l) x =
      deriv (amplitudeMask χ j l) (a x) • gradS a x := congrFun (round_gradient_chain hd (hZ l)) x
  have hGradS (x : Amb n) : gradS aS x =
      deriv (amplitudeMaskAggregate χ j S) (a x) • gradS a x := congrFun (round_gradient_chain hd hS) x
  have hp := isotropic_round_stress hn
  have he (l : ℤ) (x : Amb n) : ‖gradS (z l) x‖^2 = (deriv (amplitudeMask χ j l) (a x))^2*q x := by
    rw [hGrad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hA (x : Amb n) : ⟪gradS a x,gradS aS x⟫_ℝ = (deriv (amplitudeMaskAggregate χ j S) (a x))*q x := by
    rw [hGradS,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hI₁ (l : ℤ) : Integrable (fun x ↦ (deriv (amplitudeMask χ j l) (a x))^2*q x) (round n) := by
    simp_rw [← he]
    exact hp.integrable ((contDiff_gradS ((amplitudeMask_smooth hχ hsupp hj l).comp ha)).continuous.norm.pow 2)
  have hI₂ : Integrable (fun x ↦ deriv (amplitudeMaskAggregate χ j S) (a x)*q x) (round n) := by
    simp_rw [← hA]
    exact hp.integrable ((contDiff_gradS ha).continuous.inner
      (contDiff_gradS ((amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha)).continuous)
  have hq : Integrable q (round n) := hp.integrable ((contDiff_gradS ha).continuous.norm.pow 2)
  have hBudget := integrate_amplitudeMask_derivative_sq_le (round n) a q hχ hL hsupp hj S hq
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (fun l _ ↦ hI₁ l) hI₂
  change (∑ l ∈ S, roundGradSq n (z l)) ≤
    (∫ x, ⟪gradS a x,gradS aS x⟫_ℝ ∂round n) + _*roundGradSq n a
  unfold roundGradSq
  simp only [he,hA]
  exact hBudget

end Geometry

end YauGap
