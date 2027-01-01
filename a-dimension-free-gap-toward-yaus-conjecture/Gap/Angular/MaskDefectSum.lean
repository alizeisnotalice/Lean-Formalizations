module

public import Gap.Angular.MaskMeanBudget

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem maskAggregate_mass_sq_bound (h : SmoothPair ρ A) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    massSq (weighted ρ) (amplitudeMaskAggregate χ j S ∘ a) ≤
      (4*(j : ℝ)+1)^2*massSq (weighted ρ) a := by
  unfold massSq
  rw [← integral_const_mul]
  have hg : Continuous (amplitudeMaskAggregate χ j S ∘ a) :=
    ((amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha).continuous
  apply integral_mono (h.2.2.1.integrable (hg.pow 2)) (h.2.2.1.integrable ((ha.continuous.pow 2).const_mul _))
  intro x
  change (amplitudeMaskAggregate χ j S (a x))^2 ≤ (4*(j : ℝ)+1)^2*(a x)^2
  simp only [amplitudeMaskAggregate,mul_pow]
  rw [mul_comm ((4*(j : ℝ)+1)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (cutoffMultiplier_sum_sq_le hsupp hc hj S _) 2

theorem maskAggregate_stress_bound (h : SmoothPair ρ A) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    energy (weighted ρ) A (amplitudeMaskAggregate χ j S ∘ a) ≤
      (2*(4*(j : ℝ)+1)+3*(5*(L : ℝ)^2/(j*(Real.log 2)^2)))^2*energy (weighted ρ) A a := by
  let aS := amplitudeMaskAggregate χ j S ∘ a
  let K := 2*(4*(j : ℝ)+1)+3*(5*(L : ℝ)^2/(j*(Real.log 2)^2))
  have hS := (amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha
  have hQ {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
      Integrable (fun x ↦ ⟪A x (gradient f x),gradient f x⟫_ℝ) (weighted ρ) :=
    h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient hf).continuous).inner
      (contDiff_gradient hf).continuous)
  change energy (weighted ρ) A aS ≤ K^2*energy (weighted ρ) A a
  unfold energy
  rw [← integral_const_mul]
  apply integral_mono_ae (hQ hS) ((hQ ha).const_mul _)
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  have hGrad : gradient aS x = deriv (amplitudeMaskAggregate χ j S) (a x) • gradient a x :=
    ambient_gradient_chain (ha.differentiable (by simp))
      ((amplitudeMaskAggregate_smooth hχ hsupp hj S).differentiable (by simp)) x
  change ⟪A x (gradient aS x),gradient aS x⟫_ℝ ≤ K^2*⟪A x (gradient a x),gradient a x⟫_ℝ
  rw [hGrad,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two]
  apply mul_le_mul_of_nonneg_right _ (hx.2.2.1 _)
  have hDeriv := amplitudeMaskAggregate_deriv_bound hχ hL hsupp hc hj S (a x)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDeriv 2

theorem smooth_dyadic_mask_mass_sum (h : SmoothPair ρ A) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j)
    (S : Finset ℤ) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    let τ := weighted ρ
    (∑ l ∈ S, massSq τ (amplitudeMask χ j l ∘ a)) =
      ∫ x, a x * amplitudeMaskAggregate χ j S (a x) ∂τ := by
  dsimp only
  unfold massSq
  have hi (l : ℤ) : Integrable (fun x ↦ (amplitudeMask χ j l (a x))^2) (weighted ρ) :=
    h.2.2.1.integrable (((amplitudeMask_smooth hχ hsupp hj l).continuous.comp ha.continuous).pow 2)
  simp only [Function.comp_apply]
  rw [← integral_finsetSum _ (fun l _ ↦ hi l)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [amplitudeMaskAggregate,amplitudeMask_eq_mul,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem smooth_dyadic_defect_sum_le (hn : 2 ≤ n) (h : SmoothPair ρ A) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    (hc : ∀ u, |χ u| ≤ 1) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hm : (∫ x, a x ∂weighted ρ) = 0) :
    let τ := weighted ρ
    let z l := amplitudeMask χ j l ∘ a
    let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
    (∑ l ∈ S, defectFormValue τ A (z l)) ≤
      (2*(4*(j : ℝ)+1)+3*D)*Real.sqrt (defectFormValue τ A a)*Real.sqrt (energy τ A a) +
        D * (energy τ A a + (1+massSq τ a)^2) := by
  dsimp only
  let τ := weighted ρ
  let z l := amplitudeMask χ j l ∘ a
  let f := amplitudeMaskAggregate χ j S ∘ a
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let K := 2*(4*(j : ℝ)+1)+3*D
  have := h.2.2.1.1
  have hf : ContDiff ℝ ∞ f := (amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha
  have hz (l : ℤ) : ContDiff ℝ ∞ (z l) := (amplitudeMask_smooth hχ hsupp hj l).comp ha
  have hN (l : ℤ) : variance τ (z l) = massSq τ (z l) - (∫ x, z l x ∂τ)^2 :=
    h.2.2.1.variance_eq (hz l).continuous
  have hSum := smooth_dyadic_stress_energy_le h hχ hL hsupp hj S ha
  have hMs := smooth_dyadic_mask_mass_sum h hχ hsupp hj S ha
  have hMean := smooth_maskMeans_sum_sq_le h hχ hL hsupp hj S ha hm
  have hEf := maskAggregate_stress_bound h hχ hL hsupp hc hj S ha
  have hCS := Endpoint.smooth_half_defect_sq_le (by omega : 0 < n) h ha hf
  have hDF : defectFormValue τ A f ≤ energy τ A f :=
    sub_le_self _ (mul_nonneg (by norm_num) (integral_nonneg (fun _ ↦ sq_nonneg _)))
  have hCov : stressCovariance τ a f = ∫ x, a x*f x ∂τ := by
    unfold stressCovariance
    rw [hm]
    simp only [sub_zero,mul_sub]
    have hI₁ : Integrable (fun x ↦ a x * f x) τ := h.2.2.1.integrable (ha.continuous.mul hf.continuous)
    have hI₂ : Integrable (fun x ↦ a x * ∫ y,f y ∂τ) τ := (h.2.2.1.integrable ha.continuous).mul_const _
    rw [integral_sub hI₁ hI₂,integral_mul_const,hm,zero_mul,sub_zero]
  have hCross : mixedEnergy τ A a f - (∫ x, a x*f x ∂τ)/2 ≤
      K*Real.sqrt (defectFormValue τ A a)*Real.sqrt (energy τ A a) := by
    rw [hCov] at hCS
    have hK : 0 ≤ K := by unfold K D; positivity
    have hDA : 0 ≤ defectFormValue τ A a := by
      have hh := regularHalfBound n hn ρ A h a ha
      exact sub_nonneg.mpr (by simpa only [add_zero] using hh)
    have hu := Real.sqrt_le_sqrt hCS
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hDA] at hu
    have hUf : Real.sqrt (defectFormValue τ A f) ≤ K * Real.sqrt (energy τ A a) := by
      have hh := Real.sqrt_le_sqrt (hDF.trans hEf)
      rw [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq hK] at hh
      exact hh
    exact ((le_abs_self _).trans hu).trans
      ((mul_le_mul_of_nonneg_left hUf (Real.sqrt_nonneg _)).trans_eq (by ring))
  change (∑ l ∈ S, defectFormValue τ A (z l)) ≤ _ 
  simp only [defectFormValue,hN,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
  change (∑ l ∈ S, energy τ A (z l)) -
    ((1/2)*(∑ l ∈ S,massSq τ (z l))-(1/2)*(∑ l ∈ S,(∫ x,z l x ∂τ)^2)) ≤
    K*Real.sqrt (defectFormValue τ A a)*Real.sqrt (energy τ A a) + D*(energy τ A a+(1+massSq τ a)^2)
  change (∑ l ∈ S, energy τ A (z l)) ≤ mixedEnergy τ A a f + D*energy τ A a at hSum
  change (∑ l ∈ S,massSq τ (z l)) = ∫ x,a x*f x ∂τ at hMs
  have hMean' : (∑ l ∈ S,(∫ x,z l x ∂τ)^2) ≤ (2*D)*(1+massSq τ a)^2 := by
    change (∑ l ∈ S,(∫ x,amplitudeMask χ j l (a x) ∂weighted ρ)^2) ≤ _
    exact hMean.trans_eq (by unfold D; ring)
  rw [hMs]
  linarith only [hCross,hMean',hSum]

end YauGap.Geometry
