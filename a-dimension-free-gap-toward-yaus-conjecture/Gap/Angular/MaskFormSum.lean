module

public import Gap.Angular.MaskQuantitative

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem dyadic_integrated_derivatives_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a q : X → ℝ) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (hq : Integrable q μ) (hq0 : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hAll : ∀ l ∈ S, Integrable (fun x ↦ (deriv (amplitudeMask χ j l) (a x))^2*q x) μ) :
    (∑ l ∈ S, ∫ x, (deriv (amplitudeMask χ j l) (a x))^2*q x ∂μ) ≤
      (2*(4*(j : ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)))*∫ x, q x ∂μ := by
  rw [← integral_finsetSum S hAll, ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum S hAll) (hq.const_mul _)
  filter_upwards [hq0] with x hx
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_amplitudeMask_deriv_sq_bound hχ hL hsupp hc hj S (a x)) hx

theorem smooth_dyadic_mask_form_sum (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s : ℝ} (hs : 0 ≤ s)
    {χ : ℝ → ℝ} {L : NNReal} (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) (hc : ∀ u, |χ u| ≤ 1)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a) :
    let z l := amplitudeMaskGraph hχ hsupp hj l ha
    (∑ l ∈ S, (graphClipNorm p h s (z l))^2) ≤
      (2*(4*(j : ℝ)+1+5*(L : ℝ)^2/(j*(Real.log 2)^2)))*
        (graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2 := by
  let τ := weighted ρ
  let z l := amplitudeMaskGraph hχ hsupp hj l ha
  let φ l := amplitudeMask χ j l ∘ a
  let K := 4*(j : ℝ)+1
  let D := 5*(L : ℝ)^2/(j*(Real.log 2)^2)
  let C := 2*(K+D)
  have hφ (l : ℤ) : ContDiff ℝ ∞ (φ l) := (amplitudeMask_smooth hχ hsupp hj l).comp ha
  have hExpand {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
      (graphClipNorm p h s (smoothGraphMap n ⟨f,hf⟩))^2 =
        massSq τ f+energy τ A f+s*roundGradSq n f := by
    change (graphClipNorm p h s (smoothRoundH2 (round n) (round_support n) f hf))^2 = _
    rw [graphClipNorm_smooth hn p h s hf]
    unfold smoothFormNorm
    exact Real.sq_sqrt (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (h.2.2.1.energy_nonneg _)) (mul_nonneg hs (integral_nonneg fun _ ↦ sq_nonneg _)))
  have hForm (l : ℤ) : (graphClipNorm p h s (z l))^2 =
      massSq τ (φ l)+energy τ A (φ l)+s*roundGradSq n (φ l) := hExpand (hφ l)
  have hMass : (∑ l ∈ S, massSq τ (φ l)) ≤ C*massSq τ a := by
    let f := amplitudeMaskAggregate χ j S ∘ a
    have hf : ContDiff ℝ ∞ f := (amplitudeMaskAggregate_smooth hχ hsupp hj S).comp ha
    have hm := smooth_dyadic_mask_mass_sum h hχ hsupp hj S ha
    change (∑ l ∈ S, massSq τ (φ l)) = ∫ x, a x*f x ∂τ at hm
    rw [hm]
    have hB := Real.sqrt_le_sqrt (maskAggregate_mass_sq_bound h hχ hsupp hc hj S ha)
    have hk : 0 ≤ K := by unfold K; positivity
    change Real.sqrt (massSq τ f) ≤ Real.sqrt (K^2*massSq τ a) at hB
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk] at hB
    have hA0 : 0 ≤ massSq τ a := integral_nonneg fun _ ↦ sq_nonneg _
    calc
      _ ≤ Real.sqrt (massSq τ a)*Real.sqrt (massSq τ f) :=
        (le_abs_self _).trans (stress_integral_mul_abs_le h.2.2.1 ha.continuous hf.continuous)
      _ ≤ Real.sqrt (massSq τ a)*(K*Real.sqrt (massSq τ a)) :=
        mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)
      _ = K*(Real.sqrt (massSq τ a))^2 := by ring
      _ = K*massSq τ a := by rw [Real.sq_sqrt hA0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have hD : 0 ≤ D := by unfold D; positivity
        unfold C
        linarith only [hk,hD]) hA0
  have hStress : (∑ l ∈ S, energy τ A (φ l)) ≤ C*energy τ A a := by
    let q x := ⟪A x (gradient a x),gradient a x⟫_ℝ
    have hGrad (l : ℤ) (x : Amb n) : gradient (φ l) x =
        deriv (amplitudeMask χ j l) (a x) • gradient a x :=
      ambient_gradient_chain (ha.differentiable (by simp))
        ((amplitudeMask_smooth hχ hsupp hj l).differentiable (by simp)) x
    have hExpr (l : ℤ) (x : Amb n) : ⟪A x (gradient (φ l) x),gradient (φ l) x⟫_ℝ =
        (deriv (amplitudeMask χ j l) (a x))^2*q x := by
      rw [hGrad,map_smul,real_inner_smul_left,real_inner_smul_right]
      unfold q
      ring
    have hI {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
        Integrable (fun x ↦ ⟪A x (gradient f x),gradient f x⟫_ℝ) τ :=
      h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient hf).continuous).inner
        (contDiff_gradient hf).continuous)
    have hA (l : ℤ) : Integrable (fun x ↦ (deriv (amplitudeMask χ j l) (a x))^2*q x) τ := by
      simp_rw [← hExpr]
      exact hI (hφ l)
    have hQ : ∀ᵐ x ∂τ, 0 ≤ q x := h.2.2.1.2.2.2.1.mono fun x hx ↦ hx.2.2.1 _
    simp only [energy,hExpr]
    exact dyadic_integrated_derivatives_bound τ a q hχ hL hsupp hc hj S (hI ha) hQ (fun l _ ↦ hA l)
  have hVolume : (∑ l ∈ S, roundGradSq n (φ l)) ≤ C*roundGradSq n a := by
    let q x := ‖gradS a x‖^2
    have hGrad (l : ℤ) (x : Amb n) : gradS (φ l) x =
        deriv (amplitudeMask χ j l) (a x) • gradS a x :=
      congrFun (round_gradient_chain (ha.differentiable (by simp))
        ((amplitudeMask_smooth hχ hsupp hj l).differentiable (by simp))) x
    have hExpr (l : ℤ) (x : Amb n) : ‖gradS (φ l) x‖^2 =
        (deriv (amplitudeMask χ j l) (a x))^2*q x := by
      rw [hGrad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have hI {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
        Integrable (fun x ↦ ‖gradS f x‖^2) (round n) :=
      (isotropic_round_stress hn).integrable ((contDiff_gradS hf).continuous.norm.pow 2)
    have hA (l : ℤ) : Integrable (fun x ↦ (deriv (amplitudeMask χ j l) (a x))^2*q x) (round n) := by
      simp_rw [← hExpr]
      exact hI (hφ l)
    simp only [roundGradSq,hExpr]
    exact dyadic_integrated_derivatives_bound (round n) a q hχ hL hsupp hc hj S (hI ha)
      (Eventually.of_forall fun x ↦ sq_nonneg ‖gradS a x‖) (fun l _ ↦ hA l)
  change (∑ l ∈ S, (graphClipNorm p h s (z l))^2) ≤ C*(graphClipNorm p h s (smoothGraphMap n ⟨a,ha⟩))^2
  simp only [hForm,hExpand ha,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hMass,hStress,mul_le_mul_of_nonneg_left hVolume hs]

end YauGap.Selection
