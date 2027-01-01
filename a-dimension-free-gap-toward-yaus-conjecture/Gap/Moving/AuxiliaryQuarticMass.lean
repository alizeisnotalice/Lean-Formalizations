module

public import Gap.Moving.BandHeatPair
public import Gap.Moving.HeatErrorMoments

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff ENNReal

namespace YauGap.Moving

/-- The true auxiliary quartic source has a mass budget with no volume
density or ellipticity constants. -/
theorem auxiliary_quartic_mass {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {θ C M K l : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hl : 0 < l)
    (hlθ : 0 ≤ θ-2*l) (f : Lp ℝ 2 (weighted ρ))
    (hfM : ∀ᵐ y ∂weighted ρ, |f y| ≤ M) (hfK : ‖f‖^2 ≤ K) :
    let τ := weighted ρ
    let R := auxiliaryQuartic C l p (intrinsicAuxiliaryGraph hn p pair hθ |f| l)
    Integrable R τ ∧ (∫ y, R y ∂τ) ≤ C*l^4*M^2*K := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let Q := intrinsicAuxiliaryGraph hn p pair hθ |f| l
  let V := weightedH2Value p Q
  let R := auxiliaryQuartic C l p Q
  have hfM' : ∀ᵐ y ∂τ, (|f| : Lp ℝ 2 τ) y ≤ M := by
    filter_upwards [Lp.coeFn_abs f,hfM] with y he hfy
    exact he.trans_le hfy
  have hV := intrinsicAuxiliaryGraph_bounded hn p pair hθ (abs_nonneg f) hfM' l
  have hRi : Integrable R τ := (obstacleWeight_integrable p pair Q 0 M (hV.mono fun _ hx => hx.2)).const_mul _
  have hC₀ : 0 ≤ C*l^4*M^2 := by positivity
  have hMass : (∫ y, R y ∂τ) ≤ C*l^4*M^2*‖V‖^2 := by
    have hVint := L2.integrable_inner (𝕜 := ℝ) V V
    have he : (∫ y, (V y)^2 ∂τ) = ‖V‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [Real.inner_apply,pow_two])
    rw [← he,← integral_const_mul]
    have hInt : Integrable (fun y => (C*l^4*M^2)*(V y)^2) τ := by
      apply (hVint.const_mul (C*l^4*M^2)).congr
      exact ae_of_all _ fun x => by dsimp only; rw [Real.inner_apply,pow_two (V x)]
    apply integral_mono_ae hRi hInt
    filter_upwards [hV] with y hy
    change C*l^4*(max (V y-0) 0)^4 ≤ C*l^4*M^2*(V y)^2
    rw [sub_zero,max_eq_left hy.1,show (V y)^4=(V y)^2*(V y)^2 by ring,
      show C*l^4*M^2*(V y)^2 = (C*l^4)*(M^2*(V y)^2) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.1 hy.2 2) (sq_nonneg (V y)))
      (mul_nonneg hC (pow_nonneg hl.le 4))
  exact ⟨hRi,hMass.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (intrinsicAuxiliaryGraph_contracts hn p pair hθ f hlθ) _).trans hfK) hC₀)⟩

end YauGap.Moving
