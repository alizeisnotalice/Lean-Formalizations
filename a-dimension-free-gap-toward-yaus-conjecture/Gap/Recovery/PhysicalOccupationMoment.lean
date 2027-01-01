module

public import Gap.Recovery.OccupationQuadrature
public import Gap.Recovery.DyadicOccupation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Endpoint Selection
open scoped ENNReal ContDiff Interval

variable {n : ℕ}

/-- The second moment of a partition occupation on the physical sphere
is controlled by its actual positive heat primitive plus a vanishing
quadrature allowance. -/
theorem actual_finiteOccupation_sq (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {B ε : ℝ} (_hB : 0 ≤ B) (hε : 0 < ε)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l f x.1 ≤ B) :
    ∃ γ > 0, ∀ {δ : ℝ}, 0 < δ → δ < γ → ∀ N : ℕ, (N:ℝ)*δ = l →
      ∀ x : RoundSupport n,
        (∫⁻ p, (finiteOccupation roundPullback (fun y : RoundSupport n => ENNReal.ofReal (f y.1))
          (ENNReal.ofReal δ) N p x)^2 ∂finiteIncrementLaw (tensorHeatLaw n hn δ.toNNReal) N) ≤
          2*(ENNReal.ofReal (B+ε))^2 := by
  obtain ⟨γ,hγ,hRect⟩ := actual_round_heat_quadrature_uniform hn hl hf (div_pos hε hl)
  refine ⟨γ,hγ,?_⟩
  intro δ hd hdγ N hN x
  let F := fun y : RoundSupport n => ENNReal.ofReal (f y.1)
  let μ := tensorHeatLaw n hn δ.toNNReal
  let C := ENNReal.ofReal (B+ε)
  have hF : Measurable F := (hf.continuous.comp continuous_subtypeVal).measurable.ennreal_ofReal
  have hMean (m : ℕ) (hm : m ≤ N) (y : RoundSupport n) :
      (∫⁻ p, finiteOccupation roundPullback F (ENNReal.ofReal δ) m p y ∂finiteIncrementLaw μ m) ≤ C := by
    rw [actual_finiteOccupation_mean hn hd hf hf₀]
    have hPos (j : ℕ) : 0 ≤ heatApply (Heat.kernel n) ((j:ℝ)*δ) f y.1 :=
      actual_heat_slice_nonneg hn hf₀ (mul_nonneg (by positivity) hd.le) y
    have hSub : Finset.range m ⊆ Finset.range N := fun j hj =>
      Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hm)
    have hU (g : ℕ → ℝ≥0∞) : (∑ j ∈ Finset.range m, g j) ≤ ∑ j ∈ Finset.range N, g j := by
      exact Finset.sum_le_sum_of_subset hSub
    apply (hU _).trans
    simp_rw [← ENNReal.ofReal_mul hd.le]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hd.le (hPos j))]
    apply ENNReal.ofReal_le_ofReal
    have hj := hRect hd hdγ N hN.le y
    rw [hN, mul_div_cancel₀ _ hl.ne'] at hj
    have hS := (abs_le.mp hj).2
    linarith only [hS, hJ y]
  apply (finiteOccupation_squared_bound μ (roundPullback_measurable n) hF _ C N hMean N le_rfl x).trans
  change _ ≤ 2*C^2
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_right (hMean N le_rfl x) _

/-- The actual dyadic rotation process carries this same occupation
estimate on the probability space that carries its displacement maximum. -/
theorem actual_dyadicOccupation_sq (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hJ : ∀ x : RoundSupport n, Endpoint.roundHeatPrimitive n l f x.1 ≤ B) :
    ∃ γ > 0, ∀ m : ℕ, dyadicStepSize m l < γ → ∀ x : RoundSupport n,
      (∫⁻ p, (finiteOccupation roundPullback (fun y : RoundSupport n => ENNReal.ofReal (f y.1))
        (ENNReal.ofReal (dyadicStepSize m l)) (dyadicStepCount m) (dyadicFlatten m p) x)^2
        ∂dyadicRotationLaw (roundRotationHeatLaw n hn).law m l) ≤ 2*(ENNReal.ofReal (B+ε))^2 := by
  obtain ⟨γ,hγ,hOcc⟩ := actual_finiteOccupation_sq hn hl hf hf₀ hB hε hJ
  refine ⟨γ,hγ,?_⟩
  intro m hm x
  let δ := dyadicStepSize m l
  let μ := tensorHeatLaw n hn δ.toNNReal
  let F := fun y : RoundSupport n => ENNReal.ofReal (f y.1)
  let g := fun p => (finiteOccupation roundPullback F (ENNReal.ofReal δ) (dyadicStepCount m) p x)^2
  have hF : Measurable F := (hf.continuous.comp continuous_subtypeVal).measurable.ennreal_ofReal
  have hg : Measurable g := ((finiteOccupation_measurable (roundPullback_measurable n)
    hF (ENNReal.ofReal δ) (dyadicStepCount m)).comp (measurable_id.prodMk measurable_const)).pow_const 2
  rw [dyadicRotationLaw_eq_equalLaw]
  change (∫⁻ p, g (dyadicFlatten m p) ∂dyadicEqualLaw μ m) ≤ _
  rw [← lintegral_map hg (dyadicFlatten_measurable m), (dyadicFlatten_measurePreserving μ m).map_eq]
  exact hOcc (dyadicStepSize_pos m hl) hm (dyadicStepCount m) (dyadicStepCount_mul_size m l) x

end YauGap.Recovery
