module

public import Gap.Endpoint.WeightedCoefficientErrorAE
public import Gap.Endpoint.ResponseGradientLaw

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped ContDiff ENNReal Topology

theorem coefficient_norm_le {W : Type*} [NormedAddCommGroup W]
    {lo hi : ℝ} {D₀ : ℝ → W} {L : NNReal}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi)
    (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi) (x : ℝ) :
    ‖D₀ x‖ ≤ (L:ℝ)*hi := by
  have h₀ : D₀ 0 = 0 := by
    by_contra h
    exact hLo.not_ge (hSupport 0 h).1
  by_cases hx : D₀ x = 0
  · simpa only [hx,norm_zero] using mul_nonneg (show (0:ℝ) ≤ L by positivity) hHi
  have hLip := hL.dist_le_mul x 0
  rw [h₀,dist_zero_right,Real.dist_eq,sub_zero,abs_of_nonneg
    (hLo.le.trans (hSupport x hx).1)] at hLip
  exact hLip.trans (mul_le_mul_of_nonneg_left (hSupport x hx).2 (by positivity))

/-- The full gradient law of the selected response has bounded mass.
Its two energy components retain their common normalization. -/
theorem selected_responseGradientLaw_total (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) :
    ∀ᶠ k in atTop, responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k) univ ≤ 3 := by
  have hDef := (selected_response_defects_tendsto I r).2.1.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)
  have hGrad := (selected_central_gradient_tendsto I r).eventually_lt_const
    (by norm_num : (1:ℝ) < 2)
  filter_upwards [hDef,hGrad] with k hD hG
  let n := (I k).dim
  let h := (I k).pair
  let hn : 0 < n := by have := (I k).dim_ge; omega
  let τ := weighted (I k).ρ
  let a := r.a k
  have hVar : variance τ a = 1 := by
    rw [h.2.2.1.variance_eq (r.smooth k).2.1.continuous,(r.centered k).2.1,r.unit_mass k]
    norm_num
  have hEn : energy τ (I k).A a ≤ 3/4 := by
    unfold defectFormValue at hD
    change energy τ (I k).A a-(1/2)*variance τ a < 1/4 at hD
    rw [hVar] at hD
    linarith only [hD]
  rw [responseGradientLaw_apply hn h (r.scale_pos k).le (r.smooth k).2.1 MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have ht : energy τ (I k).A a+r.s k*(∫ x, ‖gradS a x‖^2 ∂round n) ≤ 3 := by
    change r.s k*(∫ x, ‖gradS a x‖^2 ∂round n) < 2 at hG
    linarith only [hEn,hG]
  exact (ENNReal.ofReal_le_ofReal ht).trans_eq (by norm_num)

variable {X W ι : Type*} [MeasurableSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The (10.13) log-time coefficient budget with the original gradient law,
using only its measured exceptional set and bounded overlap. The same
estimate applies for every fixed smooth compactly supported phase. -/
theorem squared_coefficient_bracket (ν : Measure X) [SFinite ν] (time : Measure ℝ) [SFinite time] (I : Finset ι)
    (weight : ι → ℝ → X → ℝ≥0∞) (f F H : ι → X → ℝ) {D₀ : ℝ → W} {ζ : ℝ → ℝ}
    {L : NNReal} {lo hi tol : ℝ} {overlap : ℝ≥0∞} {S : Set X}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi) (_hTol : 0 ≤ tol)
    (hζ : ∀ y, |ζ y| ≤ 1) (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hS : MeasurableSet S) (hMass : ν S ≤ ENNReal.ofReal tol) (hν : ν univ ≤ 3)
    (hGood : ∀ᵐ x ∂ν, x ∉ S → ∀ i ∈ I, ‖D₀ (f i x)-ζ (H i x) • D₀ (F i x)‖ ≤ tol)
    (hW : ∀ i ∈ I, Measurable (Function.uncurry (weight i)))
    (hOver : ∀ᵐ x ∂ν, ∑ i ∈ I, ∫⁻ t, weight i t x ∂time ≤ overlap) :
    (∑ i ∈ I, ∫⁻ t, ∫⁻ x, weight i t x *
      ENNReal.ofReal (‖D₀ (f i x)-ζ (H i x) • D₀ (F i x)‖^2) ∂ν ∂time) ≤
      overlap*(ENNReal.ofReal ((2*(L:ℝ)*hi)^2)*ENNReal.ofReal tol + ENNReal.ofReal (tol^2)*3) := by
  let err i (_ : ℝ) x := ENNReal.ofReal (‖D₀ (f i x)-ζ (H i x) • D₀ (F i x)‖^2)
  let large := ENNReal.ofReal ((2*(L:ℝ)*hi)^2)
  let small := ENNReal.ofReal (tol^2)
  have hLge : ∀ᵐ x ∂ν, ∀ i ∈ I, ∀ t, weight i t x ≠ 0 → err i t x ≤ large := by
    apply Eventually.of_forall
    intro x i _ t _
    have h₁ := coefficient_norm_le hL hLo hHi hSupport (f i x)
    have h₂ := coefficient_norm_le hL hLo hHi hSupport (F i x)
    have h₃ : ‖ζ (H i x) • D₀ (F i x)‖ ≤ (L:ℝ)*hi := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hζ _)).trans h₂
    have hh : ‖D₀ (f i x)-ζ (H i x) • D₀ (F i x)‖ ≤ 2*(L:ℝ)*hi :=
      (norm_sub_le _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hh 2)
  have hSm : ∀ᵐ x ∂ν, x ∉ S → ∀ i ∈ I, ∀ t, weight i t x ≠ 0 → err i t x ≤ small :=
    hGood.mono fun _ hx hX i hi _ _ => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (hx hX i hi) 2)
  exact (weighted_coefficient_error_of_bad_set_ae ν I time weight err hS hW hLge hSm hOver).trans
    (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hMass)
      (mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans hν))))

end YauGap.Endpoint
