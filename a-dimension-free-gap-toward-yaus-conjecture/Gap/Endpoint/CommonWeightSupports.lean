module

public import Gap.Endpoint.ActivationCutoffs
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal

/-- The order-and-tail sum of positive fourth-power obstacles in (P:9).
Signs can be included in the finite tail-index type. -/
def commonObstacleWeight {Ω ι : Type*} (orders : Finset ℕ) (tail : ℕ → Finset ι)
    (coeff threshold : ℕ → ℝ) (obstacle : ℕ → ι → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ j ∈ orders, coeff j * ∑ i ∈ tail j, max (obstacle j i x - threshold j) 0 ^ 4

/-- Every input and derivative support in a fixed order lies on a common
positive level of the same summed weight. No bound depends on the number of
other orders or indices included in the sum. -/
theorem commonObstacleWeight_support_lower
    {Ω ι : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    (orders : Finset ℕ) (tail : ℕ → Finset ι)
    (coeff threshold : ℕ → ℝ) (obstacle : ℕ → ι → Ω → ℝ)
    (hc : ∀ j ∈ orders, 0 ≤ coeff j) {j : ℕ} (hj : j ∈ orders) {i : ι} (hi : i ∈ tail j)
    (hθ : 0 ≤ threshold j) (hObstacle : Continuous (obstacle j i)) :
    let G := fun x => max (obstacle j i x - 2 * threshold j) 0
    ∀ x ∈ tsupport G ∪ tsupport (fderiv ℝ G),
      coeff j * threshold j ^ 4 ≤ commonObstacleWeight orders tail coeff threshold obstacle x := by
  let G := fun x => max (obstacle j i x - 2 * threshold j) 0
  change ∀ x ∈ tsupport G ∪ tsupport (fderiv ℝ G), _
  classical
  have hSub : tsupport G ⊆ {x | 2 * threshold j ≤ obstacle j i x} := by
    apply closure_minimal
    · intro x hx
      change max (obstacle j i x - 2 * threshold j) 0 ≠ 0 at hx
      change 2 * threshold j ≤ obstacle j i x
      by_contra! h
      exact hx (max_eq_right (by linarith))
    · exact isClosed_le continuous_const hObstacle
  intro x hx
  have hPos : 2 * threshold j ≤ obstacle j i x := hSub
    (hx.elim id (fun hd => tsupport_fderiv_subset ℝ hd))
  have hOne : threshold j ^ 4 ≤ max (obstacle j i x - threshold j) 0 ^ 4 := by
    apply pow_le_pow_left₀ hθ
    exact le_max_of_le_left (by linarith)
  have hsum : max (obstacle j i x - threshold j) 0 ^ 4 ≤
      ∑ k ∈ tail j, max (obstacle j k x - threshold j) 0 ^ 4 :=
    Finset.single_le_sum (fun k _ => pow_nonneg (le_max_right (obstacle j k x - threshold j) 0) _) hi
  calc
    coeff j * threshold j ^ 4 ≤ coeff j * max (obstacle j i x - threshold j) 0 ^ 4 :=
      mul_le_mul_of_nonneg_left hOne (hc j hj)
    _ ≤ coeff j * ∑ k ∈ tail j, max (obstacle j k x - threshold j) 0 ^ 4 :=
      mul_le_mul_of_nonneg_left hsum (hc j hj)
    _ ≤ commonObstacleWeight orders tail coeff threshold obstacle x := by
      unfold commonObstacleWeight
      apply Finset.single_le_sum _ hj
      intro k hk
      apply mul_nonneg (hc k hk)
      exact Finset.sum_nonneg fun l _ => pow_nonneg (le_max_right (obstacle k l x - threshold k) 0) _

/-- The activated probability density is dominated by the restricted
common weight, with the reciprocal of its positive level on the support. -/
theorem activated_law_le_restricted_weight {Ω : Type*} [MeasurableSpace Ω]
    (τ : Measure Ω) {u W : Ω → ℝ} (hW : Measurable W)
    {band : Set Ω} (hBand : MeasurableSet band) {level : ℝ} (hLevel : 0 < level)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hSupport : ∀ x, u x ≠ 0 → x ∈ band ∧ level ≤ W x) :
    τ.withDensity (fun x => ENNReal.ofReal (u x ^ 2)) ≤
      ENNReal.ofReal level⁻¹ • ((τ.restrict band).withDensity (fun x => ENNReal.ofReal (W x))) := by
  rw [← withDensity_indicator hBand,
    ← withDensity_smul _ (hW.ennreal_ofReal.indicator hBand)]
  apply withDensity_mono
  apply Eventually.of_forall
  intro x
  by_cases h : u x = 0
  · simp [h]
  · have hb := hSupport x h
    change ENNReal.ofReal (u x ^ 2) ≤ ENNReal.ofReal level⁻¹ *
      band.indicator (fun y => ENNReal.ofReal (W y)) x
    rw [indicator_of_mem hb.1, ← ENNReal.ofReal_mul (inv_nonneg.mpr hLevel.le)]
    apply ENNReal.ofReal_le_ofReal
    calc
      u x ^ 2 ≤ 1 := pow_le_one₀ (hu x).1 (hu x).2
      _ = level⁻¹ * level := (inv_mul_cancel₀ hLevel.ne').symm
      _ ≤ level⁻¹ * W x := mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr hLevel.le)

end YauGap.Endpoint
