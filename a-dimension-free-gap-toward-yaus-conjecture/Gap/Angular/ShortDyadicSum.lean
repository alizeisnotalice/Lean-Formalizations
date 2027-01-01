module

public import Gap.Angular.CommonShortNormalTimeBound

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace YauGap.Geometry

/-- A finite geometric triangle estimate. The cost is the ordinary
weighted squared norm, not the square of a sum of unweighted masses. -/
theorem short_dyadic_weighted_sq {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N,u j‖^2 ≤ (1-b)⁻¹*(∑ j ∈ Finset.range N,‖u j‖^2/b^j) := by
  let q := fun j : ℕ => Real.sqrt (b^j)
  have hq (j : ℕ) : 0 < q j := Real.sqrt_pos.mpr (pow_pos hb _)
  have hqs (j : ℕ) : (q j)^2 = b^j := Real.sq_sqrt (pow_nonneg hb.le _)
  have hV : (∑ j ∈ Finset.range N,‖u j‖) =
      ∑ j ∈ Finset.range N,q j*(‖u j‖/q j) := by
    apply Finset.sum_congr rfl
    intro j hj
    field_simp [(hq j).ne']
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) q (fun j => ‖u j‖/q j)
  rw [←hV] at hC
  simp_rw [hqs,div_pow,hqs] at hC
  have hG : (∑ j ∈ Finset.range N,b^j) ≤ (1-b)⁻¹ := by
    have H := (summable_geometric_of_lt_one hb.le hb₁).sum_le_tsum (Finset.range N) (fun i _ => pow_nonneg hb.le i)
    rwa [tsum_geometric_of_lt_one hb.le hb₁] at H
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (hC.trans ?_)
  exact mul_le_mul_of_nonneg_right hG (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (pow_nonneg hb.le _))

/-- Geometric summation after positive integration in the *same*
physical law. No measurability of limiting traces is used here. -/
theorem short_dyadic_integral_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure X}
    (u : ℕ → X → E) (hU : ∀ j, Measurable (fun x => ‖u j x‖))
    (w : X → ℝ) (hm : Measurable w) (hw : ∀ x, 0 ≤ w x)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) {A : ℝ≥0∞}
    (hB : ∀ j,(∫⁻ x,ENNReal.ofReal (w x*‖u j x‖^2) ∂μ) ≤ A*ENNReal.ofReal ((b^2)^j)) (N : ℕ) :
    (∫⁻ x,ENNReal.ofReal (w x*‖∑ j ∈ Finset.range N,u j x‖^2) ∂μ) ≤
      A*ENNReal.ofReal ((1-b)⁻¹)^2 := by
  let C := (1-b)⁻¹
  let a := fun j x => ENNReal.ofReal (w x*‖u j x‖^2)
  have hC : 0 ≤ C := inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)
  have hA (j : ℕ) : Measurable (a j) := (hm.mul ((hU j).pow_const 2)).ennreal_ofReal
  have hV (j : ℕ) :
      ENNReal.ofReal ((b^j)⁻¹)*(∫⁻ x,a j x ∂μ) ≤ A*ENNReal.ofReal (b^j) := by
    refine (mul_le_mul_right (hB j) _).trans_eq ?_
    rw [mul_comm (ENNReal.ofReal ((b^j)⁻¹)),mul_assoc A,←ENNReal.ofReal_mul (pow_nonneg (sq_nonneg b) _)]
    congr 1
    rw [←pow_mul,show (2*j:ℕ)=j*2 by omega,pow_mul]
    field_simp
  have hPoint (x : X) : ENNReal.ofReal (w x*‖∑ j ∈ Finset.range N,u j x‖^2) ≤
      ENNReal.ofReal C*(∑ j ∈ Finset.range N, ENNReal.ofReal ((b^j)⁻¹)*a j x) := by
    have h := mul_le_mul_of_nonneg_left (short_dyadic_weighted_sq (fun j=>u j x) hb hb₁ N) (hw x)
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [mul_left_comm,ENNReal.ofReal_mul hC,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (hw x) (div_nonneg (sq_nonneg _) (pow_nonneg hb.le _)))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    unfold a
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hb.le _))]
    congr 1
    ring
  calc
    _≤∫⁻ x,ENNReal.ofReal C*(∑ j ∈ Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*a j x) ∂μ := lintegral_mono hPoint
    _=ENNReal.ofReal C*(∑ j ∈ Finset.range N,ENNReal.ofReal ((b^j)⁻¹)*(∫⁻ x,a j x ∂μ)) := by
      have hmj (j : ℕ) : Measurable (fun x : X => ENNReal.ofReal ((b^j)⁻¹)*a j x) := measurable_const.mul (hA j)
      have hmS : Measurable (fun x : X => ∑ j ∈ Finset.range N, ENNReal.ofReal ((b^j)⁻¹)*a j x) := Finset.measurable_sum _ (fun j _ => hmj j)
      rw [lintegral_const_mul _ hmS,lintegral_finsetSum _ (fun j _=>hmj j)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [lintegral_const_mul _ (hA j)]
    _≤ENNReal.ofReal C*(∑ j ∈ Finset.range N,A*ENNReal.ofReal (b^j)) := mul_le_mul_right (Finset.sum_le_sum (fun j _=>hV j)) _
    _≤_ := by
      rw [←Finset.mul_sum,←ENNReal.ofReal_sum_of_nonneg (fun j _=>pow_nonneg hb.le _)]
      have hG := (summable_geometric_of_lt_one hb.le hb₁).sum_le_tsum (Finset.range N) (fun i _=>pow_nonneg hb.le i)
      rw [tsum_geometric_of_lt_one hb.le hb₁] at hG
      exact (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hG) A) _).trans_eq (by unfold C; ring)

end YauGap.Geometry
