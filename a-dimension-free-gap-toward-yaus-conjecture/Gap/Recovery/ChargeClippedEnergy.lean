module

public import Gap.Recovery.ChargeClippedCancellation
public import Gap.Recovery.LocalChargeSeparation

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint InnerProductSpace Moving
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem radialDetector_norm_le_input {K : ℝ} (y : V) :
    ‖radialDetector K y‖ ≤ ‖y‖ := by
  by_cases h : y = 0
  · simp [h,radialDetector]
  simp only [radialDetector,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (stoppedLength_nonneg_le (norm_nonneg y)).1 (norm_nonneg y))]
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  exact (stoppedLength_nonneg_le (norm_nonneg y)).2

private theorem radialDetector_derivative_norm_le_twice {K : ℝ} (hK : 0 < K) (y w : V) :
    ‖fderiv ℝ (radialDetector K) y w‖ ≤ 2*‖w‖ := by
  by_cases hy : y = 0
  · subst y
    rw [radialDetector_derivative_at_zero hK,ContinuousLinearMap.id_apply]
    linarith only [norm_nonneg w]
  rw [radialDetector_fderiv_nonzero K hy]
  let u := ‖y‖⁻¹ • y
  let a := stoppedLength K ‖y‖ / ‖y‖
  let b := stopDerivative K ‖y‖
  have hy₀ := norm_pos_iff.mpr hy
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hy₀.ne']
  have ha₀ : 0 ≤ a := div_nonneg (stoppedLength_nonneg_le hy₀.le).1 hy₀.le
  have ha₁ : a ≤ 1 := (div_le_one hy₀).2 (stoppedLength_nonneg_le hy₀.le).2
  have hb : |b-a| ≤ 1 := abs_le.mpr ⟨by linarith only [ha₁,stopDerivative_nonneg K ‖y‖],
    by linarith only [ha₀,stopDerivative_le_one K ‖y‖]⟩
  have hW : ‖rankOne ℝ u u w‖ ≤ ‖w‖ := by
    rw [rankOne_apply,norm_smul,Real.norm_eq_abs,hu,mul_one]
    have h := abs_real_inner_le_norm u w
    rwa [hu,one_mul] at h
  change ‖a • w + (b-a) • rankOne ℝ u u w‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha₀,Real.norm_eq_abs]
  have h₁ := mul_le_of_le_one_left (norm_nonneg w) ha₁
  have h₂ := (mul_le_of_le_one_left (norm_nonneg (rankOne ℝ u u w)) hb).trans hW
  linarith only [h₁,h₂]

variable {n : ℕ}

/-- Clipping the local subtraction preserves its mass and costs at most
one squared clipping radius times the cutoff's gradient energy. -/
theorem clipped_charge_field_pointwise
    {β : Amb n → ℝ} {v : Amb n → V} (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v)
    {K : ℝ} (hK : 0 < K) {x : Amb n} (hβ₀ : 0 ≤ β x) :
    let Y := fun y => β y • radialDetector K (v y)
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    ‖Y x‖^2 ≤ β x^2*‖v x‖^2 ∧
      (∑ i, ‖fderiv ℝ Y x (proj x (e i))‖^2) ≤
        8*K^2*‖gradS β x‖^2 + 8*β x^2*(∑ i,‖fderiv ℝ v x (proj x (e i))‖^2) := by
  let Y := fun y => β y • radialDetector K (v y)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  refine ⟨?_,?_⟩
  · change ‖β x • radialDetector K (v x)‖^2 ≤ _
    rw [norm_smul,Real.norm_of_nonneg hβ₀,mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (radialDetector_norm_le_input (K := K) (v x)) 2) (sq_nonneg _)
  have hPoint (w : Amb n) : ‖fderiv ℝ Y x (proj x w)‖^2 ≤
      8*K^2*⟪gradS β x,w⟫_ℝ^2 + 8*β x^2*‖fderiv ℝ v x (proj x w)‖^2 := by
    have hd₁ := ((hβ.differentiable (by simp) x).hasFDerivAt.smul
      (((radialDetector_contDiff hK).differentiable (by simp) (v x)).hasFDerivAt.comp x
        (hv.differentiable (by simp) x).hasFDerivAt)).fderiv
    let a := fderiv ℝ β x (proj x w) • radialDetector K (v x)
    let b := β x • fderiv ℝ (radialDetector K) (v x) (fderiv ℝ v x (proj x w))
    have hL : fderiv ℝ Y x (proj x w) = a+b := by
      change fderiv ℝ (β • (radialDetector K ∘ v)) x (proj x w) = a+b
      rw [hd₁]
      change b+a=a+b
      exact add_comm _ _
    have hA : ‖a‖ ≤ (2*K)*|⟪gradS β x,w⟫_ℝ| := by
      have he : fderiv ℝ β x (proj x w) = ⟪gradS β x,w⟫_ℝ := by
        rw [gradS,proj_inner_swap,inner_gradient_left]
      rw [show a = fderiv ℝ β x (proj x w) • radialDetector K (v x) from rfl,
        norm_smul,Real.norm_eq_abs,he,mul_comm]
      exact mul_le_mul_of_nonneg_right (radialDetector_norm_le hK _) (abs_nonneg _)
    have hB : ‖b‖ ≤ 2*β x*‖fderiv ℝ v x (proj x w)‖ := by
      unfold b
      rw [norm_smul,Real.norm_of_nonneg hβ₀]
      exact (mul_le_mul_of_nonneg_left (radialDetector_derivative_norm_le_twice hK _ _) hβ₀).trans_eq (by ring)
    rw [hL]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    have ha := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
    rw [mul_pow,sq_abs] at ha
    nlinarith only [h,ha,hb,sq_nonneg (‖a‖-‖b‖)]
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (n+2)) _ => hPoint (e i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hSum
  have hGrad : (∑ i, ⟪gradS β x,e i⟫_ℝ^2)=‖gradS β x‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_left (gradS β x)
  rw [hGrad] at hSum
  exact hSum

end YauGap.Recovery
