module

public import Gap.Recovery.WeakClippedHilbertJet
public import Gap.Recovery.RadialDetector

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem radialDetector_norm_le_value (K : ℝ) (y : H) :
    ‖radialDetector K y‖ ≤ ‖y‖ := by
  by_cases h : y = 0
  · simp [h,radialDetector]
  simp only [radialDetector,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (stoppedLength_nonneg_le (norm_nonneg y)).1 (norm_nonneg y))]
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  exact (stoppedLength_nonneg_le (norm_nonneg y)).2

theorem radialDetector_fderiv_norm_le_two {K : ℝ} (hK : 0 < K) (y : H) :
    ‖fderiv ℝ (radialDetector K) y‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro w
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

/-- The clipped physical detector and the weak product-rule jet with
the actual derivative of the radial clipping map. -/
theorem weak_charge_clipped_jet {F : Amb n → H} {D : Amb n → Fin (n+2) → H}
    (hF : VolumeFixedHilbertHOne F D) {β : Amb n → ℝ} {dβ : Amb n → Amb n}
    (hβ : VolumeHOne β dβ) (hBox : ∀ᵐ x ∂round n,0 ≤ β x ∧ β x ≤ 1)
    {K : ℝ} (hK : 0 < K) :
    VolumeFixedHilbertHOne (fun x => β x • radialDetector K (F x))
      (fun x i => β x • fderiv ℝ (radialDetector K) (F x) (D x i)+
        ⟪dβ x,EuclideanSpace.basisFun (Fin (n+2)) ℝ i⟫_ℝ • radialDetector K (F x)) := by
  refine volumeFixedHilbertHOne_cutoff_comp hF hβ (by norm_num : (0:ℝ) ≤ 1)
    (hBox.mono fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2) (radialDetector_contDiff hK)
    (C := 2+(2*K)) (by positivity) ?_ ?_
  · intro x
    linarith only [radialDetector_norm_le hK x]
  · intro x
    linarith only [radialDetector_fderiv_norm_le_two (H := H) hK x,hK]

theorem weak_charge_clipped_jet_pointwise {β : ℝ} (hβ : 0 ≤ β) (dβ : Amb n)
    (F : H) (D : Fin (n+2) → H) {K : ℝ} (hK : 0 < K) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    ‖β • radialDetector K F‖^2 ≤ β^2*‖F‖^2 ∧
      (∑ i,‖β • fderiv ℝ (radialDetector K) F (D i)+⟪dβ,e i⟫_ℝ • radialDetector K F‖^2) ≤
        8*K^2*‖dβ‖^2+8*β^2*(∑ i,‖D i‖^2) := by
  intro e
  constructor
  · rw [norm_smul,Real.norm_of_nonneg hβ,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (radialDetector_norm_le_value K F) 2)
      (sq_nonneg _)
  have hPt (i : Fin (n+2)) :
      ‖β • fderiv ℝ (radialDetector K) F (D i)+⟪dβ,e i⟫_ℝ • radialDetector K F‖^2 ≤
        8*K^2*⟪dβ,e i⟫_ℝ^2+8*β^2*‖D i‖^2 := by
    let a := β • fderiv ℝ (radialDetector K) F (D i)
    let b := ⟪dβ,e i⟫_ℝ • radialDetector K F
    have hA : ‖a‖ ≤ (2*β)*‖D i‖ := by
      change ‖β • fderiv ℝ (radialDetector K) F (D i)‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hβ]
      exact (mul_le_mul_of_nonneg_left (((fderiv ℝ (radialDetector K) F).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (radialDetector_fderiv_norm_le_two hK _) (norm_nonneg _))) hβ).trans_eq (by ring)
    have hB : ‖b‖ ≤ (2*K)*|⟪dβ,e i⟫_ℝ| := by
      change ‖⟪dβ,e i⟫_ℝ • radialDetector K F‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (radialDetector_norm_le hK F) (abs_nonneg _)
    change ‖a+b‖^2 ≤ _
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    have ha := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
    simp only [mul_pow,sq_abs] at ha hb
    nlinarith only [h,ha,hb,sq_nonneg (‖a‖-‖b‖)]
  have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hPt i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hSum
  have hNorm : (∑ i,⟪dβ,e i⟫_ℝ^2) = ‖dβ‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_left dβ
  rwa [hNorm] at hSum

end YauGap.Recovery
