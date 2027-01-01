module

public import Gap.Endpoint.TransferWedge
public import Gap.Endpoint.TangentMultiplier
public import Gap.Geometry.TensorGradientTrace

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

private def bivectorBaseCLM (n : ℕ) :
    Amb n →L[ℝ] Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n :=
  ((Real.sqrt 2)⁻¹ •
    (TensorProduct.mkL ℝ (Amb n) (Amb n) - (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)).comp
      ((Real.sqrt (n : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Amb n))

private theorem bivectorBaseCLM_apply (n : ℕ) (x v : Amb n) :
    bivectorBaseCLM n x v = sphereBivector n x v := rfl

private theorem sphereBivector_radial (n : ℕ) (x : Amb n) : sphereBivector n x x = 0 := by
  rw [sphereBivector,bivector_smul_left]
  simp [bivector]

/-- The derivative of the actual bivector field from a tangent vector keeps
the covariant derivative and the derivative of the radial slot. -/
theorem round_bivector_field_derivative (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    fderiv ℝ (fun y => sphereBivector n y (Y y)) x (proj x v) =
      sphereBivector n x (covD Y x v)+sphereBivector n (proj x v) (Y x) := by
  let L := bivectorBaseCLM n
  change fderiv ℝ (fun y => L y (Y y)) x (proj x v) = _
  have hf := ((L.hasFDerivAt).clm_apply ((hY.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [hf]
  change L x (fderiv ℝ Y x (proj x v)) + L (proj x v) (Y x) = _
  rw [bivectorBaseCLM_apply n (proj x v), ← bivectorBaseCLM_apply n x]
  have h := DFunLike.congr_fun (round_tangent_derivative_ambient_split hn hY hTan hx) v
  change fderiv ℝ Y x (proj x v) =
    covD Y x v - (n : ℝ)⁻¹ • (rankOne ℝ x (Y x)) v at h
  rw [h,map_sub,map_smul,rankOne_apply,map_smul,bivectorBaseCLM_apply n x x,sphereBivector_radial,
    smul_zero,smul_zero,sub_zero]

/-- A dimension-independent Hilbert derivative bound for the true fixed
bivector realization. This is the radial correction in (M:33). -/
theorem round_bivector_field_derivative_bound (hn : 2 ≤ n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x,x⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    (∑ i,‖fderiv ℝ (fun y => sphereBivector n y (Y y)) x (proj x (e i))‖^2) ≤
      2*hsSq (covD Y x)+3*‖Y x‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hn₀ : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn₀
  let c := (Real.sqrt (n : ℝ))⁻¹
  have hCn : c^2 = (n : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt hnr.le]
  have hRad (v : Amb n) :
      ‖sphereBivector n (proj x v) (Y x)‖^2 ≤ (n : ℝ)⁻¹*‖proj x v‖^2*‖Y x‖^2 := by
    rw [sphereBivector,bivector_norm_sq_gram,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hCn]
    exact sub_le_self _ (sq_nonneg _)
  have he (i : Fin (n+2)) :
      ‖fderiv ℝ (fun y => sphereBivector n y (Y y)) x (proj x (e i))‖^2 ≤
        2*(‖covD Y x (e i)‖^2+(n : ℝ)⁻¹*‖proj x (e i)‖^2*‖Y x‖^2) := by
    let a := sphereBivector n x (covD Y x (e i))
    let b := sphereBivector n (proj x (e i)) (Y x)
    have ha : ‖a‖^2 = ‖covD Y x (e i)‖^2 :=
      sphereBivector_norm_sq_tangent hn₀ hx (proj_tangent hn₀ hx _)
    rw [round_bivector_field_derivative hn₀ hY hTan hx]
    change ‖a+b‖^2 ≤ _
    calc
      _ ≤ (‖a‖+‖b‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2*(‖a‖^2+‖b‖^2) := by nlinarith only [sq_nonneg (‖a‖-‖b‖)]
      _ ≤ _ := by
        rw [ha]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hRad (e i))) (by norm_num)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => he i
  have hP : (∑ i,‖proj x (e i)‖^2) = (n : ℝ)+1 :=
    (hsSq_eq_sum_columns (proj x)).symm.trans (hsSq_proj_eq hn₀ hx)
  have hD : (∑ i,‖covD Y x (e i)‖^2) = hsSq (covD Y x) := (hsSq_eq_sum_columns _).symm
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,hP,hD] at hsum
  change (∑ i,‖fderiv ℝ (fun y => sphereBivector n y (Y y)) x (proj x (e i))‖^2) ≤ _
  refine hsum.trans ?_
  have hbound : (n : ℝ)⁻¹*((n : ℝ)+1) ≤ 3/2 := by
    rw [← div_eq_inv_mul,div_le_iff₀ hnr]
    have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [htwo]
  have hSmall := mul_le_mul_of_nonneg_right hbound (sq_nonneg (‖Y x‖))
  linarith only [hSmall]

end YauGap.Recovery
