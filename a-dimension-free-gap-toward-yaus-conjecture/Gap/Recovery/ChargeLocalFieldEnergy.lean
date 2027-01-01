module

public import Gap.Recovery.RecoveryBivectorGradient
public import Gap.Recovery.ActualTraceDetection

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

private theorem hsSq_sub_sub_le (Z R S : End n) :
    hsSq (Z-R-S) ≤ 3*(hsSq Z+hsSq R+hsSq S) := by
  let a := Geometry.tensorCoordinates Z
  let b := Geometry.tensorCoordinates R
  let c := Geometry.tensorCoordinates S
  have hh : ‖a-b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  simp only [hsSq,map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

/-- The Hessian energy of the actual local subtraction, measured in the
fixed bivector coordinates of (M:33). The three tensor terms use the
exact corrected Hessians from the two charges and rotation heat. -/
theorem actual_charge_local_field_energy_pointwise (hn : 2 ≤ n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} {f U b g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hU : ContDiff ℝ ∞ U) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hLocal : b x = g x) :
    let Q := tensorRotationHeat (by omega : 0 < n) (Real.toNNReal t)
    let S := Q (normalChargeTensor ρ A g)
    let Z := correctedTensor ρ A s f b
    let R := correctedTensor ρ A s U g-S
    let Y := gradS (f-U)
    let Φ := fun w => Real.sqrt t • sphereBivector n w (Y w)
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    (s/t)*‖Φ x‖^2 + s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ≤
      ((2+6*t)*s)*(‖gradS f x‖^2+‖gradS U x‖^2) +
        (6*t/s)*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) := by
  have hn₀ : 0 < n := by omega
  let Q := tensorRotationHeat hn₀ (Real.toNNReal t)
  let S := Q (normalChargeTensor ρ A g)
  let Z := correctedTensor ρ A s f b
  let R := correctedTensor ρ A s U g-S
  let Y := gradS (f-U)
  let Φ := fun w => Real.sqrt t • sphereBivector n w (Y w)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hY : ContDiff ℝ ∞ Y := contDiff_gradS (hf.sub hU)
  have hTan (w : Amb n) (hw : ‖w‖ = Real.sqrt n) : ⟪Y w,w⟫_ℝ = 0 := proj_tangent hn₀ hw _
  have hSplit : s • covD Y x = Z x-R x-S x := by
    change s • covD (gradS (f-U)) x = _
    rw [round_gradient_sub hf hU]
    change s • covD (fun y => gradS f y - gradS U y) x = _
    rw [covD_sub_smooth (contDiff_gradS hf) (contDiff_gradS hU)]
    change s • (hessS f x-hessS U x) =
      (s • hessS f x+(ρ x*b x) • complement A x) -
        (s • hessS U x+(ρ x*g x) • complement A x-S x)-S x
    rw [hLocal,smul_sub]
    abel
  have hSZ : s^2*hsSq (covD Y x) ≤ 3*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) := by
    rw [← hsSq_smul s,hSplit]
    exact hsSq_sub_sub_le _ _ _
  have hVal : ‖Φ x‖^2 = t*‖Y x‖^2 := by
    change ‖(Real.sqrt t) • sphereBivector n x (Y x)‖^2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le,
      sphereBivector_norm_sq_tangent hn₀ hx (hTan x hx)]
  have hDer (i : Fin (n+2)) : ‖fderiv ℝ Φ x (proj x (e i))‖^2 =
      t*‖fderiv ℝ (fun w => sphereBivector n w (Y w)) x (proj x (e i))‖^2 := by
    change ‖fderiv ℝ (Real.sqrt t • (fun w => sphereBivector n w (Y w))) x (proj x (e i))‖^2 = _
    rw [fderiv_const_smul_field]
    change ‖Real.sqrt t • (fderiv ℝ (fun w => sphereBivector n w (Y w)) x (proj x (e i)))‖^2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le]
  have hCtx := round_bivector_field_derivative_bound hn hY hTan hx
  have hSum : s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ≤
      (s*t)*(2*hsSq (covD Y x)+3*‖Y x‖^2) := by
    simp only [hDer, ← Finset.mul_sum]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCtx ht.le) hs.le
  have hYV : ‖Y x‖^2 ≤ 2*(‖gradS f x‖^2+‖gradS U x‖^2) := by
    change ‖gradS (f-U) x‖^2 ≤ _
    rw [round_gradient_sub hf hU,Pi.sub_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖gradS f x‖-‖gradS U x‖)]
  have hSZ' : 2*(s*t)*hsSq (covD Y x) ≤ (6*t/s)*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) := by
    have hh := mul_le_mul_of_nonneg_left hSZ (show 0 ≤ 2*t/s by positivity)
    have h1 : (2*t/s)*(s^2*hsSq (covD Y x)) = 2*(s*t)*hsSq (covD Y x) := by field_simp <;> ring
    have h2 : (2*t/s)*(3*(hsSq (Z x)+hsSq (R x)+hsSq (S x))) =
        (6*t/s)*(hsSq (Z x)+hsSq (R x)+hsSq (S x)) := by ring
    rwa [h1,h2] at hh
  change (s/t)*‖Φ x‖^2+s*(∑ i,‖fderiv ℝ Φ x (proj x (e i))‖^2) ≤ _
  rw [hVal,show (s/t)*(t*‖Y x‖^2) = s*‖Y x‖^2 by field_simp]
  have hh := mul_le_mul_of_nonneg_left hYV (show 0 ≤ (1+3*t)*s by positivity)
  linarith only [hSum,hSZ',hh]

end YauGap.Recovery
