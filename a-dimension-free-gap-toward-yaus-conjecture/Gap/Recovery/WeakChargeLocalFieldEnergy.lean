module

public import Gap.Recovery.WeakBivectorDerivative
public import Gap.Recovery.ClosedRecoveryCharge

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

private theorem tensorCoordinates_sub_sub_energy (Z R S : End n) :
    hsSq (Z-R-S) ≤ 3*(hsSq Z+hsSq R+hsSq S) := by
  let a := Geometry.tensorCoordinates Z
  let b := Geometry.tensorCoordinates R
  let c := Geometry.tensorCoordinates S
  have hT : ‖a-b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  simp only [hsSq,map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)]

/-- Dimension-free weak local cost when the two corrected Hessians agree
in their charge on the support of the detector cutoff. -/
theorem weak_charge_local_field_energy_pointwise (hn : 2 ≤ n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} {f : Amb n → ℝ} {U : RoundDomain n}
    {b g : Amb n → ℝ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hLocal : b x = g x) (S : End n) :
    let Z := correctedTensor ρ A s f b x
    let R := roundH2Hess U x+normalChargeTensor ρ A g x-S
    let G := gradS f x
    let W := s⁻¹ • roundH2Gradient U x
    let Y := G-W
    let P := hessS f x-s⁻¹ • roundH2Hess U x
    let Φ := Real.sqrt t • sphereBivector n x Y
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    (s/t)*‖Φ‖^2+s*(∑ i,‖Real.sqrt t • fixedBivectorJet x Y P (e i)‖^2) ≤
      (8*s)*(‖G‖^2+‖W‖^2)+(6*t/s)*(hsSq Z+hsSq R+hsSq S) := by
  intro Z R G W Y P Φ e
  have hn₀ : 0 < n := by omega
  have hSplit : s • P = Z-R-S := by
    change s • (hessS f x-s⁻¹ • roundH2Hess U x) =
      (s • hessS f x+(ρ x*b x) • complement A x) -
        (roundH2Hess U x+(ρ x*g x) • complement A x-S)-S
    rw [hLocal,smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    abel
  have hCost : s^2*hsSq P ≤ 3*(hsSq Z+hsSq R+hsSq S) := by
    rw [← hsSq_smul s,hSplit]
    exact tensorCoordinates_sub_sub_energy _ _ _
  have hVal : ‖Φ‖^2 ≤ t*‖Y‖^2 := by
    change ‖(Real.sqrt t) • sphereBivector n x Y‖^2 ≤ _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le]
    exact mul_le_mul_of_nonneg_left (sphereBivector_norm_sq_le_unit hn₀ hx _) ht.le
  have hDer (i : Fin (n+2)) :
      ‖Real.sqrt t • fixedBivectorJet x Y P (e i)‖^2 =
        t*‖fixedBivectorJet x Y P (e i)‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.le]
  have hSum : s*(∑ i,‖Real.sqrt t • fixedBivectorJet x Y P (e i)‖^2) ≤
      (s*t)*(2*hsSq P+3*‖Y‖^2) := by
    simp only [hDer,← Finset.mul_sum]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (fixedBivectorJet_energy_le hn hx Y P) ht.le) hs.le
  have hY : ‖Y‖^2 ≤ 2*(‖G‖^2+‖W‖^2) := by
    change ‖G-W‖^2 ≤ _
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖G‖-‖W‖)]
  have hCost' : 2*(s*t)*hsSq P ≤ (6*t/s)*(hsSq Z+hsSq R+hsSq S) := by
    have hh := mul_le_mul_of_nonneg_left hCost (show 0 ≤ 2*t/s by positivity)
    have h₁ : (2*t/s)*(s^2*hsSq P) = 2*(s*t)*hsSq P := by field_simp
    have h₂ : (2*t/s)*(3*(hsSq Z+hsSq R+hsSq S)) =
        (6*t/s)*(hsSq Z+hsSq R+hsSq S) := by ring
    rwa [h₁,h₂] at hh
  have hVal' := mul_le_mul_of_nonneg_left hVal (show 0 ≤ s/t by positivity)
  rw [show (s/t)*(t*‖Y‖^2) = s*‖Y‖^2 by field_simp] at hVal'
  have hY' := mul_le_mul_of_nonneg_left hY (show 0 ≤ (1+3*t)*s by positivity)
  have hK : (1+3*t)*s ≤ 4*s := by
    exact mul_le_mul_of_nonneg_right (by linarith only [ht₁]) hs.le
  have hY'' := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ 2*(‖G‖^2+‖W‖^2) by positivity)
  linarith only [hVal',hSum,hCost',hY',hY'']

end YauGap.Recovery
