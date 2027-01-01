module

public import Gap.Recovery.RecoveryBivectorGradient
public import Gap.Recovery.WeakPositiveTraceFields

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

/-- Covariant jet of the fixed ambient bivector representation of a
tangent vector, evaluated on the physical coordinate direction. -/
def fixedBivectorJet (x Y : Amb n) (Z : End n) (v : Amb n) :
    Amb n ⊗[ℝ] Amb n :=
  sphereBivector n x (Z v)+sphereBivector n (proj x v) Y

theorem sphereBivector_norm_sq_le (hn : 0 < n) (x v : Amb n) :
    ‖sphereBivector n x v‖^2 ≤ (n : ℝ)⁻¹*‖x‖^2*‖v‖^2 := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [sphereBivector,bivector_norm_sq_gram,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,
    inv_pow,Real.sq_sqrt hnr.le]
  exact sub_le_self _ (sq_nonneg _)

theorem sphereBivector_norm_sq_le_unit (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    ‖sphereBivector n x v‖^2 ≤ ‖v‖^2 := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  refine (sphereBivector_norm_sq_le hn x v).trans_eq ?_
  rw [hx,Real.sq_sqrt hnr.le,inv_mul_cancel₀ hnr.ne',one_mul]

/-- The weak bivector derivative has the same dimension-free squared
norm estimate as its smooth approximants. -/
theorem fixedBivectorJet_energy_le (hn : 2 ≤ n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (Y : Amb n) (Z : End n) :
    (∑ i,‖fixedBivectorJet x Y Z (EuclideanSpace.basisFun (Fin (n+2)) ℝ i)‖^2) ≤
      2*hsSq Z+3*‖Y‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hn₀ : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have he (i : Fin (n+2)) : ‖fixedBivectorJet x Y Z (e i)‖^2 ≤
      2*(‖Z (e i)‖^2+(n : ℝ)⁻¹*‖proj x (e i)‖^2*‖Y‖^2) := by
    let a := sphereBivector n x (Z (e i))
    let b := sphereBivector n (proj x (e i)) Y
    change ‖a+b‖^2 ≤ _
    calc
      _ ≤ (‖a‖+‖b‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2*(‖a‖^2+‖b‖^2) := by nlinarith only [sq_nonneg (‖a‖-‖b‖)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (sphereBivector_norm_sq_le_unit hn₀ hx _) (sphereBivector_norm_sq_le hn₀ _ _)) (by norm_num)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => he i
  have hP : (∑ i,‖proj x (e i)‖^2) = (n : ℝ)+1 :=
    (hsSq_eq_sum_columns (proj x)).symm.trans (hsSq_proj_eq hn₀ hx)
  have hD : (∑ i,‖Z (e i)‖^2) = hsSq Z := (hsSq_eq_sum_columns _).symm
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,hP,hD] at hsum
  refine hsum.trans ?_
  have hbound : (n : ℝ)⁻¹*((n : ℝ)+1) ≤ 3/2 := by
    rw [← div_eq_inv_mul,div_le_iff₀ hnr]
    have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [htwo]
  have hSmall := mul_le_mul_of_nonneg_right hbound (sq_nonneg (‖Y‖))
  linarith only [hSmall]

end YauGap.Recovery
