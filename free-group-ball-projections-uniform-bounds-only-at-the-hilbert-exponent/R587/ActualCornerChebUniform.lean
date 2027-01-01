module
public import R587.ActualCornerScalarMeasure
@[expose] public section
noncomputable section
namespace R587
open Polynomial
open Polynomial.Chebyshev

theorem abs_sin_nat_mul_le (n:ℕ)(θ:ℝ):|Real.sin ((n:ℝ)*θ)|≤(n:ℝ)*|Real.sin θ|:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁:=mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg (Real.sin ((n:ℝ)*θ)))
    have h₂:=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((n:ℝ)*θ)) (abs_nonneg (Real.sin θ))
    linarith

theorem cornerU_uniform_cos (n:ℕ)(θ:ℝ):|(U ℝ (n:ℤ)).eval (Real.cos θ)|≤(n:ℝ)+1:=by
  have h:=U_real_cos θ (n:ℤ)
  push_cast at h
  have H:=abs_sin_nat_mul_le (n+1) θ
  push_cast at H
  rw [←h,abs_mul] at H
  by_cases hz:Real.sin θ=0
  · have hc:Real.cos θ^2=1:=by nlinarith [Real.sin_sq_add_cos_sq θ]
    have he:Real.cos θ=1∨Real.cos θ= -1:=by
      have H:(Real.cos θ-1)*(Real.cos θ+1)=0:=by nlinarith
      exact (mul_eq_zero.mp H).imp (fun h=>by linarith) (fun h=>by linarith)
    rcases he with he|he
    · rw [he,U_eval_one]
      push_cast
      rw [abs_of_nonneg (by positivity)]
    · rw [he,U_eval_neg_one,abs_mul]
      have Hnorm:|(((n:ℤ).negOnePow:ℤ):ℝ)|=1:=by simp
      push_cast
      simp [abs_of_nonneg (by positivity:0≤(n:ℝ)+1)]
  · exact le_of_mul_le_mul_right H (abs_pos.mpr hz)

theorem cornerU_uniform (n:ℕ){x:ℝ}(hx:x∈Set.Icc (-1:ℝ) 1):
    |(U ℝ (n:ℤ)).eval x|≤(n:ℝ)+1:=by
  rw [←Real.cos_arccos hx.1 hx.2]
  exact cornerU_uniform_cos n _

theorem cornerP_uniform {σ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(n:ℕ){x:ℝ}(hx:x∈Set.Icc (-1:ℝ) 1):
    |(cornerScalarPoly σ n).eval x|≤2*((n:ℝ)+1):=by
  have hS:0<Real.sqrt (1+σ):=by positivity
  have hS1:1≤Real.sqrt (1+σ):=by
    calc
      1=Real.sqrt 1:=(Real.sqrt_one).symm
      _≤Real.sqrt (1+σ):=Real.sqrt_le_sqrt (by linarith)
  have hInv:(Real.sqrt (1+σ))⁻¹≤1:=inv_le_one_of_one_le₀ hS1
  cases n with
  | zero=>simp [cornerScalarPoly]
  | succ n=>
    rw [cornerScalarPoly_succ_eval,abs_mul,abs_of_nonneg (by positivity:0≤(Real.sqrt (1+σ))⁻¹)]
    apply (mul_le_mul_of_nonneg_right hInv (abs_nonneg _)).trans
    rw [one_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hσ]
    have hU:=cornerU_uniform (n+1) hx
    push_cast at hU
    cases n with
    | zero=>norm_num [U_neg_one] at *;linarith
    | succ n=>
      rw [show (((n+1+1:ℕ):ℤ)-2)=(n:ℤ) by omega]
      have hV:=cornerU_uniform n hx
      have H:=mul_le_mul hσ1 hV (abs_nonneg _) zero_le_one
      push_cast at hU ⊢
      linarith

end R587
