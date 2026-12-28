module
public import R552.ActualSmallExponentialPrimitive
public import R552.ActualSmallLowerGData
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators

def smallMiddleN (n:ℕ) := if n=2 then 10 else 1
def smallMiddleLowerBudget (n:ℕ) := smallFiniteExpLower (smallMiddleN n) (smallMiddleLowerA n) (smallMiddleLowerB n)

theorem smallMiddleLowerBudget_large {n:ℕ} (hn:3≤n) :
    smallMiddleLowerBudget n=(1-1/(2*(n+2:ℝ)^2))/(3*(n+2)) := by
  have he:n≠2 := by omega
  unfold smallMiddleLowerBudget smallMiddleN smallMiddleLowerA smallMiddleLowerB smallFiniteExpLower
  simp [he,smallFiniteExpWeight,smallFiniteExpRate]
  field_simp [Real.pi_ne_zero,show (n+2:ℝ)≠0 by positivity] <;> ring

theorem smallMiddleLowerBudget_two : 1079/10000<smallMiddleLowerBudget 2 := by
  have h := small_error_d3_ten_term_lower
  unfold smallMiddleLowerBudget smallMiddleN smallMiddleLowerA smallMiddleLowerB smallFiniteExpLower
  simp only [if_pos rfl]
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold smallFiniteExpWeight smallFiniteExpRate
  push_cast
  have hj' : (j+1:ℝ)≠0 := by positivity
  have hj'' : 4*(j+1:ℝ)^2-1≠0 := by nlinarith [show 0≤(j:ℝ) by positivity]
  field_simp [Real.pi_ne_zero,hj',hj''] <;> ring

theorem smallMiddleLowerBudget_strict {n:ℕ} (hn:2≤n) (p:StrictExponent) (hp:(p:ℝ)<2) :
    smallExponentError (smallMiddleB n p) (smallMiddleθ n p)<smallMiddleLowerBudget n := by
  by_cases he:n=2
  · rw [he]
    exact (smallMiddleError_two p hp).trans smallMiddleLowerBudget_two
  · have hn':3≤n := by omega
    rw [smallMiddleLowerBudget_large hn']
    have hd : 4≤(n+1:ℝ) := by exact_mod_cast (show 4≤n+1 by omega)
    have H:=small_error_large_dimension hd (smallMiddleB_nonnegative hn p hp)
      (by convert smallMiddleB_large_bound hn' p hp using 1 <;> ring) (smallMiddleθ_nonnegative hn p hp)
      (smallMiddleθ_large_bound hn' p hp)
    exact H.trans (by convert small_error_large_dimension_lower hd using 1 <;> ring)

end R552
