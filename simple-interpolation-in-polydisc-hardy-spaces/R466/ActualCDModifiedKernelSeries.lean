module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic

@[expose] public section

/-! A true rational generating formula for the square of the coefficients of
the modified Szegő kernel. This is the cancellation needed in the analytic
H² estimate; a bound by the absolute overlap of positive peaks would be
false uniformly on the small-union quilts. -/
namespace R466.CD
noncomputable section
open Classical
open scoped BigOperators ComplexConjugate

lemma choose_square_expand (n k : ℕ) :
    ((n+k).choose k)^2 =
      ∑ j ∈ Finset.range (k+1), k.choose j * (k+j).choose k * (n+k).choose (k+j) := by
  rw [pow_two]
  calc
    _ = (n+k).choose k * ∑ j ∈ Finset.range (k+1), n.choose j*k.choose (k-j) := by
      congr 1
      rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j≤k := by simpa using hj
      rw [Nat.choose_symm hj']
      have he := Nat.choose_mul (n:=n+k) (k:=k+j) (s:=k) (by omega)
      rw [show n+k-k=n by omega,show k+j-k=j by omega] at he
      calc
        _ = k.choose j * ((n+k).choose k * n.choose j) := by ring
        _ = _ := by rw [←he]; ring

lemma shiftedChoose_summable {q : ℂ} (hq : ‖q‖<1) (k j : ℕ) :
    Summable (fun n : ℕ=>((n+k).choose (k+j):ℂ)*q^n) := by
  apply (summable_nat_add_iff j).mp
  have h := (summable_choose_mul_geometric_of_norm_lt_one (k+j) hq).mul_right (q^j)
  convert h using 1
  funext n
  rw [show n+j+k=n+(k+j) by omega,pow_add]
  ring

lemma shiftedChoose_tsum {q : ℂ} (hq : ‖q‖<1) (k j : ℕ) :
    (∑'n:ℕ,((n+k).choose (k+j):ℂ)*q^n) =
      q^j / (1-q)^(k+j+1) := by
  let f (n : ℕ) := ((n+k).choose (k+j):ℂ)*q^n
  have hs : Summable f := shiftedChoose_summable hq k j
  rw [←hs.sum_add_tsum_nat_add j]
  have hZero : ∑ n ∈ Finset.range j,f n=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hlt : n<j := Finset.mem_range.mp hn
    simp [f,Nat.choose_eq_zero_of_lt (show n+k<k+j by omega)]
  rw [hZero,zero_add]
  have hEq : (fun n:ℕ=>f (n+j)) =
      fun n=>((n+(k+j)).choose (k+j):ℂ)*q^n*q^j := by
    funext n
    unfold f
    rw [show n+j+k=n+(k+j) by omega,pow_add]
    ring
  rw [hEq,tsum_mul_right,tsum_choose_mul_geometric_of_norm_lt_one _ hq]
  ring

def squareCoeffNumerator (k : ℕ) (q : ℂ) : ℂ :=
  ∑j∈Finset.range (k+1),
    (k.choose j * (k+j).choose k : ℕ) * q^j * (1-q)^(k-j)

def squareCoeffConstant (k : ℕ) : ℝ :=
  ∑j∈Finset.range (k+1), (k.choose j * (k+j).choose k : ℕ) * (2:ℝ)^(k-j)

lemma squareCoeffConstant_pos (k : ℕ) : 0<squareCoeffConstant k := by
  have h : (0:ℝ)<(2:ℝ)^k := by positivity
  have h0 : (2:ℝ)^k ≤ squareCoeffConstant k := by
    unfold squareCoeffConstant
    simpa using (Finset.single_le_sum (f:=fun j:ℕ=>(k.choose j*(k+j).choose k:ℕ)*(2:ℝ)^(k-j))
      (fun _ _=>by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  exact h.trans_le h0

lemma squareCoeffSeries_summable {q : ℂ} (hq : ‖q‖<1) (k : ℕ) :
    Summable (fun n:ℕ=>((n+k).choose k:ℂ)^2*q^n) := by
  have he : (fun n:ℕ=>((n+k).choose k:ℂ)^2*q^n) =
      fun n=>∑j∈Finset.range (k+1),
        (k.choose j * (k+j).choose k : ℕ) * (((n+k).choose (k+j):ℂ)*q^n) := by
    funext n
    have h := congrArg (fun m:ℕ=>(m:ℂ)) (choose_square_expand n k)
    push_cast at h
    rw [h,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    push_cast
    ring
  rw [he]
  generalize (Finset.range (k+1))=J
  induction J using Finset.induction_on with
  | empty=>simp
  | insert j J hj IH=>
    simp only [Finset.sum_insert hj]
    exact ((shiftedChoose_summable hq k j).mul_left _).add IH

theorem squareCoeffSeries_rational {q : ℂ} (hq : ‖q‖<1) (k : ℕ) :
    (∑'n:ℕ,((n+k).choose k:ℂ)^2*q^n) =
      squareCoeffNumerator k q/(1-q)^(2*k+1) := by
  have hq' : 1-q≠0 := by
    intro h
    have he : q=1 := by linear_combination -h
    simp [he] at hq
  calc
    _ = ∑'n:ℕ,∑j∈Finset.range (k+1),
      ((k.choose j * (k+j).choose k : ℕ):ℂ) * (((n+k).choose (k+j):ℂ)*q^n) := by
      apply tsum_congr
      intro n
      have h := congrArg (fun m:ℕ=>(m:ℂ)) (choose_square_expand n k)
      push_cast at h
      rw [h,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    _ = ∑j∈Finset.range (k+1),∑'n:ℕ,
      ((k.choose j * (k+j).choose k : ℕ):ℂ) * (((n+k).choose (k+j):ℂ)*q^n) :=
      Summable.tsum_finsetSum (fun j _=>(shiftedChoose_summable hq k j).mul_left _)
    _ = ∑j∈Finset.range (k+1), (k.choose j * (k+j).choose k : ℕ) *
      (∑'n:ℕ,((n+k).choose (k+j):ℂ)*q^n) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [tsum_mul_left]
    _ = _ := by
      unfold squareCoeffNumerator
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j≤k := by simpa using hj
      rw [shiftedChoose_tsum hq k j,
        show 2*k+1=(k+j+1)+(k-j) by omega,pow_add]
      field_simp [hq'] <;> simp [pow_add,pow_succ] <;> ring

theorem squareCoeffSeries_bound {q : ℂ} (hq : ‖q‖<1) (k : ℕ) :
    ‖∑'n:ℕ,((n+k).choose k:ℂ)^2*q^n‖ ≤
      squareCoeffConstant k / ‖1-q‖^(2*k+1) := by
  rw [squareCoeffSeries_rational hq k,norm_div,norm_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold squareCoeffNumerator squareCoeffConstant
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hdist : ‖1-q‖≤2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖q‖ := norm_sub_le _ _
      _ ≤ _ := by simp; linarith
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((k.choose j*(k+j).choose k:ℕ):ℝ) * (1:ℝ)^j * (2:ℝ)^(k-j) := by gcongr
    _ = _ := by simp

end
end R466.CD
