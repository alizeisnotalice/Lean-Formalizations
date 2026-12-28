module
public import R572.ActualPolynomialMajorant
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology Polynomial
open scoped BigOperators Classical

theorem rawLayerPolynomial_product {n:ℕ} (x:Cube n) :
    rawLayerPolynomial n (weight x)=∏ i:Fin n,(1+Polynomial.C (sigma i x)*X) := by
  let S:Finset (Fin n):=Finset.univ.filter (fun i=>x i=true)
  let T:Finset (Fin n):=Finset.univ.filter (fun i=>¬x i=true)
  have hS:S.card=weight x := rfl
  have hT : T.card=n-weight x := by
    have he:T=Finset.univ \ S := by ext i;simp [S,T]
    rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ S),hS,Finset.card_univ,Fintype.card_fin]
  have hST : (∏ i∈S,(1+Polynomial.C (sigma i x)*X))*(∏ i∈T,(1+Polynomial.C (sigma i x)*X))=
      ∏ i:Fin n,(1+Polynomial.C (sigma i x)*X) := Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [←hST]
  have h1 : (∏ i∈S,(1+Polynomial.C (sigma i x)*X))=(1+X)^S.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hx:x i=true := by simpa [S] using hi
    norm_num [sigma,boolVal,hx]
  have h2 : (∏ i∈T,(1+Polynomial.C (sigma i x)*X))=(1-X)^T.card := by
    rw [←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hx:x i=false := by simpa [T] using hi
    norm_num [sigma,boolVal,hx];ring
  rw [h1,h2,hS,hT];rfl

theorem rawLayerPolynomial_expansion {n:ℕ} (x:Cube n) :
    rawLayerPolynomial n (weight x)=
      ∑ S:Finset (Fin n),Polynomial.C (walsh S x)*X^S.card := by
  rw [rawLayerPolynomial_product]
  simp_rw [add_comm (1:ℝ[X])]
  rw [Finset.prod_add]
  have hU : (Finset.univ:Finset (Fin n)).powerset=Finset.univ := by ext S;simp
  rw [hU]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_const,one_pow,mul_one,Finset.prod_mul_distrib,←map_prod,Finset.prod_const]
  rfl

theorem rawLayerPolynomial_coeff {n:ℕ} (x:Cube n) (k:ℕ) :
    (rawLayerPolynomial n (weight x)).coeff k=layerSynthesis k (fun _=>1) x := by
  rw [rawLayerPolynomial_expansion,Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero]
  unfold layerSynthesis layer
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  simp [eq_comm]

theorem symLevel_rawCoeff {n k:ℕ} (x:Cube n) :
    symLevel k x=(Real.sqrt (n.choose k:ℝ))⁻¹*(rawLayerPolynomial n (weight x)).coeff k := by
  rw [rawLayerPolynomial_coeff];rfl

theorem rawLayerPolynomial_step {n r:ℕ} (hr:r < n) :
    rawLayerPolynomial n (r+1)-rawLayerPolynomial n r=
      Polynomial.C (2:ℝ)*X*rawLayerPolynomial (n-1) r := by
  unfold rawLayerPolynomial
  have h1:n-r=(n-1-r)+1 := by omega
  rw [show n-(r+1)=n-1-r by omega,h1,pow_succ,pow_succ]
  rw [show Polynomial.C (2:ℝ)=(2:ℝ[X]) by exact map_ofNat _ 2]
  ring

theorem rawLayerPolynomial_step_coeff {n r k:ℕ} (hr:r < n) (hk:0 < k) :
    (rawLayerPolynomial n (r+1)).coeff k-(rawLayerPolynomial n r).coeff k=
      2*(rawLayerPolynomial (n-1) r).coeff (k-1) := by
  rw [←Polynomial.coeff_sub,rawLayerPolynomial_step hr,mul_assoc,Polynomial.coeff_C_mul]
  rw [show X*rawLayerPolynomial (n-1) r=rawLayerPolynomial (n-1) r*X by ring]
  rw [show k=k-1+1 by omega,Polynomial.coeff_mul_X]
  simp

theorem choose_ge_power_half {n k:ℕ} (hk:0 < k) (hkn:2*k ≤ n) :
    ((n:ℝ)/(2*k))^k ≤ (n.choose k:ℝ) := by
  have hK:0 < (k:ℝ) := by positivity
  have hN:0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hFact:0 < (k.factorial:ℝ) := by positivity
  have hFactPow:(k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hnum:n ≤ 2*(n+1-k) := by omega
  have hnumR:(n:ℝ)/2 ≤ ((n+1-k:ℕ):ℝ) := by
    have H:(n:ℝ) ≤ 2*((n+1-k:ℕ):ℝ) := by exact_mod_cast hnum
    linarith
  have hPow : (((n:ℝ)/2)^k) ≤ (((n+1-k:ℕ):ℝ)^k) := pow_le_pow_left₀ (by positivity) hnumR _
  calc ((n:ℝ)/(2*k))^k=((n:ℝ)/2)^k/(k:ℝ)^k := by rw [←div_pow];congr 1;ring
    _ ≤ (((n+1-k:ℕ):ℝ)^k)/(k:ℝ)^k := div_le_div_of_nonneg_right hPow (by positivity)
    _ ≤ (((n+1-k:ℕ):ℝ)^k)/(k.factorial:ℝ) := div_le_div_of_nonneg_left (by positivity) hFact hFactPow
    _ ≤ _ := by exact_mod_cast (Nat.pow_le_choose (α:=ℝ) k n)

theorem normalizer_times_radius_ge_one {n k:ℕ} (hk:0 < k) (hkn:2*k ≤ n) :
    1 ≤ Real.sqrt (n.choose k:ℝ)*(Real.sqrt (2*(k:ℝ)/n))^k := by
  have hK:0 < (k:ℝ) := by positivity
  have hN:0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hPos:0 < 2*(k:ℝ)/n := by positivity
  have hQ:0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hChoose:=choose_ge_power_half hk hkn
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [one_pow,mul_pow,Real.sq_sqrt hQ.le,←pow_mul,Nat.mul_comm, pow_mul,Real.sq_sqrt hPos.le]
  calc (1:ℝ)=((n:ℝ)/(2*k))^k*(2*(k:ℝ)/n)^k := by rw [←mul_pow];field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hChoose (by positivity)
end R572
