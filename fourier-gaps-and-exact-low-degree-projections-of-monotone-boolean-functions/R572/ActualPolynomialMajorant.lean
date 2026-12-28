module
public import R572.ActualSymmetry
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology Polynomial
open scoped BigOperators Classical

def coeffMajorant (p q : ℝ[X]) : Prop := ∀ j:ℕ, |p.coeff j|  ≤  q.coeff j

theorem coeffMajorant_one : coeffMajorant (1:ℝ[X]) 1 := by
  intro j;rw [Polynomial.coeff_one];split_ifs <;> norm_num

theorem coeffMajorant_self {p:ℝ[X]} (hp:∀ j, 0 ≤ p.coeff j) : coeffMajorant p p :=
  fun j=>by rw [abs_of_nonneg (hp j)]

theorem coeffMajorant_mul {p q r s:ℝ[X]} (hp:coeffMajorant p q) (hr:coeffMajorant r s) :
    coeffMajorant (p*r) (q*s) := by
  intro j
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  calc _ ≤ ∑ v∈Finset.HasAntidiagonal.antidiagonal j,|p.coeff v.1*r.coeff v.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun v _=>by
      rw [abs_mul]
      exact mul_le_mul (hp _) (hr _) (abs_nonneg _) ((abs_nonneg _).trans (hp _))

theorem coeffMajorant_pow {p q:ℝ[X]} (hp:coeffMajorant p q) (k:ℕ) :
    coeffMajorant (p^k) (q^k) := by
  induction k with
  | zero =>simpa using coeffMajorant_one
  | succ k ih=>simpa only [pow_succ] using coeffMajorant_mul ih hp

theorem coeffMajorant_one_sub_Xpow (k:ℕ) (hk:0 < k) :
    coeffMajorant ((1:ℝ[X])-X^k) (1+X^k) := by
  intro j
  rw [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_X_pow]
  by_cases h:j=0
  · subst j;simp [show (0:ℕ)≠k by omega]
  · simp [Polynomial.coeff_one,h]
    split_ifs <;> norm_num

theorem coeffMajorant_one_add_Xpow (k:ℕ) :
    coeffMajorant ((1:ℝ[X])+X^k) (1+X^k) := by
  apply coeffMajorant_self
  intro j
  rw [Polynomial.coeff_add,Polynomial.coeff_X_pow]
  simp only [Polynomial.coeff_one]
  split_ifs <;> norm_num

theorem coeffMajorant_eval {p q:ℝ[X]} (h:coeffMajorant p q) {t:ℝ} (ht:0 < t) (j:ℕ) :
    |p.coeff j| * t^j  ≤  q.eval t := by
  have hq:∀ j,0 ≤ q.coeff j := fun j=>(abs_nonneg _).trans (h j)
  calc _ ≤ q.coeff j*t^j := mul_le_mul_of_nonneg_right (h j) (by positivity)
    _ ≤ _ := by
      rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
      by_cases hj:j∈q.support
      · exact Finset.single_le_sum (f:=fun k=>q.coeff k*t^k) (fun k _=>mul_nonneg (hq _) (by positivity)) hj
      · have he:=Polynomial.notMem_support_iff.mp hj
        rw [he,zero_mul]
        exact Finset.sum_nonneg fun k _=>mul_nonneg (hq _) (by positivity)

def rawLayerPolynomial (n r:ℕ) : ℝ[X] := (1+X)^r*(1-X)^(n-r)

theorem rawLayerPolynomial_majorant {n r:ℕ} (hr:r ≤ n) :
    ∃ p q:ℕ, 2*p+q=n ∧ q=((2*r:ℕ)-(n:ℕ))+(n-2*r) ∧
      coeffMajorant (rawLayerPolynomial n r) ((1+X^2)^p*(1+X)^q) := by
  by_cases H:r ≤ n-r
  · refine ⟨r,n-2*r,by omega,by omega,?_⟩
    have he : rawLayerPolynomial n r=((1:ℝ[X])-X^2)^r*(1-X)^(n-2*r) := by
      unfold rawLayerPolynomial
      rw [show n-r=r+(n-2*r) by omega,pow_add,←mul_assoc,←mul_pow]
      congr 2;ring
    rw [he]
    apply coeffMajorant_mul (coeffMajorant_pow (coeffMajorant_one_sub_Xpow 2 (by decide)) _)
    simpa only [pow_one] using coeffMajorant_pow (coeffMajorant_one_sub_Xpow 1 (by decide)) (n-2*r)
  · refine ⟨n-r,2*r-n,by omega,by omega,?_⟩
    have he : rawLayerPolynomial n r=((1:ℝ[X])-X^2)^(n-r)*(1+X)^(2*r-n) := by
      unfold rawLayerPolynomial
      conv_lhs=>arg 1; rw [show r=(n-r)+(2*r-n) by omega,pow_add]
      calc _=(((1:ℝ[X])+X)^(n-r)*(1-X)^(n-r))*(1+X)^(2*r-n) := by ac_rfl
        _=_ := by rw [←mul_pow,show ((1:ℝ[X])+X)*(1-X)=1-X^2 by ring]
    rw [he]
    apply coeffMajorant_mul (coeffMajorant_pow (coeffMajorant_one_sub_Xpow 2 (by decide)) _)
    simpa only [pow_one] using coeffMajorant_pow (coeffMajorant_one_add_Xpow 1) (2*r-n)

theorem polynomial_majorant_exp {p q:ℕ} (t:ℝ) (ht:0 ≤ t) :
    (((1:ℝ[X])+X^2)^p*(1+X)^q).eval t ≤ Real.exp ((p:ℝ)*t^2+(q:ℝ)*t) := by
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
  calc
    _ ≤ (Real.exp (t^2))^p*(Real.exp t)^q :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (t^2)]) _)
        (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) _) (by positivity) (by positivity)
    _=_ := by rw [←Real.exp_natCast_mul,←Real.exp_natCast_mul,←Real.exp_add]

theorem rawLayerPolynomial_eval_bound {n r:ℕ} (hr:r ≤ n) {t:ℝ} (ht:0 < t) (j:ℕ) :
    |(rawLayerPolynomial n r).coeff j| * t^j ≤ Real.exp ((n:ℝ)/2*t^2+|(2:ℝ)*r-n| * t) := by
  obtain ⟨p,q,hpq,hq,hM⟩:=rawLayerPolynomial_majorant hr
  have hp:(p:ℝ) ≤ (n:ℝ)/2 := by
    have H:(2:ℝ)*p+q=n := by exact_mod_cast hpq
    linarith [show 0 ≤ (q:ℝ) by positivity]
  have hqR:(q:ℝ)=|(2:ℝ)*r-n| := by
    by_cases h:2*r ≤ n
    · have hR:(2:ℝ)*r ≤ n := by exact_mod_cast h
      rw [abs_of_nonpos (sub_nonpos.mpr hR)]
      have hEq:q=n-2*r := by omega
      rw [hEq,Nat.cast_sub h];push_cast;ring
    · have hR:(n:ℝ) ≤ 2*r := by exact_mod_cast (show n ≤ 2*r by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hR)]
      have hEq:q=2*r-n := by omega
      rw [hEq,Nat.cast_sub (by omega : n ≤ 2*r)];push_cast;ring
  calc _ ≤ _ := coeffMajorant_eval hM ht j
    _ ≤ _ := polynomial_majorant_exp t ht.le
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [hqR];nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg t)])

end R572
