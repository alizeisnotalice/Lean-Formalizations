module
public import R572.ActualSymmetricExpansion
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology Polynomial
open scoped BigOperators Classical

def layerBoundExponent (n d:ℕ) (W:ℝ) : ℝ :=
  d+(2*W+1)*Real.sqrt (2*(d:ℝ)/n)

theorem symLevel_zero {n:ℕ} (x:Cube n) : symLevel 0 x=1 := by
  unfold symLevel layerSynthesis
  have he:layer n 0={∅} := by ext S;simp [layer]
  rw [he];simp [walsh_empty]

theorem symLevel_pointwise {n d k:ℕ} (hn:0 < n) (hkd:k ≤ d) (hd:2*d ≤ n)
    (W:ℝ) (hW:0 ≤ W) (x:Cube n) (hx:|centeredWeight x| ≤ W) :
    |symLevel k x| ≤ Real.exp (layerBoundExponent n d W) := by
  by_cases hk:k=0
  · subst k;rw [symLevel_zero,abs_one]
    exact Real.one_le_exp (by unfold layerBoundExponent;positivity)
  · let t:=Real.sqrt (2*(k:ℝ)/n)
    let D:=Real.sqrt (n.choose k:ℝ)
    have hK : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have ht:0 < t := Real.sqrt_pos.mpr (by positivity)
    have hD:0 < D := Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega : k ≤ n))
    have hN:0 < (n:ℝ) := by positivity
    have hNorm:1 ≤ D*t^k := normalizer_times_radius_ge_one (Nat.pos_of_ne_zero hk) (by omega)
    have hNorm' : D⁻¹ ≤ t^k := by rw [←one_div]; exact (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hNorm)
    have hR : weight x ≤ n := R274.hammingWeight_le x
    have hPoly:=rawLayerPolynomial_eval_bound hR ht k
    have ht2:t^2=2*(k:ℝ)/n := Real.sq_sqrt (by positivity)
    have htD : t ≤ Real.sqrt (2*(d:ℝ)/n) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hkd) (by norm_num)) hN.le)
    have hX : |(2:ℝ)*weight x-n| ≤ 2*W := by
      have he:(2:ℝ)*weight x-n=2*centeredWeight x := by unfold centeredWeight;ring
      rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    have hExp : (n:ℝ)/2*t^2+|(2:ℝ)*weight x-n| * t ≤ layerBoundExponent n d W := by
      rw [ht2]
      have hF:(n:ℝ)/2*(2*(k:ℝ)/n)=(k:ℝ) := by field_simp
      rw [hF]
      unfold layerBoundExponent
      have hM:=mul_le_mul (hX.trans (by linarith : 2*W ≤ 2*W+1)) htD ht.le (by linarith : 0 ≤ 2*W+1)
      have hKD:(k:ℝ) ≤ d := by exact_mod_cast hkd
      linarith
    rw [symLevel_rawCoeff,abs_mul,abs_of_nonneg (by positivity)]
    change D⁻¹*|(rawLayerPolynomial n (weight x)).coeff k| ≤ _
    calc _ ≤ t^k*|(rawLayerPolynomial n (weight x)).coeff k| := mul_le_mul_of_nonneg_right hNorm' (abs_nonneg _)
      _ ≤ _ := by rw [mul_comm];exact hPoly
      _ ≤ _ := Real.exp_le_exp.mpr hExp

theorem symLevel_step_bound {n d k:ℕ} (hn:0 < n) (hkd:k ≤ d) (hd:2*d ≤ n)
    (W:ℝ) (hW:0 ≤ W) (x y:Cube n) (hxy:weight y=weight x+1) (hx:|centeredWeight x| ≤ W) :
    |symLevel k y-symLevel k x| ≤ 2*Real.sqrt (2*(d:ℝ)/n)*Real.exp (layerBoundExponent n d W) := by
  by_cases hk:k=0
  · subst k;rw [symLevel_zero,symLevel_zero,sub_self,abs_zero];positivity
  · let t:=Real.sqrt (2*(k:ℝ)/n)
    let D:=Real.sqrt (n.choose k:ℝ)
    have hK : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have ht:0 < t := Real.sqrt_pos.mpr (by positivity)
    have hD:0 < D := Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega : k ≤ n))
    have hN:0 < (n:ℝ) := by positivity
    have hNorm:1 ≤ D*t^k := normalizer_times_radius_ge_one (Nat.pos_of_ne_zero hk) (by omega)
    have hNorm' : D⁻¹ ≤ t^k := by rw [←one_div]; exact (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hNorm)
    have hR : weight x < n := by have h:=R274.hammingWeight_le y;change weight y ≤ n at h;omega
    have hPoly:=rawLayerPolynomial_eval_bound (show weight x ≤ n-1 by omega) ht (k-1)
    have ht2:t^2=2*(k:ℝ)/n := Real.sq_sqrt (by positivity)
    have htD : t ≤ Real.sqrt (2*(d:ℝ)/n) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hkd) (by norm_num)) hN.le)
    have hX : |(2:ℝ)*weight x-((n-1:ℕ):ℝ)| ≤ 2*W+1 := by
      have he:(2:ℝ)*weight x-((n-1:ℕ):ℝ)=2*centeredWeight x+1 := by
        unfold centeredWeight;rw [Nat.cast_sub (by omega : 1 ≤ n)];push_cast;ring
      rw [he]
      calc _ ≤ |2*centeredWeight x|+|1| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_one];linarith
    have hExp : ((n-1:ℕ):ℝ)/2*t^2+|(2:ℝ)*weight x-((n-1:ℕ):ℝ)| * t ≤ layerBoundExponent n d W := by
      have hF:(n:ℝ)/2*t^2=(k:ℝ) := by rw [ht2];field_simp
      have hNle : ((n-1:ℕ):ℝ)/2 ≤ (n:ℝ)/2 := by
        have H:((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        linarith
      have hM0:=mul_le_mul_of_nonneg_right hNle (sq_nonneg t)
      have hM:=mul_le_mul hX htD ht.le (by linarith : 0 ≤ 2*W+1)
      have hKD:(k:ℝ) ≤ d := by exact_mod_cast hkd
      unfold layerBoundExponent
      linarith
    rw [symLevel_rawCoeff,symLevel_rawCoeff,hxy,←mul_sub,rawLayerPolynomial_step_coeff hR (Nat.pos_of_ne_zero hk),abs_mul,abs_of_nonneg (by positivity),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change D⁻¹*(2*|(rawLayerPolynomial (n-1) (weight x)).coeff (k-1)|) ≤ _
    calc _ ≤ t^k*(2*|(rawLayerPolynomial (n-1) (weight x)).coeff (k-1)|) := mul_le_mul_of_nonneg_right hNorm' (by positivity)
      _=2*t*(|(rawLayerPolynomial (n-1) (weight x)).coeff (k-1)| * t^(k-1)) := by
        rw [show k=k-1+1 by omega,pow_succ];simp;ring
      _ ≤ 2*t*Real.exp (layerBoundExponent n d W) :=
        mul_le_mul_of_nonneg_left (hPoly.trans (Real.exp_le_exp.mpr hExp)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem symmetric_pointwise_bound {n d:ℕ} (hn:0 < n) (hd:2*d ≤ n)
    {P:Cube n→ℝ} (hP:invariantPerm P) (hD:degreeLE d P)
    (W:ℝ) (hW:0 ≤ W) (x:Cube n) (hx:|centeredWeight x| ≤ W) :
    |P x| ≤ ((d:ℝ)+1)*cubeL2 P*Real.exp (layerBoundExponent n d W) := by
  have he:=congrFun (symmetric_expansion hP hD) x
  rw [he]
  calc _ ≤ ∑ k∈Finset.range (d+1),|symmetricCoeff P k*symLevel k x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈Finset.range (d+1),cubeL2 P*Real.exp (layerBoundExponent n d W) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd:k ≤ d := by have:=Finset.mem_range.mp hk;omega
      rw [abs_mul]
      exact mul_le_mul (symmetricCoeff_bound P (by omega))
        (symLevel_pointwise hn hkd hd W hW x hx) (abs_nonneg _) (by unfold cubeL2;positivity)
    _=_ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range];push_cast;ring

theorem symmetric_step_bound {n d:ℕ} (hn:0 < n) (hd:2*d ≤ n)
    {P:Cube n→ℝ} (hP:invariantPerm P) (hD:degreeLE d P)
    (W:ℝ) (hW:0 ≤ W) (x y:Cube n) (hxy:weight y=weight x+1) (hx:|centeredWeight x| ≤ W) :
    |P y-P x| ≤ ((d:ℝ)+1)*cubeL2 P*(2*Real.sqrt (2*(d:ℝ)/n))*Real.exp (layerBoundExponent n d W) := by
  rw [congrFun (symmetric_expansion hP hD) x,congrFun (symmetric_expansion hP hD) y,←Finset.sum_sub_distrib]
  calc _ ≤ ∑ k∈Finset.range (d+1),|symmetricCoeff P k*symLevel k y-symmetricCoeff P k*symLevel k x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈Finset.range (d+1),cubeL2 P*(2*Real.sqrt (2*(d:ℝ)/n)*Real.exp (layerBoundExponent n d W)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd:k ≤ d := by have:=Finset.mem_range.mp hk;omega
      rw [←mul_sub,abs_mul]
      exact mul_le_mul (symmetricCoeff_bound P (by omega))
        (symLevel_step_bound hn hkd hd W hW x y hxy hx) (abs_nonneg _) (by unfold cubeL2;positivity)
    _=_ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range];push_cast;ring

end R572
