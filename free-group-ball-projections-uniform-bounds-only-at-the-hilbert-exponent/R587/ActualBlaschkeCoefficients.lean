module
public import R587.ActualBlaschkeWave
@[expose] public section
noncomputable section
namespace R587
open Complex
open scoped BigOperators

def blaschkeCoeff (δ:ℝ):ℕ→ℝ
  | 0=>-δ
  | m+1=>-(1-(1-δ)^2)*(1-δ)^m

theorem blaschke_geometric_coeff {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1){z:ℂ}(hz:‖z‖=1):
    HasSum (fun m:ℕ=>(blaschkeCoeff δ m:ℂ)*z^m) (blaschkeWave δ z):=by
  let r:ℂ:=1-(δ:ℂ)
  have hR:‖r*z‖<1:=by
    rw [norm_mul,hz,mul_one]
    unfold r
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith:0≤1-δ)]
    linarith
  have H:HasSum (fun m:ℕ=>((-(1-r^2))*z)*(r*z)^m)
      (((-(1-r^2))*z)*(1-r*z)⁻¹):=(hasSum_geometric_of_norm_lt_one hR).mul_left _
  apply (hasSum_nat_add_iff' 1).mp
  have he:blaschkeWave δ z-((blaschkeCoeff δ 0:ℂ)*z^0)=
      ((-(1-r^2))*z)*(1-r*z)⁻¹:=by
    unfold blaschkeWave
    simp only [blaschkeCoeff,pow_zero,mul_one,Complex.ofReal_neg,sub_neg_eq_add]
    rw [←div_eq_mul_inv]
    apply (eq_div_iff (blaschke_den_ne hδ hδ1 hz)).2
    rw [add_mul,div_mul_cancel₀ _ (blaschke_den_ne hδ hδ1 hz)]
    dsimp [r]
    ring
  rw [Finset.sum_range_one,he]
  convert H using 1
  funext m
  simp only [blaschkeCoeff,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,pow_succ,mul_pow]
  dsimp [r]
  ring

theorem geometric_succ_first {x:ℝ}(hx:0≤x)(hx1:x<1):
    HasSum (fun m:ℕ=>((m:ℝ)+1)*x^m) (1/(1-x)^2):=by
  have hnorm:‖x‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg hx]
  have H:HasSum (fun m:ℕ=>(m:ℝ)*x^m) (x/(1-x)^2):=hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have H₁:HasSum (fun m:ℕ=>x^m) (1-x)⁻¹:=hasSum_geometric_of_norm_lt_one hnorm
  convert H.add H₁ using 1
  · funext m
    ring
  · field_simp
    <;> ring

theorem geometric_succ_second {x:ℝ}(hx:0≤x)(hx1:x<1):
    HasSum (fun m:ℕ=>((m:ℝ)+1)^2*x^m) ((1+x)/(1-x)^3):=by
  have hnorm:‖x‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg hx]
  have H:HasSum (fun m:ℕ=>(m:ℝ)^2*x^m) (x/(1-x)^2+2*x^2/(1-x)^3):=by
    have HH:=hasSum_pow_mul_geometric_of_norm_lt_one 2 hnorm
    simpa [Finset.sum_range_succ,Nat.stirlingSecond] using HH
  have H₁:HasSum (fun m:ℕ=>(m:ℝ)*x^m) (x/(1-x)^2):=hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have H₀:HasSum (fun m:ℕ=>x^m) (1-x)⁻¹:=hasSum_geometric_of_norm_lt_one hnorm
  convert (H.add (H₁.mul_left (2:ℝ))).add H₀ using 1
  · funext m
    ring
  · field_simp
    <;> ring

theorem blaschkeCoeff_mass {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1):
    HasSum (fun m:ℕ=>(blaschkeCoeff δ m)^2) (2*δ):=by
  let x:ℝ:=(1-δ)^2
  have hx:0≤x:=sq_nonneg _
  have hx1:x<1:=by dsimp [x];nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have H:= (hasSum_geometric_of_norm_lt_one (show ‖x‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hx])).mul_left ((1-x)^2)
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one]
  convert H using 1
  · funext m
    simp only [blaschkeCoeff,neg_pow_two,mul_pow,←pow_mul]
    dsimp [x]
    congr 1
    rw [mul_comm m 2,pow_mul]
  · simp only [blaschkeCoeff,neg_pow_two]
    dsimp [x]
    field_simp
    <;> ring

theorem blaschkeCoeff_first_moment {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1):
    HasSum (fun m:ℕ=>(m:ℝ)*(blaschkeCoeff δ m)^2) 1:=by
  let x:ℝ:=(1-δ)^2
  have hx:0≤x:=sq_nonneg _
  have hx1:x<1:=by dsimp [x];nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have H:=(geometric_succ_first hx hx1).mul_left ((1-x)^2)
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one]
  convert H using 1
  · funext m
    simp only [Nat.cast_add,Nat.cast_one,blaschkeCoeff,neg_pow_two,mul_pow]
    dsimp [x]
    rw [←pow_mul,←pow_mul,mul_comm m 2]
    ring
  · simp only [Nat.cast_zero,zero_mul,sub_zero]
    field_simp

theorem blaschkeCoeff_second_moment {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1):
    HasSum (fun m:ℕ=>(m:ℝ)^2*(blaschkeCoeff δ m)^2) ((1+(1-δ)^2)/(1-(1-δ)^2)):=by
  let x:ℝ:=(1-δ)^2
  have hx:0≤x:=sq_nonneg _
  have hx1:x<1:=by dsimp [x];nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  have H:=(geometric_succ_second hx hx1).mul_left ((1-x)^2)
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one]
  convert H using 1
  · funext m
    simp only [Nat.cast_add,Nat.cast_one,blaschkeCoeff,neg_pow_two,mul_pow]
    dsimp [x]
    rw [←pow_mul,←pow_mul,mul_comm m 2]
    ring
  · simp only [Nat.cast_zero,zero_pow (by norm_num:2≠0),zero_mul,sub_zero]
    dsimp [x]
    field_simp
    <;> ring

end R587
