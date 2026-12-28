module
public import R552.ActualUniformOneLower
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformOneFinite_lower {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) (N : ℕ) :
    (∑ k∈Finset.range N, (2:ℝ)*ρ^(k+1)/(4*(k+1:ℝ)^2-1))≤1-uniformRadiusR 1 ρ := by
  rw [uniformRadiusR_one_deficit hρ hρ']
  let f (k:ℕ) (s:ℝ) := ρ^(k+1)*(s^(2*k)-s^(2*k+2))
  have hInt (k:ℕ) : ∫ s in (0:ℝ)..1,f k s=2*ρ^(k+1)/(4*(k+1:ℝ)^2-1) := by
    unfold f
    have hP (a:ℕ) : IntervalIntegrable (fun x:ℝ=>x^a) volume 0 1 := (continuous_id.pow a).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (hP (2*k)) (hP (2*k+2)),
      integral_pow,integral_pow]
    simp only [one_pow,zero_pow (show 2*k+1≠0 by omega),zero_pow (show 2*k+2+1≠0 by omega),sub_zero,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    have h1 : 0<(2*k+1:ℝ) := by positivity
    have h2 : 0<(2*k+2+1:ℝ) := by positivity
    have h3 : 0<4*(k+1:ℝ)^2-1 := by nlinarith [show 0≤(k:ℝ) by positivity]
    rw [show 4*(k+1:ℝ)^2-1=(2*(k:ℝ)+1)*(2*(k:ℝ)+2+1) by ring]
    field_simp [h1.ne',h2.ne'] <;> ring
  simp_rw [←hInt]
  have hFInt (k:ℕ) : IntervalIntegrable (f k) volume 0 1 :=
    (show Continuous (f k) from continuous_const.mul ((continuous_id.pow _).sub (continuous_id.pow _))).intervalIntegrable _ _
  rw [←intervalIntegral.integral_finsetSum (s:=Finset.range N) (fun k _=>hFInt k)]
  have hden (s:ℝ) (hs:s∈Icc 0 1) : 0<1-ρ*s^2 := by
    have H : s^2≤1 := by nlinarith [mul_self_le_mul_self hs.1 hs.2]
    nlinarith [mul_le_mul_of_nonneg_left H hρ.le]
  have hG : ContinuousOn (fun s:ℝ=>ρ*(1-s^2)/(1-ρ*s^2)) (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuous_id.pow 2).continuousOn)).div
      (continuousOn_const.sub (continuousOn_const.mul (continuous_id.pow 2).continuousOn)) (fun s hs=>(hden s hs).ne')
  apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    ((show Continuous (fun s=>∑ k∈Finset.range N,f k s) from continuous_finsetSum _ (fun k _=>continuous_const.mul ((continuous_id.pow _).sub (continuous_id.pow _)))).intervalIntegrable _ _)
    (hG.intervalIntegrable_of_Icc (by norm_num))
  intro s hs
  have hq : 0≤ρ*s^2 := by positivity [hs.1]
  have hq' : ρ*s^2<1 := by linarith [hden s hs]
  have H : ∑ k∈Finset.range N, (ρ*s^2)^k ≤ 1/(1-ρ*s^2) := by
    apply (le_div_iff₀ (hden s hs)).mpr
    have H := geom_sum_mul (ρ*s^2) N
    nlinarith [pow_nonneg hq N]
  have hS : ∑ k∈Finset.range N,f k s=ρ*(1-s^2)*(∑ k∈Finset.range N,(ρ*s^2)^k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    unfold f
    rw [pow_add ρ,pow_one,pow_mul s,pow_add s,mul_pow]
    ring
  rw [hS]
  have hF : 0≤ρ*(1-s^2) := by nlinarith [mul_nonneg hρ.le (show 0≤1-s^2 by nlinarith [mul_self_le_mul_self hs.1 hs.2])]
  exact (mul_le_mul_of_nonneg_left H hF).trans_eq (by ring)

end R552
