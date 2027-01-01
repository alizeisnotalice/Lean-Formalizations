module
public import R587.ActualCircleProductNorms
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder

theorem circleMode_norm (n:ℤ):‖circleMode n‖=1:=by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num:0≤(1:ℝ))).mpr
    intro z
    change ‖((z^n:Circle):ℂ)‖≤1
    rw [Circle.norm_coe]
  · have H:=ContinuousMap.norm_coe_le_norm (circleMode n) (1:Circle)
    change ‖(((1:Circle)^n:Circle):ℂ)‖≤_ at H
    rwa [Circle.norm_coe] at H

theorem blaschkeCoeff_abs_summable (δ:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    Summable (fun m:ℕ=>|blaschkeCoeff δ m|):=by
  apply (summable_nat_add_iff 1).mp
  have H:Summable (fun m:ℕ=>(1-δ)^m):=summable_geometric_of_lt_one (by linarith) (by linarith)
  convert H.mul_left (1-(1-δ)^2) using 1
  funext m
  rw [blaschkeCoeff,abs_mul,abs_neg,abs_of_nonneg (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]),
    abs_of_nonneg (pow_nonneg (by linarith:0≤1-δ) _)]

def circleWaveTerm (δ s:ℝ)(m:ℕ):C(Circle,ℂ):=
  ((blaschkeCoeff δ m:ℂ)*toeplitzPhase s^m)•circleMode (m:ℤ)

def circleWaveReverseTerm (δ s:ℝ)(m:ℕ):C(Circle,ℂ):=
  ((blaschkeCoeff δ m:ℂ)*toeplitzPhase s^m)•circleMode (-(m:ℤ))

theorem circleWaveTerm_norm (δ s:ℝ)(m:ℕ):‖circleWaveTerm δ s m‖=|blaschkeCoeff δ m|:=by
  rw [circleWaveTerm,norm_smul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,
    circleMode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem circleWaveReverseTerm_norm (δ s:ℝ)(m:ℕ):‖circleWaveReverseTerm δ s m‖=|blaschkeCoeff δ m|:=by
  rw [circleWaveReverseTerm,norm_smul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,
    circleMode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem circleWave_hasSum (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    HasSum (circleWaveTerm δ s) (circleWave δ s hδ hδ1):=by
  have hs:Summable (circleWaveTerm δ s):=(blaschkeCoeff_abs_summable δ hδ hδ1).of_norm_bounded
    (fun m=>le_of_eq (circleWaveTerm_norm δ s m))
  have he:(∑' m,circleWaveTerm δ s m)=circleWave δ s hδ hδ1:=by
    ext z
    have H:=hs.hasSum.mapL (ContinuousMap.evalCLM ℂ z)
    have H':HasSum (fun m:ℕ=>(blaschkeCoeff δ m:ℂ)*(toeplitzPhase s*(z:ℂ))^m)
        (blaschkeWave δ (toeplitzPhase s*(z:ℂ))):=
      blaschke_geometric_coeff hδ hδ1 (by rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one])
    have he:∀m:ℕ,(circleWaveTerm δ s m) z=(blaschkeCoeff δ m:ℂ)*(toeplitzPhase s*(z:ℂ))^m:=by
      intro m
      simp only [circleWaveTerm,ContinuousMap.smul_apply,smul_eq_mul,circleMode_apply,zpow_natCast,mul_pow]
      ring
    change HasSum (fun m=>circleWaveTerm δ s m z) ((∑' m,circleWaveTerm δ s m) z) at H
    simp_rw [he] at H
    exact H.unique H'
  rw [←he]
  exact hs.hasSum

theorem circleWaveReverse_hasSum (δ s:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    HasSum (circleWaveReverseTerm δ s) (circleWaveReverse δ s hδ hδ1):=by
  have hs:Summable (circleWaveReverseTerm δ s):=(blaschkeCoeff_abs_summable δ hδ hδ1).of_norm_bounded
    (fun m=>le_of_eq (circleWaveReverseTerm_norm δ s m))
  have he:(∑' m,circleWaveReverseTerm δ s m)=circleWaveReverse δ s hδ hδ1:=by
    ext z
    have H:=hs.hasSum.mapL (ContinuousMap.evalCLM ℂ z)
    have H':HasSum (fun m:ℕ=>(blaschkeCoeff δ m:ℂ)*(toeplitzPhase s*((z⁻¹:Circle):ℂ))^m)
        (blaschkeWave δ (toeplitzPhase s*((z⁻¹:Circle):ℂ))):=
      blaschke_geometric_coeff hδ hδ1 (by rw [norm_mul,toeplitzPhase_norm,Circle.norm_coe,mul_one])
    have he:∀m:ℕ,(circleWaveReverseTerm δ s m) z=(blaschkeCoeff δ m:ℂ)*(toeplitzPhase s*((z⁻¹:Circle):ℂ))^m:=by
      intro m
      simp only [circleWaveReverseTerm,ContinuousMap.smul_apply,smul_eq_mul,circleMode_apply,Circle.coe_inv,zpow_neg,zpow_natCast,mul_pow,inv_pow]
      ring
    change HasSum (fun m=>circleWaveReverseTerm δ s m z) ((∑' m,circleWaveReverseTerm δ s m) z) at H
    simp_rw [he] at H
    exact H.unique H'
  rw [←he]
  exact hs.hasSum

def circlePairTimeCoeff (δ α:ℝ):ℕ→C(Circle,ℂ)
  | 0=>((1-2*(δ:ℂ)))•1
  | m+1=>((blaschkeCoeff δ (m+1):ℂ)*toeplitzPhase (-α)^(m+1))•(circleMode ((m+1:ℕ):ℤ)+circleMode (-((m+1:ℕ):ℤ)))

theorem circlePairTimeCoeff_hasSum (δ α t:ℝ)(hδ:0<δ)(hδ1:δ≤1):
    HasSum (fun m:ℕ=>toeplitzPhase t^m•circlePairTimeCoeff δ α m) (circleWavePair δ (t-α) hδ hδ1):=by
  have H:=(circleWave_hasSum δ (t-α) hδ hδ1).add (circleWaveReverse_hasSum δ (t-α) hδ hδ1)
  apply (hasSum_nat_add_iff' 1).mp
  have H':= (hasSum_nat_add_iff' 1).mpr H
  simp only [Finset.sum_range_one,circleWaveTerm,circleWaveReverseTerm,blaschkeCoeff,pow_zero,mul_one,circleMode_zero,Int.ofNat_zero,neg_zero] at H'
  convert H' using 1
  · funext m
    simp only [circlePairTimeCoeff,smul_smul,smul_add,circleWaveTerm,circleWaveReverseTerm]
    -- common phase e^{i(t-alpha)} at every time degree
    have he:toeplitzPhase (t-α)=toeplitzPhase t*toeplitzPhase (-α):=by rw [toeplitzPhase_mul_add,sub_eq_add_neg]
    rw [he,mul_pow]
    simp only [blaschkeCoeff]
    push_cast
    ring
  · simp only [Finset.sum_range_one,pow_zero,one_smul,circlePairTimeCoeff,circleWavePair]
    module

end R587
