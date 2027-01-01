module
public import R587.ActualCornerWaveBasics
public import R587.ActualCornerChebUniform
public import R587.ActualCircleSignedCoefficients
@[expose] public section
noncomputable section
namespace R587
open Complex

def cornerWaveCoeff (δ α β:ℝ)(m:ℕ):ℂ:=
  (blaschkeCoeff δ m:ℂ)*(toeplitzPhase (-α)^m+toeplitzPhase (-β)^m)

def cornerWaveRawCoeff (δ α β:ℝ):ℕ→ℂ
  | 0=>1+2*cornerWaveCoeff δ α β 0
  | m+1=>2*cornerWaveCoeff δ α β (m+1)

theorem cornerWaveRawCoeff_zero (δ α β:ℝ):
    cornerWaveRawCoeff δ α β 0=((1-4*δ:ℝ):ℂ):=by
  simp [cornerWaveRawCoeff,cornerWaveCoeff,blaschkeCoeff]
  ring

theorem cornerWaveCoeff_bound (δ α β:ℝ)(m:ℕ):
    ‖cornerWaveCoeff δ α β m‖≤2*|blaschkeCoeff δ m|:=by
  unfold cornerWaveCoeff
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans_eq ?_
  simp [norm_pow,toeplitzPhase_norm]
  ring

theorem cornerWaveRawCoeff_succ_bound (δ α β:ℝ)(m:ℕ):
    ‖cornerWaveRawCoeff δ α β (m+1)‖≤4*|blaschkeCoeff δ (m+1)|:=by
  rw [cornerWaveRawCoeff,norm_mul,Complex.norm_ofNat]
  linarith [cornerWaveCoeff_bound δ α β (m+1)]

theorem cornerWaveRawCoeff_succ_sq_bound (δ α β:ℝ)(m:ℕ):
    ‖cornerWaveRawCoeff δ α β (m+1)‖^2≤16*(blaschkeCoeff δ (m+1))^2:=by
  have H:=pow_le_pow_left₀ (norm_nonneg _) (cornerWaveRawCoeff_succ_bound δ α β m) 2
  rwa [mul_pow,sq_abs,show (4:ℝ)^2=16 by norm_num] at H

theorem cornerWaveRawCoeff_square_summable {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    Summable (fun m=>‖cornerWaveRawCoeff δ α β m‖^2):=by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _)
    (fun m=>cornerWaveRawCoeff_succ_sq_bound δ α β m)
  exact ((summable_nat_add_iff 1).mpr (blaschkeCoeff_mass hδ hδ1).summable).mul_left 16

def cornerWaveNormSq (δ α β:ℝ):ℝ:=∑'m,‖cornerWaveRawCoeff δ α β m‖^2

theorem cornerWaveNormSq_bounds {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    (1-4*δ)^2≤cornerWaveNormSq δ α β ∧
      cornerWaveNormSq δ α β≤(1-4*δ)^2+32*δ:=by
  have H:=cornerWaveRawCoeff_square_summable hδ hδ1 α β
  have hS:HasSum (fun m:ℕ=>(blaschkeCoeff δ (m+1))^2) (2*δ-δ^2):=by
    have h:=(hasSum_nat_add_iff' 1).mpr (blaschkeCoeff_mass hδ hδ1)
    simpa [blaschkeCoeff] using h
  have hTail:Summable (fun m:ℕ=>‖cornerWaveRawCoeff δ α β (m+1)‖^2):=(summable_nat_add_iff 1).mpr H
  have hUpper:=hTail.tsum_le_tsum (cornerWaveRawCoeff_succ_sq_bound δ α β) (hS.summable.mul_left 16)
  rw [tsum_mul_left,hS.tsum_eq] at hUpper
  have hEq:cornerWaveNormSq δ α β=(1-4*δ)^2+∑'m:ℕ,‖cornerWaveRawCoeff δ α β (m+1)‖^2:=by
    unfold cornerWaveNormSq
    rw [←H.sum_add_tsum_nat_add 1,Finset.sum_range_one,cornerWaveRawCoeff_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hEq]
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg fun _=>sq_nonneg _)
  · linarith [sq_nonneg δ]

theorem cornerWaveNormSq_small {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ):
    (1/2:ℝ)≤cornerWaveNormSq δ α β∧|cornerWaveNormSq δ α β-1|≤40*δ:=by
  have H:=cornerWaveNormSq_bounds hδ (by linarith) α β
  constructor
  · nlinarith [sq_nonneg (4*δ-1/4)]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg δ,mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]

def cornerWaveNormalizedCoeff (δ α β:ℝ)(m:ℕ):ℂ:=
  (Real.sqrt (cornerWaveNormSq δ α β))⁻¹ •cornerWaveRawCoeff δ α β m

theorem cornerWaveNormalizedCoeff_sq {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ)(m:ℕ):
    ‖cornerWaveNormalizedCoeff δ α β m‖^2=‖cornerWaveRawCoeff δ α β m‖^2/cornerWaveNormSq δ α β:=by
  have hB:0<cornerWaveNormSq δ α β:=lt_of_lt_of_le (by norm_num) (cornerWaveNormSq_small hδ hδ1 α β).1
  unfold cornerWaveNormalizedCoeff
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(Real.sqrt (cornerWaveNormSq δ α β))⁻¹),
    mul_pow,inv_pow,Real.sq_sqrt hB.le,div_eq_mul_inv,mul_comm]

theorem cornerWaveNormalizedCoeff_mass {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ):
    HasSum (fun m=>‖cornerWaveNormalizedCoeff δ α β m‖^2) 1:=by
  have hB:0<cornerWaveNormSq δ α β:=lt_of_lt_of_le (by norm_num) (cornerWaveNormSq_small hδ hδ1 α β).1
  simp_rw [cornerWaveNormalizedCoeff_sq hδ hδ1 α β]
  have H:=(cornerWaveRawCoeff_square_summable hδ (by linarith) α β).hasSum.div_const (cornerWaveNormSq δ α β)
  change HasSum _ (cornerWaveNormSq δ α β/cornerWaveNormSq δ α β) at H
  rwa [div_self hB.ne'] at H

theorem cornerWaveNormalizedCoeff_moment {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)(α β:ℝ)(r:ℕ):
    r=1∨r=2→Summable (fun m:ℕ=>(m:ℝ)^r*‖cornerWaveNormalizedCoeff δ α β m‖^2)∧
      (∑'m:ℕ,(m:ℝ)^r*‖cornerWaveNormalizedCoeff δ α β m‖^2)≤
        if r=1 then 32 else 64/δ:=by
  intro hr
  have hB:0<cornerWaveNormSq δ α β:=lt_of_lt_of_le (by norm_num) (cornerWaveNormSq_small hδ hδ1 α β).1
  have hBInv:(cornerWaveNormSq δ α β)⁻¹≤2:=by
    rw [←one_div]
    apply (div_le_iff₀ hB).mpr
    linarith [(cornerWaveNormSq_small hδ hδ1 α β).1]
  have hPoint:∀m:ℕ,(m:ℝ)^r*‖cornerWaveNormalizedCoeff δ α β m‖^2≤
      32*((m:ℝ)^r*(blaschkeCoeff δ m)^2):=by
    intro m
    cases m with
    | zero=>rcases hr with rfl|rfl <;> simp
    | succ m=>
      rw [cornerWaveNormalizedCoeff_sq hδ hδ1 α β,div_eq_mul_inv]
      have H:=mul_le_mul (cornerWaveRawCoeff_succ_sq_bound δ α β m) hBInv (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)
  have hS:Summable (fun m:ℕ=>(m:ℝ)^r*(blaschkeCoeff δ m)^2):=by
    rcases hr with rfl|rfl
    · simpa using (blaschkeCoeff_first_moment hδ (by linarith)).summable
    · exact (blaschkeCoeff_second_moment hδ (by linarith)).summable
  have hFinite:=Summable.of_nonneg_of_le (fun _=>by positivity) hPoint (hS.mul_left 32)
  refine ⟨hFinite,?_⟩
  have H:=hFinite.tsum_le_tsum hPoint (hS.mul_left 32)
  rw [tsum_mul_left] at H
  rcases hr with rfl|rfl
  · simpa [(blaschkeCoeff_first_moment hδ (by linarith)).tsum_eq] using H
  · rw [(blaschkeCoeff_second_moment hδ (by linarith)).tsum_eq] at H
    simp only [show (2:ℕ)≠1 by decide,if_false]
    refine H.trans ?_
    have hDen:0<1-(1-δ)^2:=by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hDen hδ).mpr
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]

end R587
