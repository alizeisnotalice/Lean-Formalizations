module

public import R248.ActualShellInput
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import R248.ActualCubeFiber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! ## R248.ActualShellCount -/

@[expose] public section

namespace R248.Actual
open Real Finset Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1300000

def shellCount (d:ℕ):ℕ:=⌊Real.log (d:ℝ)/(16*Real.log 8)⌋₊

theorem shellCount_log_lower {d:ℕ} (hd:2≤ d)
    (hlog:32*Real.log 8≤ Real.log (d:ℝ)):
    Real.log ((d:ℝ)+2)/(64*Real.log 8)≤(shellCount d:ℝ):=by
  have hdR:(2:ℝ)≤ d:=by exact_mod_cast hd
  have h8:0< Real.log 8:=Real.log_pos (by norm_num)
  have H:=Nat.lt_floor_add_one (Real.log (d:ℝ)/(16*Real.log 8))
  have hZ:2≤ Real.log (d:ℝ)/(16*Real.log 8):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have hK:Real.log (d:ℝ)/(32*Real.log 8)≤(shellCount d:ℝ):=by
    unfold shellCount
    have HE:Real.log (d:ℝ)/(32*Real.log 8)=(Real.log (d:ℝ)/(16*Real.log 8))/2:=by ring
    rw [HE]
    linarith
  have hD:(d:ℝ)+2≤(d:ℝ)^2:=by nlinarith
  have hL:=Real.log_le_log (by positivity : 0<(d:ℝ)+2) hD
  rw [Real.log_pow] at hL
  norm_num at hL
  refine le_trans ?_ hK
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hL h8.le]

theorem shellCount_frequency {d:ℕ} (hd:2≤ d) (hlog:16*Real.log Real.pi≤ Real.log (d:ℝ))
    (b:GeometricBasis) {k:ℕ} (hk:k∈range (shellCount d)):
    shellFrequency b k≤(d:ℝ)^((1:ℝ)/8):=by
  have hdR:1≤(d:ℝ):=by exact_mod_cast Nat.le_trans (by norm_num:1≤2) hd
  have h8:0< Real.log 8:=Real.log_pos (by norm_num)
  have H:=Nat.floor_le (show 0≤ Real.log (d:ℝ)/(16*Real.log 8) by exact div_nonneg (Real.log_nonneg hdR) (by positivity))
  change (shellCount d:ℝ)≤_ at H
  have hK:k+1≤ shellCount d:=by exact Nat.succ_le_iff.mpr (Finset.mem_range.mp hk)
  have hK':(k:ℝ)+1≤(shellCount d:ℝ):=by exact_mod_cast hK
  have hKR:(k:ℝ)+1≤ Real.log (d:ℝ)/(16*Real.log 8):=hK'.trans H
  have hpow:(8:ℝ)^(k+1)≤(d:ℝ)^((1:ℝ)/16):=by
    apply (Real.log_le_log_iff (by positivity : (0:ℝ)<(8:ℝ)^(k+1)) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hdR) _)).mp
    rw [Real.log_pow,Real.log_rpow (by positivity : 0<(d:ℝ))]
    push_cast
    have HH:((k:ℝ)+1)*(16*Real.log 8)≤ Real.log (d:ℝ):=(le_div_iff₀ (by positivity)).mp hKR
    nlinarith
  have hPi:Real.pi≤(d:ℝ)^((1:ℝ)/16):=by
    apply (Real.log_le_log_iff Real.pi_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hdR) _)).mp
    rw [Real.log_rpow (by positivity : 0<(d:ℝ))]
    linarith
  have hc:(match b with | .ball=>1 | .cube=>Real.pi)≤ Real.pi:=by
    cases b
    · change 1≤ Real.pi;linarith [Real.pi_gt_three]
    · exact le_rfl
  have hc0:0≤(match b with | .ball=>1 | .cube=>Real.pi):=by cases b <;> positivity
  unfold shellFrequency
  calc
    _≤(d:ℝ)^((1:ℝ)/16)*(d:ℝ)^((1:ℝ)/16):=
      mul_le_mul (hc.trans hPi) hpow (by positivity) (by positivity)
    _=_:=by rw [←Real.rpow_add (by positivity : 0<(d:ℝ))];norm_num

theorem shellFrequency_sum_bound (b:GeometricBasis) (K:ℕ) {L:ℝ} (hL:0≤ L)
    (hf:∀ k∈range K,shellFrequency b k≤ L):
    (∑ k∈range K,shellFrequency b k)≤(8/7:ℝ)*L:=by
  cases K with
  | zero=>simp;positivity
  | succ k=>
    let c:ℝ:=match b with | .ball=>1 | .cube=>Real.pi
    have hc:0≤ c:=by cases b <;> positivity
    have hE:∀ j:ℕ,shellFrequency b j=8*c*8^j:=by
      intro j
      unfold shellFrequency c
      cases b <;> simp only [pow_succ] <;> ring
    simp_rw [hE,←Finset.mul_sum,geom_sum_eq (by norm_num:(8:ℝ)≠1)]
    have hTop:shellFrequency b k≤ L:=hf k (Finset.mem_range.mpr (by omega))
    rw [hE] at hTop
    have H:8*c*((8:ℝ)^(k+1)-1)/(8-1)≤(8/7:ℝ)*L:=by
      rw [pow_succ]
      nlinarith
    calc
      _=8*c*((8:ℝ)^(k+1)-1)/(8-1):=by ring
      _≤_:=H


theorem shellFrequency_recip_sum_bound (b:GeometricBasis) (K:ℕ):
    ∑ k∈range K,(shellFrequency b k)⁻¹≤1:=by
  have H:∀ j:ℕ,(2:ℝ)^(j+1)≤ shellFrequency b j:=by
    intro j
    unfold shellFrequency
    have hC:1≤(match b with | .ball=>1 | .cube=>Real.pi):=by
      cases b
      · exact le_rfl
      · change 1≤ Real.pi;linarith [Real.pi_gt_three]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)≤8) (j+1)).trans (le_mul_of_one_le_left (by positivity) hC)
  calc
    _≤∑ k∈range K,((2:ℝ)^(k+1))⁻¹:=Finset.sum_le_sum fun j _=>(inv_le_inv₀ (shellFrequency_pos b j) (by positivity)).mpr (H j)
    _=∑ k∈range K,((1/2:ℝ)^(k+1)):=by simp only [one_div,inv_pow]
    _≤_:=by
      have HH:∀ k:ℕ,(∑ j∈range k,((1/2:ℝ)^(j+1)))=1-(1/2:ℝ)^k:=by
        intro k
        induction k with
        | zero=>simp
        | succ k ih=>rw [Finset.sum_range_succ,ih,pow_succ];ring
      rw [HH]
      exact sub_le_self _ (by positivity)

end
end R248.Actual

end

/-! ## R248.ActualShellLargeDimension -/

@[expose] public section

namespace R248.Actual
open Real Filter Finset
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def shellFrequencyCap (d:ℕ):ℝ:=(d:ℝ)^((1:ℝ)/8)

def ShellDimensionGood (d:ℕ):Prop:=
  256≤ d ∧ 32*Real.log 8≤ Real.log (d:ℝ) ∧ 16*Real.log Real.pi≤ Real.log (d:ℝ) ∧
  32000≤(d:ℝ)^((1:ℝ)/4)

theorem shell_dimension_eventually:∀ᶠ d:ℕ in atTop,ShellDimensionGood d:=by
  have hLog:Tendsto (fun d:ℕ=>Real.log (d:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQuarter:Tendsto (fun d:ℕ=>(d:ℝ)^((1:ℝ)/4)) atTop atTop:=
    (tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (256:ℕ),hLog.eventually_ge_atTop (32*Real.log 8),
    hLog.eventually_ge_atTop (16*Real.log Real.pi),hQuarter.eventually_ge_atTop 32000] with d hd h1 h2 h3
  exact ⟨hd,h1,h2,h3⟩

theorem shell_dimension_parameters {d:ℕ} (hd:ShellDimensionGood d):
    0< shellFrequencyCap d ∧ shellFrequencyCap d≤ Real.sqrt (d:ℝ) ∧
      8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequencyCap d)^2) ∧
      1/(d:ℝ)≤1/(2000*(shellFrequencyCap d)^2) ∧
      1+8/Real.sqrt (d:ℝ)<1+(1/1000:ℝ)/(shellFrequencyCap d)^2:=by
  let U:ℝ:=(d:ℝ)^((1:ℝ)/4)
  have hD:(256:ℝ)≤ d:=by exact_mod_cast hd.1
  have hD0:0<(d:ℝ):=by linarith
  have hU:32000≤ U:=hd.2.2.2
  have hUp:0< U:=by linarith
  have hL:0< shellFrequencyCap d:=Real.rpow_pos_of_pos hD0 _
  have hL2:(shellFrequencyCap d)^2=U:=by
    unfold shellFrequencyCap U
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le]
    norm_num
  have hU2:U^2=Real.sqrt (d:ℝ):=by
    unfold U
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le,Real.sqrt_eq_rpow]
    norm_num
  have hU4:U^4=(d:ℝ):=by
    unfold U
    rw [←Real.rpow_natCast,←Real.rpow_mul hD0.le]
    norm_num
  have hCap:shellFrequencyCap d≤ Real.sqrt (d:ℝ):=by
    unfold shellFrequencyCap
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤(d:ℝ)) (by norm_num)
  have hM:8/Real.sqrt (d:ℝ)≤1/(4000*(shellFrequencyCap d)^2):=by
    rw [hL2,←hU2]
    apply (div_le_div_iff₀ (sq_pos_of_pos hUp) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) hUp.le]
  have hD':1/(d:ℝ)≤1/(2000*(shellFrequencyCap d)^2):=by
    rw [hL2,←hU4]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H1:1≤ U:=by linarith
    have H2:U^2≤ U^4:=pow_le_pow_right₀ H1 (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) hUp.le]
  have hS:1+8/Real.sqrt (d:ℝ)<1+(1/1000:ℝ)/(shellFrequencyCap d)^2:=by
    apply add_lt_add_right (hM.trans_lt ?_) _
    rw [hL2,show 1/(4000*U)=(1/4000:ℝ)/U by ring]
    exact div_lt_div_of_pos_right (by norm_num) hUp
  exact ⟨hL,hCap,hM,hD',hS⟩

def lacunaryUniversal:ℝ:=(1/2000:ℝ)^3/(Real.sqrt 6*(3/10:ℝ)^2)

def sharpLowerCoeff:ℝ:=lacunaryUniversal/Real.sqrt (64*Real.log 8)

theorem sharpLowerCoeff_pos:0< sharpLowerCoeff:=by
  unfold sharpLowerCoeff lacunaryUniversal
  have H:0< Real.log 8:=Real.log_pos (by norm_num)
  positivity

theorem shell_lacunary_sqrt_lower {d:ℕ} (hd:ShellDimensionGood d):
    sharpLowerCoeff*Real.sqrt (Real.log ((d:ℝ)+2))≤ lacunaryUniversal*Real.sqrt (shellCount d):=by
  have h8:0< Real.log 8:=Real.log_pos (by norm_num)
  have hC:0< lacunaryUniversal:=by unfold lacunaryUniversal;positivity
  have hK:=shellCount_log_lower (Nat.le_trans (by norm_num : 2≤256) hd.1) hd.2.1
  have hD:(256:ℝ)≤ d:=by exact_mod_cast hd.1
  have hL:0≤ Real.log ((d:ℝ)+2):=Real.log_nonneg (by linarith)
  have H:=Real.sqrt_le_sqrt hK
  rw [Real.sqrt_div hL] at H
  unfold sharpLowerCoeff
  exact (show lacunaryUniversal/Real.sqrt (64*Real.log 8)*Real.sqrt (Real.log ((d:ℝ)+2))=
    lacunaryUniversal*(Real.sqrt (Real.log ((d:ℝ)+2))/Real.sqrt (64*Real.log 8)) from by ring).trans_le (mul_le_mul_of_nonneg_left H hC.le)

theorem shell_large_error_absorb (E:ℝ) (hE:0≤ E):
    ∀ᶠ d:ℕ in atTop,ShellDimensionGood d ∧
      0≤ lacunaryUniversal*Real.sqrt (shellCount d)-E ∧
      (sharpLowerCoeff/2)*Real.sqrt (Real.log ((d:ℝ)+2))≤ lacunaryUniversal*Real.sqrt (shellCount d)-E:=by
  have hC:=sharpLowerCoeff_pos
  have hLog:Tendsto (fun d:ℕ=>Real.log (d:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [shell_dimension_eventually,hLog.eventually_ge_atTop ((2*E/sharpLowerCoeff)^2)] with d hd hL
  have hD0:0<(d:ℝ):=by
    have H:(256:ℝ)≤ d:=by exact_mod_cast hd.1
    linarith
  have H:=Real.log_le_log hD0 (by linarith : (d:ℝ)≤(d:ℝ)+2)
  have hZ:2*E/sharpLowerCoeff≤ Real.sqrt (Real.log ((d:ℝ)+2)):=
    (Real.le_sqrt (by positivity) ((sq_nonneg _).trans (hL.trans H))).mpr (hL.trans H)
  have hB:2*E≤ sharpLowerCoeff*Real.sqrt (Real.log ((d:ℝ)+2)):=
    (div_le_iff₀ hC).mp hZ |>.trans_eq (by ring)
  have hA:=shell_lacunary_sqrt_lower hd
  have hA':0≤ lacunaryUniversal*Real.sqrt (shellCount d)-E:=by linarith
  have H':(sharpLowerCoeff/2)*Real.sqrt (Real.log ((d:ℝ)+2))≤ lacunaryUniversal*Real.sqrt (shellCount d)-E:=by
    rw [div_mul_eq_mul_div]
    linarith
  exact ⟨hd,hA',H'⟩

end
end R248.Actual

end

/-! ## R248.ActualUniformFinish -/

@[expose] public section

/-! Finite initial-segment absorption, once the actual sharp large-d
bounds are proved. Both endpoints below use the genuine norm. -/
namespace R248.Actual
open Real MeasureTheory Filter
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem sharp_log_sqrt_pos (d:ℕ):0< Real.sqrt (Real.log ((d:ℝ)+2)):=
  Real.sqrt_pos.2 (Real.log_pos (by linarith [show (0:ℝ)≤ d from Nat.cast_nonneg d]))

theorem fixedDim_full_vector_upper {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent):
    fullRieszVectorNorm hd b p≤ ENNReal.ofReal (max 1 (fixedDimRieszBound d)):=by
  apply full_vector_of_truncated_two_bound hd b p (zero_le_one.trans (le_max_left _ _))
  exact (fixedDim_truncated_vector_bound hd b .two).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem fixedDim_full_scalar_finite {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    fullRieszNorm hd b p j<∞:=
  ((full_scalar_le_vector hd b p j).trans (fixedDim_full_vector_upper hd b p)).trans_lt ENNReal.ofReal_lt_top

def fixedDimLowerCoeff {d:ℕ} (hd:0< d):ℝ:=
    (min (min (fullRieszNorm hd .ball .one ⟨0,hd⟩).toReal (fullRieszNorm hd .ball .two ⟨0,hd⟩).toReal)
      (min (fullRieszNorm hd .cube .one ⟨0,hd⟩).toReal (fullRieszNorm hd .cube .two ⟨0,hd⟩).toReal))/
      Real.sqrt (Real.log ((d:ℝ)+2))

theorem fixedDimLowerCoeff_pos {d:ℕ} (hd:0< d):0< fixedDimLowerCoeff hd:=by
  unfold fixedDimLowerCoeff
  have h (b:GeometricBasis) (p:OscExponent):0<(fullRieszNorm hd b p ⟨0,hd⟩).toReal:=
    ENNReal.toReal_pos (fixedDim_full_scalar_pos hd b p _).ne' (fixedDim_full_scalar_finite hd b p _).ne
  exact div_pos (lt_min (lt_min (h .ball .one) (h .ball .two)) (lt_min (h .cube .one) (h .cube .two))) (sharp_log_sqrt_pos d)

theorem fixedDimLowerCoeff_bound {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent):
    ENNReal.ofReal (fixedDimLowerCoeff hd*Real.sqrt (Real.log ((d:ℝ)+2)))≤ fullRieszNorm hd b p ⟨0,hd⟩:=by
  have h:=fixedDim_full_scalar_finite hd b p ⟨0,hd⟩
  rw [←ENNReal.ofReal_toReal h.ne]
  apply ENNReal.ofReal_le_ofReal
  unfold fixedDimLowerCoeff
  rw [div_mul_cancel₀ _ (sharp_log_sqrt_pos d).ne']
  cases b <;> cases p
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def fixedDimUpperCoeff (d:ℕ):ℝ:=
    max 1 (fixedDimRieszBound d)/Real.sqrt (Real.log ((d:ℝ)+2))

theorem fixedDimUpperCoeff_pos (d:ℕ):0< fixedDimUpperCoeff d:=
  div_pos (zero_lt_one.trans_le (le_max_left _ _)) (sharp_log_sqrt_pos d)

theorem fixedDimUpperCoeff_bound {d:ℕ} (hd:0< d) (b:GeometricBasis) (p:OscExponent):
    fullRieszVectorNorm hd b p≤ ENNReal.ofReal (fixedDimUpperCoeff d*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  unfold fixedDimUpperCoeff
  rw [div_mul_cancel₀ _ (sharp_log_sqrt_pos d).ne']
  exact fixedDim_full_vector_upper hd b p

theorem finite_initial_dim_bounds (D:ℕ):
    ∃ c C:ℝ,0< c ∧ 0< C ∧ ∀ d:ℕ,(hd:0< d)→d≤ D→∀ b p,
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤ fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszVectorNorm hd b p≤ ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  induction D with
  | zero=>exact ⟨1,1,by norm_num,by norm_num,fun d hd hD=>by omega⟩
  | succ D ih=>
    obtain ⟨c,C,hc,hC,hB⟩:=ih
    have hd':0< D+1:=by omega
    let c':=fixedDimLowerCoeff hd'
    let C':=fixedDimUpperCoeff (D+1)
    refine ⟨min c c',max C C',lt_min hc (fixedDimLowerCoeff_pos hd'),
      hC.trans_le (le_max_left _ _),?_⟩
    intro d hd hD b p
    by_cases h:d≤ D
    · obtain ⟨hl,hu⟩:=hB d hd h b p
      exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans hl,
        hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))⟩
    · have he:d=D+1:=by omega
      subst d
      exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))).trans
        (fixedDimLowerCoeff_bound hd b p),
        (fixedDimUpperCoeff_bound hd b p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))⟩

theorem finish_uniform_actual_bounds (c C:ℝ) (hc:0< c) (hC:0< C)
    (h:∀ᶠ d:ℕ in atTop,∀ (hd:0< d) (b:GeometricBasis) (p:OscExponent),
      ENNReal.ofReal (c*Real.sqrt (Real.log ((d:ℝ)+2)))≤ fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszVectorNorm hd b p≤ ENNReal.ofReal (C*Real.sqrt (Real.log ((d:ℝ)+2)))):
    ∃ c' C':ℝ,0< c' ∧ 0< C' ∧ ∀ d:ℕ,(hd:0< d)→∀ b p,
      ENNReal.ofReal (c'*Real.sqrt (Real.log ((d:ℝ)+2)))≤ fullRieszNorm hd b p ⟨0,hd⟩ ∧
      fullRieszNorm hd b p ⟨0,hd⟩≤ fullRieszVectorNorm hd b p ∧
      fullRieszVectorNorm hd b p≤ ENNReal.ofReal (C'*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  obtain ⟨D,hD⟩:=eventually_atTop.1 h
  obtain ⟨a,B,ha,hB,hSmall⟩:=finite_initial_dim_bounds D
  refine ⟨min c a,max C B,lt_min hc ha,hC.trans_le (le_max_left _ _),?_⟩
  intro d hd b p
  by_cases hLarge:D≤ d
  · obtain ⟨hl,hu⟩:=hD d hLarge hd b p
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))).trans hl,
      full_scalar_le_vector hd b p _,hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))⟩
  · obtain ⟨hl,hu⟩:=hSmall d hd (by omega) b p
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))).trans hl,
      full_scalar_le_vector hd b p _,hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))⟩

end
end R248.Actual

end

/-! ## R248.ActualCubeFreeze -/

@[expose] public section

/-! Actual algebra of the transverse-radius freeze from §6. The arguments
are real coordinate quantities, regardless of the later angular receiver. -/
namespace R248.Actual
open Real Finset Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

theorem sin_difference_bound (a b:ℝ):|Real.sin a-Real.sin b|≤ |a-b|:=by
  rw [Real.sin_sub_sin,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _≤(2*|Real.sin ((a-b)/2)|)*1:=mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _≤_:=by rw [mul_one];have H:=Real.abs_sin_le_abs (x:=(a-b)/2);rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H;linarith

theorem cube_transverse_freeze_geometry {d s₀ t:ℝ}
    (hd:256≤ d) (h₀:|s₀-1|≤4/Real.sqrt d) (ht:|t|≤1):
    let s:=Real.sqrt (s₀^2+(3/d)*t^2)
    let z:=Real.sqrt 3*t/s
    let z₀:=Real.sqrt 3*t/s₀
    0< s₀ ∧ 0< s ∧ s₀≤ s ∧ |s-s₀|≤3/d ∧
      |z-z₀|≤12/d ∧ |s-1|≤8/Real.sqrt d ∧ |z|≤ |z₀| ∧
      1≤ Real.sqrt 3/s₀:=by
  dsimp only
  let s:=Real.sqrt (s₀^2+(3/d)*t^2)
  let z:=Real.sqrt 3*t/s
  let z₀:=Real.sqrt 3*t/s₀
  have hd0:0< d:=by linarith
  have hsd:16≤ Real.sqrt d:=(Real.le_sqrt (by norm_num) hd0.le).mpr (by linarith)
  have hDev:4/Real.sqrt d≤1/4:=by apply (div_le_iff₀ (Real.sqrt_pos.2 hd0)).mpr;linarith
  have hlo:3/4≤ s₀:=by linarith [(abs_le.mp (h₀.trans hDev)).1]
  have hhi:s₀≤5/4:=by linarith [(abs_le.mp (h₀.trans hDev)).2]
  have hp:0< s₀:=by linarith
  have hs:0< s:=Real.sqrt_pos.2 (by positivity)
  have hs2:s^2=s₀^2+(3/d)*t^2:=Real.sq_sqrt (by positivity)
  have hs0:s₀≤ s:=(Real.le_sqrt hp.le (by positivity)).mpr (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
  have ht2:t^2≤1:=by rw [←sq_abs];exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by norm_num)
  have hProd:0≤(s-s₀)*(s+s₀-1):=mul_nonneg (sub_nonneg.mpr hs0) (by linarith)
  have hDiff:0≤ s-s₀:=sub_nonneg.mpr hs0
  have hD:s-s₀≤3/d:=by
    have hP:0≤3/d*(1-t^2):=mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hZ:|z-z₀|≤12/d:=by
    have hE:z-z₀=Real.sqrt 3*t*(s₀-s)/(s*s₀):=by
      unfold z z₀
      field_simp [hs.ne',hp.ne'] <;> ring
    rw [hE,abs_div,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (mul_pos hs hp),
      abs_of_nonpos (by linarith : s₀-s≤0)]
    apply (div_le_iff₀ (mul_pos hs hp)).mpr
    have hS3:Real.sqrt 3≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have H1:Real.sqrt 3*|t|≤2:=by
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht).trans hS3
    have H2:Real.sqrt 3*|t| *  -(s₀-s)≤6/d:=by
      have HH:=mul_le_mul H1 (show -(s₀-s)≤3/d by linarith) (by linarith : 0≤-(s₀-s)) (by norm_num : 0≤(2:ℝ))
      exact HH.trans_eq (by ring)
    have H3:1/2≤ s*s₀:=by
      have H:=mul_le_mul_of_nonneg_right hs0 hp.le
      nlinarith
    exact H2.trans (by rw [show 6/d=(12/d)*(1/2:ℝ) by ring];exact mul_le_mul_of_nonneg_left H3 (by positivity))
  have hD':|s-s₀|≤3/d:=by rw [abs_of_nonneg hDiff];exact hD
  have hTime:3/d≤4/Real.sqrt d:=by
    apply (div_le_div_iff₀ hd0 (Real.sqrt_pos.2 hd0)).2
    have H:=Real.sq_sqrt hd0.le
    nlinarith [mul_nonneg (Real.sqrt_nonneg d) (show 0≤4*Real.sqrt d-3 by linarith)]
  have hNear:|s-1|≤8/Real.sqrt d:=by
    have H:=abs_sub_le s s₀ 1
    rw [show 8/Real.sqrt d=4/Real.sqrt d+4/Real.sqrt d by ring]
    exact H.trans (add_le_add (hD'.trans hTime) h₀)
  have hAbs:|z|≤ |z₀|:=by
    unfold z z₀
    rw [abs_div,abs_div,abs_of_pos hs,abs_of_pos hp]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp hs0
  have hRange:1≤ Real.sqrt 3/s₀:=by
    apply (le_div_iff₀ hp).mpr
    have H:(5/4:ℝ)≤ Real.sqrt 3:=(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨hp,hs,hs0,hD',hZ,hNear,hAbs,hRange⟩

theorem freeze_sine_coefficients {K:ℕ} (wfreq:ℕ→ℝ) (a b:ℕ→ℝ)
    {A L Δz Δs z w:ℝ} (hA:0≤ A) (hL:0≤ L) (hΔz:0≤Δz) (hΔs:0≤Δs)
    (hz:|z-w|≤Δz) (hwfreq:∀ k∈range K,0≤ wfreq k)
    (ha:∀ k∈range K,|a k-b k|≤ L*(1+wfreq k)*Δs)
    (hb:∀ k∈range K,|b k|≤ A):
    |(∑ k∈range K,a k*Real.sin (wfreq k*z))-(∑ k∈range K,b k*Real.sin (wfreq k*w))|≤
      L*Δs*(K+∑ k∈range K,wfreq k)+A*Δz*∑ k∈range K,wfreq k:=by
  rw [←Finset.sum_sub_distrib]
  have ht:∀ k∈range K, |a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)|≤
     L*(1+wfreq k)*Δs+A*wfreq k*Δz:=by
    intro k hk
    have H: a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)=
       (a k-b k)*Real.sin (wfreq k*z)+b k*(Real.sin (wfreq k*z)-Real.sin (wfreq k*w)):=by ring
    rw [H]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (ha k hk)
    · have H':|Real.sin (wfreq k*z)-Real.sin (wfreq k*w)|≤ wfreq k*Δz:=by
        refine (sin_difference_bound _ _).trans ?_
        rw [←mul_sub,abs_mul,abs_of_nonneg (hwfreq k hk)]
        exact mul_le_mul_of_nonneg_left hz (hwfreq k hk)
      exact (mul_le_mul (hb k hk) H' (abs_nonneg _) hA).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans_eq ?_)
  simp_rw [show ∀ k:ℕ,L*(1+wfreq k)*Δs+A*wfreq k*Δz=L*Δs*(1+wfreq k)+A*Δz*wfreq k from fun k=>by ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib]
  simp


theorem freeze_sine_coefficients_weighted {K:ℕ} (wfreq a b e:ℕ→ℝ)
    {A Δz z w:ℝ} (hA:0≤ A) (hz:|z-w|≤Δz) (hf:∀ k∈range K,0≤ wfreq k)
    (ha:∀ k∈range K,|a k-b k|≤ e k) (hb:∀ k∈range K,|b k|≤ A):
    |(∑ k∈range K,a k*Real.sin (wfreq k*z))-(∑ k∈range K,b k*Real.sin (wfreq k*w))|≤
      ∑ k∈range K,e k+A*Δz*∑ k∈range K,wfreq k:=by
  rw [←Finset.sum_sub_distrib]
  have ht:∀ k∈range K, |a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)|≤
     e k+A*wfreq k*Δz:=by
    intro k hk
    have H: a k*Real.sin (wfreq k*z)-b k*Real.sin (wfreq k*w)=
       (a k-b k)*Real.sin (wfreq k*z)+b k*(Real.sin (wfreq k*z)-Real.sin (wfreq k*w)):=by ring
    rw [H]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (ha k hk)
    · have H':|Real.sin (wfreq k*z)-Real.sin (wfreq k*w)|≤ wfreq k*Δz:=by
        refine (sin_difference_bound _ _).trans ?_
        rw [←mul_sub,abs_mul,abs_of_nonneg (hf k hk)]
        exact mul_le_mul_of_nonneg_left hz (hf k hk)
      exact (mul_le_mul (hb k hk) H' (abs_nonneg _) hA).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans_eq ?_)
  simp_rw [show ∀ k:ℕ,A*wfreq k*Δz=A*Δz*wfreq k from fun k=>by ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]

end
end R248.Actual

end

/-! ## R248.ActualCubeTransverse -/

@[expose] public section

/-! The true transverse law of the cube. Use a bounded observable globally
which equals the coordinate square on the actual uniform cube. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeProb_eq_restrict (d:ℕ):
    cubeProb d=ENNReal.ofReal ((1/2:ℝ)^d) • volume.restrict (unitCube d):=by
  unfold cubeProb
  have he:(fun x:R245.HeatSpace d=>ENNReal.ofReal (cubeUniform x))=
      (unitCube d).indicator (fun _=>ENNReal.ofReal ((1/2:ℝ)^d)):=funext fun x=>by
    rw [cubeUniform_indicator]
    by_cases hx:x∈unitCube d <;> simp [hx]
  rw [he,withDensity_indicator (unitCube_measurable d),withDensity_const]

theorem cubeProb_ae_mem (d:ℕ):∀ᵐ x ∂cubeProb d,x∈unitCube d:=by
  rw [cubeProb_eq_restrict]
  exact Measure.ae_smul_measure (ae_restrict_mem (unitCube_measurable d)) _

def unitSquare (x:ℝ):ℝ:=min (x^2) 1

theorem unitSquare_measurable:Measurable unitSquare:=by unfold unitSquare;exact ((continuous_id.pow 2).min continuous_const).measurable

theorem unitSquare_nonneg (x:ℝ):0≤ unitSquare x:=le_min (sq_nonneg _) zero_le_one
theorem unitSquare_le_one (x:ℝ):unitSquare x≤1:=min_le_right _ _
theorem unitSquare_eq {x:ℝ} (hx:x∈intervalI):unitSquare x=x^2:=by
  unfold unitSquare
  apply min_eq_left
  change -1≤ x ∧ x≤1 at hx
  nlinarith [mul_nonneg (by linarith : 0≤1-x) (by linarith : 0≤1+x)]

theorem interval_square_mean:∫ x,unitSquare x ∂intervalProb=1/3:=by
  have H:∀ᵐ x ∂intervalProb,unitSquare x=x^2:=intervalProb_ae_mem.mono (fun x hx=>unitSquare_eq hx)
  rw [integral_congr_ae H,intervalProb_integral_eq]
  rw [show intervalI=Icc (-1:ℝ) 1 from rfl,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_pow]
  norm_num

theorem interval_square_second:∫ x,(unitSquare x)^2 ∂intervalProb=1/5:=by
  have H:∀ᵐ x ∂intervalProb,(unitSquare x)^2=x^4:=intervalProb_ae_mem.mono (fun x hx=>by rw [unitSquare_eq hx];ring)
  rw [integral_congr_ae H,intervalProb_integral_eq]
  rw [show intervalI=Icc (-1:ℝ) 1 from rfl,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_pow]
  norm_num

def cubeSquareSum {n:ℕ} (v:R245.HeatSpace n):ℝ:=∑ j:Fin n,unitSquare (v j)

theorem cubeSquareSum_measurable (n:ℕ):Measurable (cubeSquareSum (n:=n)):=
  Finset.measurable_sum _ (fun j _=>unitSquare_measurable.comp (measurable_pi_apply j))

theorem cubeSquareSum_nonneg {n:ℕ} (v:R245.HeatSpace n):0≤ cubeSquareSum v:=Finset.sum_nonneg fun j _=>unitSquare_nonneg _
theorem cubeSquareSum_le {n:ℕ} (v:R245.HeatSpace n):cubeSquareSum v≤ n:=by
  unfold cubeSquareSum
  exact (Finset.sum_le_sum (fun _ _=>unitSquare_le_one _)).trans_eq (by simp)

theorem cubeSquareSum_split {n:ℕ} (s:ℝ) (v:R245.HeatSpace n):
    cubeSquareSum ((splitCoord (0:Fin (n+1))).symm (s,v))=unitSquare s+cubeSquareSum v:=by
  unfold cubeSquareSum
  rw [Fin.sum_univ_succ]
  rw [splitCoord_symm_same]
  rfl

theorem cubeSquareSum_mean (n:ℕ):∫ v,cubeSquareSum v ∂cubeProb n=(n:ℝ)/3:=by
  induction n with
  | zero=>simp [cubeSquareSum]
  | succ n ih=>
    rw [cubeProb_section_integral (0:Fin (n+1)) (cubeSquareSum_measurable (n+1)) (Nat.cast_nonneg _) (fun v=>by rw [abs_of_nonneg (cubeSquareSum_nonneg v)];exact cubeSquareSum_le v)]
    have hSec:∀ v:R245.HeatSpace n,cubeSectionMean (0:Fin (n+1)) cubeSquareSum v=1/3+cubeSquareSum v:=by
      intro v
      unfold cubeSectionMean
      simp_rw [cubeSquareSum_split]
      rw [integral_add (bounded_prob_integrable unitSquare_measurable zero_le_one (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)) (integrable_const _),interval_square_mean,integral_const]
      simp
    simp_rw [hSec]
    rw [integral_add (integrable_const _) (bounded_prob_integrable (cubeSquareSum_measurable n) (Nat.cast_nonneg _) (fun v=>by rw [abs_of_nonneg (cubeSquareSum_nonneg v)];exact cubeSquareSum_le v)),integral_const,ih]
    simp only [probReal_univ,one_smul,Nat.cast_succ]
    ring

theorem cubeSquareSum_centered_second (n:ℕ):
    ∫ v,(cubeSquareSum v-(n:ℝ)/3)^2 ∂cubeProb n=(n:ℝ)*(4/45):=by
  induction n with
  | zero=>simp [cubeSquareSum]
  | succ n ih=>
    let F:=fun v:R245.HeatSpace n=>cubeSquareSum v-(n:ℝ)/3
    have hF (v:R245.HeatSpace n):|F v| ≤ 2*(n:ℝ):=by
      unfold F
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (cubeSquareSum_nonneg v),abs_of_nonneg (by positivity : 0≤(n:ℝ)/3)]
      linarith [cubeSquareSum_le v]
    have hM:Measurable (fun v:R245.HeatSpace (n+1)=>(cubeSquareSum v-((n+1:ℕ):ℝ)/3)^2):=
      ((cubeSquareSum_measurable _).sub_const _).pow_const _
    have hb:∀ v:R245.HeatSpace (n+1),|(cubeSquareSum v-((n+1:ℕ):ℝ)/3)^2| ≤ (2*((n+1:ℕ):ℝ))^2:=by
      intro v
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (cubeSquareSum_nonneg v),abs_of_nonneg (by positivity : 0≤((n+1:ℕ):ℝ)/3)]
      linarith [cubeSquareSum_le v]
    rw [cubeProb_section_integral (0:Fin (n+1)) hM (sq_nonneg _) hb]
    let g:=fun x:ℝ=>unitSquare x-1/3
    have hg:Integrable g intervalProb:=(bounded_prob_integrable unitSquare_measurable zero_le_one
      (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)).sub (integrable_const _)
    have hg2:Integrable (fun x=>g x^2) intervalProb:=bounded_prob_integrable (unitSquare_measurable.sub_const _ |>.pow_const (2:ℕ)) (by norm_num:0≤(4:ℝ))
      (fun x=>by rw [abs_of_nonneg (sq_nonneg _)];unfold g;nlinarith [unitSquare_nonneg x,unitSquare_le_one x,mul_nonneg (unitSquare_nonneg x) (sub_nonneg.mpr (unitSquare_le_one x))])
    have hg0:∫ x,g x ∂intervalProb=0:=by
      unfold g
      rw [integral_sub (bounded_prob_integrable unitSquare_measurable zero_le_one
        (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)) (integrable_const _),interval_square_mean,integral_const]
      simp
    have hgV:∫ x,g x^2 ∂intervalProb=4/45:=by
      have H:=realVariance_centered (μ:=intervalProb) unitSquare_measurable zero_le_one
          (fun x=>by rw [abs_of_nonneg (unitSquare_nonneg x)];exact unitSquare_le_one x)
      unfold realVariance at H
      rw [interval_square_mean,interval_square_second] at H
      unfold g
      linarith
    have hSec:∀ v:R245.HeatSpace n,cubeSectionMean (0:Fin (n+1)) (fun x=>(cubeSquareSum x-((n+1:ℕ):ℝ)/3)^2) v=4/45+F v^2:=by
      intro v
      unfold cubeSectionMean
      simp_rw [cubeSquareSum_split,Nat.cast_succ,show ∀ s:ℝ,(unitSquare s+cubeSquareSum v-((n:ℝ)+1)/3)^2=
        g s^2+2*F v*g s+F v^2 from fun s=>by unfold g F;ring]
      let U:ℝ→ℝ:=fun x=>g x^2
      let V:ℝ→ℝ:=fun x=>2*F v*g x
      let W:ℝ→ℝ:=fun _=>F v^2
      change (∫ s,(U+V) s+W s ∂intervalProb)=_
      rw [integral_add (show Integrable (U+V) intervalProb from hg2.add (hg.const_mul _)) (show Integrable W intervalProb from integrable_const _)]
      change (∫ s,U s+V s ∂intervalProb)+(∫ s,W s ∂intervalProb)=_
      rw [integral_add (show Integrable U intervalProb from hg2) (show Integrable V intervalProb from hg.const_mul _)]
      unfold U V W
      rw [integral_const_mul,integral_const,hg0,hgV]
      simp
    simp_rw [hSec]
    rw [integral_add (integrable_const _) (bounded_prob_integrable (((cubeSquareSum_measurable n).sub_const _).pow_const (2:ℕ)) (sq_nonneg _)
      (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hF v) 2)),integral_const]
    change _+(∫ v,(cubeSquareSum v-(n:ℝ)/3)^2 ∂cubeProb n)=_
    rw [ih,Nat.cast_succ]
    simp <;> ring


def transverseSquare {n:ℕ} (v:R245.HeatSpace n):ℝ:=3/((n+1:ℕ):ℝ)*cubeSquareSum v

def transverseGood (n:ℕ):Set (R245.HeatSpace n):=
  {v|(transverseSquare v-1)^2<16/((n+1:ℕ):ℝ)}

theorem transverseGood_measurable (n:ℕ):MeasurableSet (transverseGood n):=
  measurableSet_lt (((measurable_const.mul (cubeSquareSum_measurable n)).sub_const _).pow_const (2:ℕ)) measurable_const

theorem transverseSquare_mean_error (n:ℕ):
    ∫ v,(transverseSquare v-1)^2 ∂cubeProb n≤1/((n+1:ℕ):ℝ):=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  have hd:0< d:=by positivity
  let F:=fun v:R245.HeatSpace n=>cubeSquareSum v-(n:ℝ)/3
  have hF:Measurable F:=(cubeSquareSum_measurable n).sub_const _
  have hB:∀ v,|F v| ≤ 2*(n:ℝ):=by
    intro v
    unfold F
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (cubeSquareSum_nonneg v),abs_of_nonneg (by positivity : 0≤(n:ℝ)/3)]
    linarith [cubeSquareSum_le v]
  have hI:=bounded_prob_integrable (μ:=cubeProb n) hF (by positivity : 0≤2*(n:ℝ)) hB
  have hI2:=bounded_prob_integrable (μ:=cubeProb n) (hF.pow_const (2:ℕ)) (sq_nonneg _)
    (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hB v) 2)
  have hMean:∫ v,F v ∂cubeProb n=0:=by
    unfold F
    rw [integral_sub (bounded_prob_integrable (cubeSquareSum_measurable n) (Nat.cast_nonneg _)
      (fun v=>by rw [abs_of_nonneg (cubeSquareSum_nonneg v)];exact cubeSquareSum_le v)) (integrable_const _),cubeSquareSum_mean,integral_const]
    simp
  have he:∀ v:R245.HeatSpace n,(transverseSquare v-1)^2=(3/d)^2*F v^2-(6/d^2)*F v+1/d^2:=by
    intro v
    unfold transverseSquare F
    change (3/d*cubeSquareSum v-1)^2=_
    have dn:d=(n:ℝ)+1:=by unfold d;push_cast;rfl
    field_simp [hd.ne']
    rw [dn]
    ring
  simp_rw [he]
  let U:R245.HeatSpace n→ℝ:=fun x=>(3/d)^2*F x^2
  let V:R245.HeatSpace n→ℝ:=fun x=>(6/d^2)*F x
  let W:R245.HeatSpace n→ℝ:=fun _=>1/d^2
  change (∫ v,(U-V) v+W v ∂cubeProb n)≤_
  rw [integral_add (show Integrable (U-V) (cubeProb n) from (hI2.const_mul _).sub (hI.const_mul _)) (show Integrable W (cubeProb n) from integrable_const _)]
  change (∫ v,U v-V v ∂cubeProb n)+(∫ v,W v ∂cubeProb n)≤_
  rw [integral_sub (show Integrable U (cubeProb n) from hI2.const_mul _) (show Integrable V (cubeProb n) from hI.const_mul _)]
  unfold U V W
  rw [integral_const_mul,integral_const_mul,hMean,integral_const]
  have hV:∫ v,F v^2 ∂cubeProb n=(n:ℝ)*(4/45):=cubeSquareSum_centered_second n
  rw [hV]
  simp only [probReal_univ,one_smul,mul_zero,sub_zero]
  change (3/d)^2*((n:ℝ)*(4/45))+1/d^2≤1/d
  have dn:d=(n:ℝ)+1:=by unfold d;push_cast;rfl
  calc
    _=((4/5:ℝ)*(n:ℝ)+1)/d^2:=by ring
    _≤ d/d^2:=div_le_div_of_nonneg_right (by rw [dn];nlinarith [Nat.cast_nonneg (α:=ℝ) n]) (sq_nonneg _)
    _=1/d:=by field_simp [hd.ne'] <;> ring

theorem transverseGood_probability (n:ℕ):
    15/16≤(cubeProb n).real (transverseGood n):=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  have hd:0< d:=by positivity
  let F:=fun v:R245.HeatSpace n=>(transverseSquare v-1)^2
  have hF:Measurable F:=((measurable_const.mul (cubeSquareSum_measurable n)).sub_const _).pow_const _
  have hB:∀ v,|F v| ≤ 16:=by
    intro v
    have h0:0≤ transverseSquare v:=mul_nonneg (by positivity) (cubeSquareSum_nonneg v)
    have h1:transverseSquare v≤3:=by
      unfold transverseSquare
      have H:3/d*cubeSquareSum v≤3/d*(n:ℝ):=mul_le_mul_of_nonneg_left (cubeSquareSum_le v) (by positivity)
      refine H.trans ?_
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hd).mpr
      unfold d
      push_cast
      linarith
    unfold F
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hI:=bounded_prob_integrable (μ:=cubeProb n) hF (by norm_num) hB
  have H:=mul_meas_ge_le_integral_of_nonneg (μ:=cubeProb n)
      (Eventually.of_forall fun v=>show 0≤ F v from sq_nonneg _) hI (16/d)
  have hE:=transverseSquare_mean_error n
  have hEq:{v:R245.HeatSpace n|16/d≤ F v}=(transverseGood n)ᶜ:=by ext v;simp [transverseGood,F,d,not_lt]
  rw [hEq] at H
  have hP:=H.trans hE
  change 16/d*(cubeProb n).real (transverseGood n)ᶜ≤1/d at hP
  have hQ: (cubeProb n).real (transverseGood n)ᶜ≤1/16:=by
    have HH:=mul_le_mul_of_nonneg_right hP hd.le
    field_simp [hd.ne'] at HH
    linarith
  have hs:=measureReal_add_measureReal_compl (μ:=cubeProb n) (transverseGood_measurable n)
  rw [probReal_univ] at hs
  linarith

theorem transverseGood_sqrt_deviation {n:ℕ} {v:R245.HeatSpace n} (h:v∈transverseGood n):
    |Real.sqrt (transverseSquare v)-1| < 4/Real.sqrt ((n+1:ℕ):ℝ):=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  have hd:0< d:=by positivity
  have hs:0≤ transverseSquare v:=mul_nonneg (by positivity) (cubeSquareSum_nonneg v)
  have H:|transverseSquare v-1| < 4/Real.sqrt d:=by
    change (transverseSquare v-1)^2<16/d at h
    have hR:0<4/Real.sqrt d:=by positivity
    have he:(4/Real.sqrt d)^2=16/d:=by rw [div_pow,Real.sq_sqrt hd.le];norm_num
    exact abs_lt_of_sq_lt_sq (by rw [he];exact h) hR.le
  have hD:|Real.sqrt (transverseSquare v)-1| ≤ |transverseSquare v-1|:=by
    have he:|transverseSquare v-1|=|Real.sqrt (transverseSquare v)-1| * (Real.sqrt (transverseSquare v)+1):=by
      rw [←abs_of_nonneg (show 0≤ Real.sqrt (transverseSquare v)+1 by positivity),←abs_mul]
      congr 1
      nlinarith [Real.sq_sqrt hs]
    rw [he]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg (transverseSquare v)])
  exact hD.trans_lt H

end
end R248.Actual

end

/-! ## R248.ActualCubeLowerLaw -/

@[expose] public section

namespace R248.Actual
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

def euclideanCubeProb (d:ℕ):Measure (Space d):=
  ENNReal.ofReal ((regionVolume (geometricRegion .cube (0:Space d) 1))⁻¹) • volume.restrict (geometricRegion .cube (0:Space d) 1)

theorem actual_cube_preserving (d:ℕ):MeasurePreserving (heatCoordEquiv d) (euclideanCubeProb d) (cubeProb d):=by
  let E:=heatCoordEquiv d
  have he:E⁻¹' unitCube d=geometricRegion .cube (0:Space d) 1:=by
    ext x
    change (∀ i:Fin d,(E x) i∈intervalI) ↔∀ i:Fin d,|x i- (0:Space d) i|≤1
    simp only [PiLp.zero_apply,sub_zero,abs_le]
    rfl
  have H:MeasurePreserving E (volume.restrict (geometricRegion .cube (0:Space d) 1)) (volume.restrict (unitCube d)):=by
    rw [←he]
    exact (heatCoord_preserving d).restrict_preimage_emb E.measurableEmbedding (unitCube d)
  refine ⟨E.measurable,?_⟩
  unfold euclideanCubeProb
  rw [Measure.map_smul _ E.measurable.aemeasurable,cubeRegion_volume_real (0:Space d) zero_lt_one,cubeProb_eq_restrict,H.map_eq]
  norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]

def cubePoint (n:ℕ):ℝ×R245.HeatSpace n≃ᵐ Space (n+1):=
  (splitCoord (0:Fin (n+1))).symm.trans (heatCoordEquiv (n+1)).symm

theorem cubePoint_preserving (n:ℕ):
    MeasurePreserving (cubePoint n) (intervalProb.prod (cubeProb n)) (euclideanCubeProb (n+1)):=
  (actual_cube_preserving (n+1)).symm.comp (cubeProb_split (0:Fin (n+1))).symm

theorem cubePoint_first {n:ℕ} (t:ℝ) (v:R245.HeatSpace n):
    cubePoint n (t,v) 0=t:=by
  change (splitCoord (0:Fin (n+1))).symm (t,v) 0=t
  exact splitCoord_symm_same _ _ _

theorem cubePoint_other {n:ℕ} (t:ℝ) (v:R245.HeatSpace n) (j:Fin n):
    cubePoint n (t,v) ((0:Fin (n+1)).succAbove j)=v j:=by
  change (splitCoord (0:Fin (n+1))).symm (t,v) ((0:Fin (n+1)).succAbove j)=v j
  exact splitCoord_symm_other _ _ _ _

theorem cubePoint_norm_sq {n:ℕ} (t:ℝ) (v:R245.HeatSpace n):
    ‖cubePoint n (t,v)‖^2=t^2+∑ j:Fin n,(v j)^2:=by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),Fin.sum_univ_succ,cubePoint_first,Real.norm_eq_abs,sq_abs]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Fin.succAbove_zero,cubePoint_other,Real.norm_eq_abs,sq_abs]

theorem cubePoint_norm_transverse {n:ℕ} (t:ℝ) (v:R245.HeatSpace n) (hv:v∈unitCube n):
    (‖cubePoint n (t,v)‖/Real.sqrt (((n+1:ℕ):ℝ)/3))^2=
      transverseSquare v+(3/((n+1:ℕ):ℝ))*t^2:=by
  have H:∀ j:Fin n,unitSquare (v j)=(v j)^2:=fun j=>unitSquare_eq (hv j)
  rw [div_pow,cubePoint_norm_sq,Real.sq_sqrt (by positivity)]
  unfold transverseSquare cubeSquareSum
  simp_rw [H]
  ring

theorem cubePoint_scaled_coordinate {n:ℕ} {s:ℝ} (t:ℝ) (v:R245.HeatSpace n)
    (hs:0< s) (he:‖cubePoint n (t,v)‖=Real.sqrt (((n+1:ℕ):ℝ)/3)*s):
    Real.sqrt ((n+1:ℕ):ℝ)*cubePoint n (t,v) 0/‖cubePoint n (t,v)‖=Real.sqrt 3*t/s:=by
  rw [cubePoint_first,he,Real.sqrt_div (by positivity)]
  field_simp [hs.ne',(Real.sqrt_pos.2 (by positivity : (0:ℝ)<(n+1:ℕ))).ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'] <;> ring

theorem euclideanCubeProb_integral {d:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:Space d→F):
    ∫ x,f x ∂euclideanCubeProb d=
      (regionVolume (geometricRegion .cube (0:Space d) 1))⁻¹ • ∫ x in geometricRegion .cube (0:Space d) 1,f x:=by
  unfold euclideanCubeProb
  rw [integral_smul_measure]
  unfold regionVolume
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg)]

theorem euclideanCubeProb_ae {d:ℕ} {P:Space d→Prop} (h:∀ᵐ x ∂volume,P x):
    ∀ᵐ x ∂euclideanCubeProb d,P x:=by
  unfold euclideanCubeProb
  exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

theorem euclideanCubeProb_integrable {d:ℕ} (g:L2Space d):Integrable (g:Space d→ℂ) (euclideanCubeProb d):=by
  let S:=geometricRegion .cube (0:Space d) 1
  have hP:=region_volume_pos_finite .cube (0:Space d) 1 zero_lt_one
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact hP.2⟩
  exact (((Lp.memLp g).restrict S).integrable (by norm_num)).smul_measure ENNReal.ofReal_ne_top

theorem cube_scalar_osc_expectation {d:ℕ} (g:L2Space d):
    localOscillation .one (geometricRegion .cube (0:Space d) 1) (fun _:Fin 1=>g)=
      ∫ x,‖g x-localMean (geometricRegion .cube (0:Space d) 1) g‖ ∂euclideanCubeProb d:=by
  rw [euclideanCubeProb_integral]
  simp only [localOscillation,oscillationSq,Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _),centeredCoord,smul_eq_mul]

end
end R248.Actual

end
