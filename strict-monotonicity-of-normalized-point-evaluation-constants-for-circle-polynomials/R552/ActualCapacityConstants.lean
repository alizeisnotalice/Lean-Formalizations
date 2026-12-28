module
public import R552.ActualCapacityComplete
public import R552.ActualComparisonNumerics
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal Interval BigOperators ComplexConjugate

theorem uniformMoment_integral {p:ℝ}(hp:0<p):uniformMoment p=(∫ t in (0:ℝ)..Real.pi, (Real.sin t)^p)/Real.pi:=by
  unfold uniformMoment
  rw [circleProbability,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) 0]
  simp only [zero_add]
  have hsub:=intervalIntegral.integral_comp_mul_right (a:=0) (b:=Real.pi) (c:=2)
    (fun x:ℝ=>uniformWeight p (x:CirclePoint)) (by norm_num : (2:ℝ)≠0)
  have hEq:(∫ t in (0:ℝ)..Real.pi,uniformWeight p ((2*t:ℝ):CirclePoint))=(1/2:ℝ)*∫ t in (0:ℝ)..2*Real.pi,uniformWeight p (t:CirclePoint):=by
    convert hsub using 2 <;> (try simp [smul_eq_mul]) <;> ring
  have hI:(∫ t in (0:ℝ)..Real.pi,uniformWeight p ((2*t:ℝ):CirclePoint))=∫ t in (0:ℝ)..Real.pi,(Real.sin t)^p:=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le Real.pi_pos.le]
    intro t ht
    change uniformChord ((2*t:ℝ):CirclePoint)^p=(Real.sin t)^p
    rw [uniformChord_arc,show 2*t/2=t by ring,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
  rw [hI] at hEq
  simp only [smul_eq_mul]
  rw [hEq]
  field_simp [Real.pi_ne_zero] <;> ring

theorem uniformMoment_one:uniformMoment 1=2/Real.pi:=by
  rw [uniformMoment_integral (by norm_num : 0<(1:ℝ))]
  simp_rw [Real.rpow_one]
  rw [integral_sin]
  norm_num

theorem uniformMoment_two:uniformMoment 2=1/2:=by
  rw [uniformMoment_integral (by norm_num : 0<(2:ℝ))]
  simp_rw [Real.rpow_two]
  rw [integral_sin_sq]
  simp only [Real.sin_zero,Real.sin_pi,zero_mul,zero_sub,sub_zero,zero_add]
  field_simp [Real.pi_ne_zero]

theorem uniformD_one:uniformD 1=Real.log (4/Real.pi):=by rw [uniformD,uniformMoment_one,Real.rpow_one];congr 1;ring

theorem uniformD_two:uniformD 2=Real.log 2:=by rw[uniformD,uniformMoment_two,Real.rpow_two];norm_num

theorem uniformD_ge_one {p:ℝ}(hp:1≤p):uniformD 1≤uniformD p:=by
  let X(t:CirclePoint):ℝ:=2*uniformChord t
  have hX:Continuous X:=uniformChord_continuous.const_mul 2
  have hx0(t:CirclePoint):0≤X t:=mul_nonneg (by norm_num) (uniformChord_nonnegative t)
  have hXi:Integrable X circleProbability:=hX.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hXp:Continuous (fun t=>X t^p):=hX.rpow_const (fun _=>Or.inr (by linarith))
  have hXpi:Integrable (fun t=>X t^p) circleProbability:=hXp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ: (∫t,X t ∂circleProbability)^p≤∫ t,X t^p ∂circleProbability :=
    (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (by linarith : 0≤p)).continuousOn isClosed_Ici
      (ae_of_all _ hx0) hXi hXpi
  have hE:(∫t,X t ∂circleProbability)=4/Real.pi:=by
    unfold X;rw [integral_const_mul,show (∫ t,uniformChord t ∂circleProbability)=uniformMoment 1 by simp [uniformMoment,uniformWeight,Real.rpow_one],uniformMoment_one];ring
  have hP:(∫t,X t^p ∂circleProbability)=2^p*uniformMoment p:=by
    unfold X uniformMoment
    simp_rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (uniformChord_nonnegative _),uniformWeight,integral_const_mul]
  rw [hE,hP] at hJ
  have h4:1≤4/Real.pi:=(le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d4])
  have hL:4/Real.pi≤(4/Real.pi)^p:=by
    calc _=(4/Real.pi)^(1:ℝ):=(Real.rpow_one _).symm
         _≤_:=Real.rpow_le_rpow_of_exponent_le h4 hp
  rw [uniformD_one]
  unfold uniformD
  exact Real.log_le_log (by positivity) (hL.trans hJ)

theorem actual_tooth_capacity_displacement_bound {n:ℕ}(hn:0<n)(p:StrictExponent)(hp:(p:ℝ)≤2):
    (actualToothD n p-uniformD (p:ℝ))/(Real.pi*p)≤2*Real.log (Real.pi/2)/(Real.pi*p*((n:ℝ)*p+2)):=by
  have hp0:0<(p:ℝ):=by linarith[p.2]
  have hD:=actual_tooth_capacity_bound hn p hp
  rw [actual_toothPeriod_eq] at hD
  have hDp:=uniformD_ge_one p.2.le
  rw [uniformD_one] at hDp
  rw [uniformD_two] at hD
  have hl:Real.log 2-uniformD (p:ℝ)≤Real.log (Real.pi/2):=by
    rw [Real.log_div Real.pi_ne_zero (by norm_num)]
    rw [Real.log_div (by norm_num) Real.pi_ne_zero] at hDp
    have e:Real.log (4:ℝ)=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
    linarith
  have hT:0<Real.pi*((n:ℝ)*p+2):=by positivity
  have hTop: (actualToothD n p-uniformD (p:ℝ))≤2*Real.log (Real.pi/2)/((n:ℝ)*p+2):=by
    apply (le_div_iff₀ (by positivity : 0<(n:ℝ)*p+2)).mpr
    apply (mul_le_mul_iff_left₀ Real.pi_pos).mp
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0≤2*Real.pi by positivity)]
  refine (div_le_div_of_nonneg_right hTop (by positivity : 0≤Real.pi*(p:ℝ))).trans_eq ?_
  field_simp [Real.pi_ne_zero,hp0.ne',show ((n:ℝ)*p+2)≠0 by positivity] <;> ring
end R552
