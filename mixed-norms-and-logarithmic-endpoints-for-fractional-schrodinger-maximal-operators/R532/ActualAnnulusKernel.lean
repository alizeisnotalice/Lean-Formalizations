module
public import R532.ActualAnnulusPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

namespace ActualAnnulusPhase
variable {a b:ℝ}

def integral (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(X Y:ℝ):ℂ:=
  ∫x in a..b,A.A x*actualPhaseExp (P.phase X Y) x

def decayConstant (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b):ℝ:=
  (b-a)*A.M*(P.nonstationaryGap⁻¹^2+4*P.M₂*P.nonstationaryGap⁻¹^3+3*P.M₂^2*P.nonstationaryGap⁻¹^4)

def stationaryConstant (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b):ℝ:=
  10*(b-a)*A.M/Real.sqrt (P.m₂*P.lowRatio)

def globalConstant (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b):ℝ:=
  max (P.stationaryConstant A) (4*max ((b-a)*A.M) (P.decayConstant A))

theorem stationaryConstant_nonneg (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(hab:a≤b):
    0≤P.stationaryConstant A:=by unfold stationaryConstant;have H:=A.hM;positivity

theorem decayConstant_nonneg (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(hab:a≤b):
    0≤P.decayConstant A:=by unfold decayConstant;have H:=A.hM;have H':=P.nonstationaryGap_pos;have H'' :=P.hM₂;positivity

theorem globalConstant_nonneg (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(hab:a≤b):
    0≤P.globalConstant A:=(P.stationaryConstant_nonneg A hab).trans (le_max_left _ _)

theorem integral_trivial (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(hab:a≤b)(X Y:ℝ):
    ‖P.integral A X Y‖≤(b-a)*A.M:=by
  unfold integral
  have hB:∀x∈uIoc a b,‖A.A x*actualPhaseExp (P.phase X Y) x‖≤A.M:=by
    intro x hx
    rw [uIoc_of_le hab] at hx
    rw [norm_mul,actualPhaseExp_norm,mul_one]
    exact (A.hNorm x (Ioc_subset_Icc_self hx)).1
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hB).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab),mul_comm])

theorem integral_curvature (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(hab:a≤b)(X Y:ℝ)(hY:Y≠0):
    ‖P.integral A X Y‖≤10*(b-a)*A.M/Real.sqrt (P.m₂*|Y|):=by
  have H:=actualOscillation_second_weighted hab (mul_pos P.hm₂ (abs_pos.mpr hY))
    (P.phase X Y) (P.slope X Y) (P.slopeD Y) (P.phase_continuousOn X Y) (P.slope_continuousOn X Y)
    (P.slopeD_continuousOn Y) (P.phase_hasDeriv X Y) (P.slope_hasDeriv X Y) (P.slope_curvature Y hY)
    A.A A.dA A.hA A.hdA A.hDA
  have hI:∫x in a..b,‖A.dA x‖≤A.M*(b-a):=by
    have hM:=intervalIntegral.integral_mono_on (μ:=volume) hab (A.hdA.norm.intervalIntegrable_of_Icc hab)
      (intervalIntegrable_const (c:=A.M)) (fun x hx=>(A.hNorm x hx).2.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hM
    exact hM
  rw [A.hAb,norm_zero,zero_add] at H
  refine H.trans ((mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_)
  ring

theorem integral_nonstationary (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(hab:a≤b)
    (X Y:ℝ)(h:|Y|<P.lowRatio*|X|∨P.highRatio*|X| < |Y|):
    ‖P.integral A X Y‖≤4*max ((b-a)*A.M) (P.decayConstant A)/(1+|X|)^2:=by
  let H:=|X|+|Y|
  have hH:0<H:=by
    rcases h with h|h
    · have hX:0 < |X|:=by
        by_contra hn
        have hz:|X|=0:=le_antisymm (not_lt.mp hn) (abs_nonneg _)
        rw [hz,mul_zero] at h
        exact (not_lt_of_ge (abs_nonneg Y)) h
      exact add_pos_of_pos_of_nonneg hX (abs_nonneg _)
    · have hY:0 < |Y|:=(mul_nonneg P.highRatio_pos.le (abs_nonneg X)).trans_lt h
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) hY
  have hB:=actualOscillation_nonstationary_decay hab P.nonstationaryGap_pos P.hM₂ A.hM hH
    (P.phase X Y) (P.slope X Y) (P.slopeD Y) (P.slopeDD Y)
    (P.phase_continuousOn X Y) (P.slope_continuousOn X Y) (P.slopeD_continuousOn Y) (P.slopeDD_continuousOn Y)
    (P.phase_hasDeriv X Y) (P.slope_hasDeriv X Y) (P.slopeD_hasDeriv Y)
    (P.slope_nonstationary X Y h) (P.slope_upper X Y)
    A.A A.dA A.ddA A.hA A.hdA A.hddA A.hDA A.hdDA A.hAa A.hAb A.hdAa A.hdAb A.hNorm
  let M:=max ((b-a)*A.M) (P.decayConstant A)
  have hM:0≤M:=(P.decayConstant_nonneg A hab).trans (le_max_right _ _)
  have hX:0<1+|X|:=by positivity
  apply (le_div_iff₀ (sq_pos_of_pos hX)).2
  by_cases hOne:1≤H
  · have hD:‖P.integral A X Y‖≤M/H^2:=hB.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hSize:1+|X|≤2*H:=by dsimp[H] at *;linarith [abs_nonneg Y]
    calc
      _≤(M/H^2)*(1+|X|)^2:=mul_le_mul_of_nonneg_right hD (sq_nonneg _)
      _≤(M/H^2)*(2*H)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hSize 2) (by positivity)
      _=4*M:=by field_simp [hH.ne'];ring
  · have hD:‖P.integral A X Y‖≤M:=(P.integral_trivial A hab X Y).trans (le_max_left _ _)
    have hSize:1+|X|≤2:=by dsimp[H] at hOne;linarith [abs_nonneg Y]
    calc
      _≤M*(1+|X|)^2:=mul_le_mul_of_nonneg_right hD (sq_nonneg _)
      _≤M*2^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hSize 2) hM
      _=4*M:=by ring

/-- Literal TT-star oscillatory kernel scaling, with a normalized
annulus and arbitrary independent positive frequency/time factors. -/
def physicalKernel (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)
    (N R:ℝ)(T:ℝ→ℝ)(x y:ℝ):ℂ:=
  (Real.sqrt N:ℂ)*P.integral A (N*(y-x)) (R*(T y-T x))

theorem physicalKernel_envelope (P:ActualAnnulusPhase a b)(A:ActualAnnulusAmplitude a b)(hab:a≤b)
    {N R:ℝ}(hN:0<N)(hR:0<R)(T:ℝ→ℝ){x y:ℝ}(hxy:x≠y):
    ‖P.physicalKernel A N R T x y‖≤
      P.globalConstant A*actualQuadraticEnvelope T (N/R) P.lowRatio P.highRatio N 1 x y:=by
  let X:=N*(y-x)
  let Y:=R*(T y-T x)
  have hX:|X|=N*|y-x|:=by unfold X;rw [abs_mul,abs_of_pos hN]
  have hY:|Y|=R*|T y-T x|:=by unfold Y;rw [abs_mul,abs_of_pos hR]
  have hDist:0 < |y-x|:=abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hM:=P.globalConstant_nonneg A hab
  unfold physicalKernel
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg N)]
  change Real.sqrt N*‖P.integral A X Y‖≤_
  by_cases hSt:y∈actualStationarySet T (N/R) P.lowRatio P.highRatio x
  · have hs:0<P.lowRatio*(N/R)*|y-x|:=by have H:=P.lowRatio_pos;positivity
    have hL:0 < |T y-T x|:=hs.trans_le hSt.1
    have hY0:Y≠0:=by
      apply abs_pos.mp
      rw [hY];positivity
    have hScale:P.lowRatio*|X|≤|Y|:=by
      rw [hX,hY]
      have H:=mul_le_mul_of_nonneg_left hSt.1 hR.le
      calc
        _=R*(P.lowRatio*(N/R)*|y-x|):=by field_simp <;> ring
        _≤_:=H
    have hComp:P.m₂*(P.lowRatio*|X|)≤P.m₂*|Y|:=mul_le_mul_of_nonneg_left hScale P.hm₂.le
    have hSq:Real.sqrt (P.m₂*(P.lowRatio*|X|))≤Real.sqrt (P.m₂*|Y|):=Real.sqrt_le_sqrt hComp
    have hC:P.stationaryConstant A / Real.sqrt |y-x|=
        Real.sqrt N*(10*(b-a)*A.M/Real.sqrt (P.m₂*(P.lowRatio*|X|))):=by
      unfold stationaryConstant
      rw [hX,show P.m₂*(P.lowRatio*(N*|y-x|))=(P.m₂*P.lowRatio)*N*|y-x| by ring]
      have he:Real.sqrt ((P.m₂*P.lowRatio)*N*|y-x|)=Real.sqrt (P.m₂*P.lowRatio)*Real.sqrt N*Real.sqrt |y-x|:=by
        rw [Real.sqrt_mul (show 0≤(P.m₂*P.lowRatio)*N by have H:=P.hm₂;have H':=P.lowRatio_pos;positivity),
          Real.sqrt_mul (mul_nonneg P.hm₂.le P.lowRatio_pos.le)]
      rw [he]
      have hS₀:=Real.sqrt_pos.mpr (mul_pos P.hm₂ P.lowRatio_pos)
      have hS₁:=Real.sqrt_pos.mpr hN
      have hS₂:=Real.sqrt_pos.mpr hDist
      field_simp [hS₀.ne',hS₁.ne',hS₂.ne'] <;> ring

    calc
      _≤Real.sqrt N*(10*(b-a)*A.M/Real.sqrt (P.m₂*|Y|)):=
        mul_le_mul_of_nonneg_left (P.integral_curvature A hab X Y hY0) (Real.sqrt_nonneg _)
      _≤Real.sqrt N*(10*(b-a)*A.M/Real.sqrt (P.m₂*(P.lowRatio*|X|))):=by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact div_le_div_of_nonneg_left (by have H:=A.hM;positivity)
          (Real.sqrt_pos.mpr (by rw [hX];have H:=P.hm₂;have H':=P.lowRatio_pos;positivity)) hSq
      _=P.stationaryConstant A / Real.sqrt |y-x|:=hC.symm
      _≤P.globalConstant A*actualQuadraticEnvelope T (N/R) P.lowRatio P.highRatio N 1 x y:=by
        unfold actualQuadraticEnvelope actualPowerRow
        rw [indicator_of_mem hSt,div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_right (show P.stationaryConstant A≤P.globalConstant A from le_max_left _ _) (by positivity)).trans ?_
        apply mul_le_mul_of_nonneg_left _ hM
        exact le_add_of_nonneg_right (actualRemainderRow_nonneg hN)
  · have hComp:|Y|<P.lowRatio*|X|∨P.highRatio*|X| < |Y|:=by
      by_contra hn
      push_neg at hn
      apply hSt
      constructor
      · apply (mul_le_mul_iff_right₀ hR).mp
        have hEq:R*(P.lowRatio*(N/R)*|y-x|)=P.lowRatio*|X|:=by rw [hX];field_simp <;> ring
        rw [hEq,←hY]
        exact hn.1
      · apply (mul_le_mul_iff_right₀ hR).mp
        have hEq:R*(P.highRatio*(N/R)*|y-x|)=P.highRatio*|X|:=by rw [hX];field_simp <;> ring
        rw [hEq,←hY]
        exact hn.2
    have hD:=P.integral_nonstationary A hab X Y hComp
    rw [hX] at hD
    refine (mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)).trans ?_
    unfold actualQuadraticEnvelope actualRemainderRow
    rw [indicator_of_notMem hSt,zero_add]
    rw [show -(1+(1:ℝ))=(-2:ℝ) by norm_num,Real.rpow_neg (by positivity),show (1+N*|y-x|)^(2:ℝ)=(1+N*|y-x|)^(2:ℕ) by exact Real.rpow_natCast _ 2]
    calc
      _= (4*max ((b-a)*A.M) (P.decayConstant A))*(Real.sqrt N*((1+N*|y-x|)^2)⁻¹):=by rw [div_eq_mul_inv];ring
      _≤_:=mul_le_mul_of_nonneg_right (show 4*max ((b-a)*A.M) (P.decayConstant A)≤P.globalConstant A from le_max_right _ _) (by positivity)

end ActualAnnulusPhase
end
end R532
