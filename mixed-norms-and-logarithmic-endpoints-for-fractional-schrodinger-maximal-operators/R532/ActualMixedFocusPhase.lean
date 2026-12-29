module
public import R532.ActualMixedFocusPacket
public import R532.ActualOscillationDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

def actualMixedFocusPhase (α L X z:ℝ):ℝ:=X*z-L*(1+z/4)^α
def actualMixedFocusSlope (α L X z:ℝ):ℝ:=X-L*α/4*(1+z/4)^(α-1)
def actualMixedFocusCurv (α L z:ℝ):ℝ:=L*α*(1-α)/16*(1+z/4)^(α-2)
def actualMixedFocusThird (α L z:ℝ):ℝ:=L*α*(1-α)*(α-2)/64*(1+z/4)^(α-3)

theorem actualMixedFocus_base {z:ℝ}(hz:z∈Icc (-2:ℝ) 2): (1+z/4)∈Icc (1/2:ℝ) 2:=
  ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem actualMixedFocus_derivatives (α L X:ℝ){z:ℝ}(hz:z∈Icc (-2:ℝ) 2):
    HasDerivAt (actualMixedFocusPhase α L X) (actualMixedFocusSlope α L X z) z ∧
    HasDerivAt (actualMixedFocusSlope α L X) (actualMixedFocusCurv α L z) z ∧
    HasDerivAt (actualMixedFocusCurv α L) (actualMixedFocusThird α L z) z:=by
  have hz0:0<1+z/4:=(by norm_num : (0:ℝ)<1/2).trans_le (actualMixedFocus_base hz).1
  have hP(k:ℝ):HasDerivAt (fun z:ℝ=>(1+z/4)^k) (k*(1+z/4)^(k-1)/4) z:=by
    have H:HasDerivAt (fun z:ℝ=>1+z/4) (1/4) z:=by
      convert (hasDerivAt_const z (1:ℝ)).add ((hasDerivAt_id z).div_const 4) using 1
      · rfl
      · ring
    convert (Real.hasDerivAt_rpow_const (p:=k) (Or.inl hz0.ne')).comp z H using 1
    · rfl
    · ring
  refine ⟨?_,?_,?_⟩
  · unfold actualMixedFocusPhase actualMixedFocusSlope
    convert ((hasDerivAt_id z).const_mul X).sub ((hP α).const_mul L) using 1
    · rfl
    · ring
  · unfold actualMixedFocusSlope actualMixedFocusCurv
    convert (hasDerivAt_const z X).sub ((hP (α-1)).const_mul (L*α/4)) using 1
    rw [show α-1-1=α-2 by ring];ring
  · unfold actualMixedFocusCurv actualMixedFocusThird
    convert (hP (α-2)).const_mul (L*α*(1-α)/16) using 1
    rw [show α-2-1=α-3 by ring];ring

theorem actualMixedFocus_continuity (α L X:ℝ):
    ContinuousOn (actualMixedFocusPhase α L X) (Icc (-2:ℝ) 2) ∧
    ContinuousOn (actualMixedFocusSlope α L X) (Icc (-2:ℝ) 2) ∧
    ContinuousOn (actualMixedFocusCurv α L) (Icc (-2:ℝ) 2) ∧
    ContinuousOn (actualMixedFocusThird α L) (Icc (-2:ℝ) 2):=by
  have H(k:ℝ):ContinuousOn (fun z:ℝ=>(1+z/4)^k) (Icc (-2:ℝ) 2):=
    (continuous_const.add (continuous_id.div_const 4)).continuousOn.rpow_const
      (fun z hz=>Or.inl (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (actualMixedFocus_base hz).1)))
  exact ⟨(continuous_const.mul continuous_id).continuousOn.sub (continuousOn_const.mul (H α)),
    continuousOn_const.sub (continuousOn_const.mul (H (α-1))),
    continuousOn_const.mul (H (α-2)),continuousOn_const.mul (H (α-3))⟩

theorem actualMixedFocus_phase_bounds {α L X z:ℝ}(hα:0<α)(hα1:α<1)(hL:0<L)(hz:z∈Icc (-2:ℝ) 2):
    L*α*(1-α)/64≤actualMixedFocusCurv α L z ∧
    |actualMixedFocusSlope α L X z-X|≤L ∧
    |actualMixedFocusCurv α L z|≤2*L ∧ |actualMixedFocusThird α L z|≤2*L:=by
  have hB:=actualMixedFocus_base hz
  have hb0:0<1+z/4:=(by norm_num : (0:ℝ)<1/2).trans_le hB.1
  have hUpper (j:ℝ)(hj:0≤j)(hle:j≤3): (1+z/4)^(-j)≤(1/2:ℝ)^(-j):=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hB.1 (neg_nonpos.mpr hj)
  have hPow1:(1+z/4)^(α-1)≤2:=by
    calc
      _≤(1/2:ℝ)^(α-1):=Real.rpow_le_rpow_of_nonpos (by norm_num) hB.1 (by linarith)
      _≤(1/2:ℝ)^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _=2:=by norm_num [Real.rpow_neg_one]
  have hPow2:(1+z/4)^(α-2)≤4:=by
    calc
      _≤(1/2:ℝ)^(α-2):=Real.rpow_le_rpow_of_nonpos (by norm_num) hB.1 (by linarith)
      _≤(1/2:ℝ)^(-2:ℝ):=Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _=4:=by rw [Real.rpow_neg (by norm_num),Real.rpow_two];norm_num
  have hPow3:(1+z/4)^(α-3)≤8:=by
    calc
      _≤(1/2:ℝ)^(α-3):=Real.rpow_le_rpow_of_nonpos (by norm_num) hB.1 (by linarith)
      _≤(1/2:ℝ)^(-3:ℝ):=Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _=8:=by rw [Real.rpow_neg (by norm_num)];norm_num
  have hPowLow:1/4≤(1+z/4)^(α-2):=by
    calc
      _=(2:ℝ)^(-2:ℝ):=by rw [Real.rpow_neg (by norm_num),Real.rpow_two];norm_num
      _≤(2:ℝ)^(α-2):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _≤_:=Real.rpow_le_rpow_of_nonpos hb0 hB.2 (by linarith)
  have hC:0≤L*α*(1-α)/16:=by positivity
  have hSlope:0≤L*α/4:=by positivity
  refine ⟨?_,?_,?_,?_⟩
  · unfold actualMixedFocusCurv
    nlinarith only [mul_le_mul_of_nonneg_left hPowLow hC]
  · unfold actualMixedFocusSlope
    rw [show X-L*α/4*(1+z/4)^(α-1)-X= -(L*α/4*(1+z/4)^(α-1)) by ring,abs_neg,
        abs_of_nonneg (by positivity)]
    have H:=mul_le_mul_of_nonneg_left hPow1 hSlope
    nlinarith [mul_le_mul_of_nonneg_left hα1.le hL.le]
  · unfold actualMixedFocusCurv
    rw [abs_of_nonneg (by positivity)]
    have H:=mul_le_mul_of_nonneg_left hPow2 hC
    have H':L*α*(1-α)≤L:=by
      calc
        _≤L*α*1:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _≤L:=by simpa using mul_le_mul_of_nonneg_left hα1.le hL.le
    linarith
  · unfold actualMixedFocusThird
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg hb0.le _),abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤64),
      abs_mul,abs_mul,abs_mul,abs_of_pos hL,abs_of_pos hα,abs_of_pos (sub_pos.mpr hα1),abs_of_neg (by linarith : α-2<0),neg_sub]
    have H':L*α*(1-α)*(2-α)≤2*L:=by
      have H:L*α*(1-α)≤L:=by
        calc
          _≤L*α*1:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _≤L:=by simpa using mul_le_mul_of_nonneg_left hα1.le hL.le
      exact (mul_le_mul_of_nonneg_right H (by linarith)).trans (by nlinarith)
    have H:=mul_le_mul_of_nonneg_left hPow3 (show 0≤L*α*(1-α)*(2-α)/64 from div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL.le hα.le) (sub_nonneg.mpr hα1.le)) (by linarith)) (by norm_num))
    linarith

end
end R532
