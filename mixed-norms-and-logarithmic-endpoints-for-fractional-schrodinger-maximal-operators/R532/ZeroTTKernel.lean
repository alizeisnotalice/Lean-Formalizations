module
public import R532.CFJLZ36AdjointFinal
public import R532.ShortInteriorHLSFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def zeroTTWeight (q:ℝ):ℝ:=1/2-1/q
def zeroTTChi (x:ℝ):ℝ:=actualEndpointCutoff x^2

theorem zeroTTChi_smooth:ContDiff ℝ ∞ zeroTTChi:=actualEndpointCutoff_smooth.pow 2

theorem zeroTTChi_even (x:ℝ):zeroTTChi (-x)=zeroTTChi x:=by simp [zeroTTChi,actualEndpointCutoff_even]

theorem zeroTTChi_zero (x:ℝ)(hx:3 < |x|):zeroTTChi x=0:=by simp [zeroTTChi,actualEndpointCutoff_zero x hx]

theorem zeroTTChi_bounds (x:ℝ):0≤zeroTTChi x ∧ zeroTTChi x≤1:=by
  unfold zeroTTChi
  exact ⟨sq_nonneg _,by nlinarith [actualEndpointCutoff_nonneg x,actualEndpointCutoff_le_one x]⟩

theorem zeroTTWeight_pos {q:ℝ}(hq:4≤ q):0<zeroTTWeight q:=by
  unfold zeroTTWeight
  have h:1/q≤1/4:=one_div_le_one_div_of_le (by norm_num) hq
  linarith

theorem zeroTTWeight_double {q:ℝ}(hq:4≤ q):1/2≤2*zeroTTWeight q ∧ 2*zeroTTWeight q<1:=by
  have h0:0<q:=by linarith
  have h:1/q≤1/4:=one_div_le_one_div_of_le (by norm_num) hq
  unfold zeroTTWeight
  have hp:0<1/q:=by positivity
  constructor <;> linarith

theorem zeroTTKappa {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    actualKernelKappa α (2*zeroTTWeight q)=1-2*zeroTTWeight q:=by
  unfold actualKernelKappa
  rw [max_eq_left]
  apply (div_le_iff₀ (by linarith:0<1-α)).mpr
  nlinarith [(zeroTTWeight_double hq).1,mul_nonneg hα.le (sub_nonneg.mpr (zeroTTWeight_double hq).1)]

theorem zeroTT_kernel_bound {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀N≥1,∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→
      ‖actualSmoothTruncatedKernel zeroTTChi 4 N α (2*zeroTTWeight q) 0 0 0 t r‖≤
        C*|r|^(2*zeroTTWeight q-1):=by
  let s:=2*zeroTTWeight q
  have hs:0<s:=by linarith [zeroTTWeight_pos hq]
  have hs1:s<1:=(zeroTTWeight_double hq).2
  obtain ⟨A,hA,hNA⟩:=actual_kernel_smooth_near hα hα1 hs hs1 0 0 0 zeroTTChi
    (zeroTTChi_smooth.of_le (by simp)) zeroTTChi_even (show (0:ℝ)<4 by norm_num)
  obtain ⟨B,hB,hFB⟩:=actual_kernel_smooth_far hα hα1 hs 0 0 0 zeroTTChi
    zeroTTChi_smooth zeroTTChi_even (S:=3) (by norm_num) zeroTTChi_zero
  refine ⟨A+B,by positivity,?_⟩
  intro N hN t ht r hr
  have hr0:0 < |r|:=abs_pos.mpr hr
  by_cases hr1:|r| ≤ 1
  · have H:=hNA N (zero_lt_one.trans_le hN) t ht r hr0 hr1
    rw [zeroTTKappa hα hα1 hq,show -(1-2*zeroTTWeight q)=2*zeroTTWeight q-1 by ring] at H
    simp only [actualLogWeight,Real.rpow_zero,mul_one,div_one] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hr0.le _))
  · have H:=hFB N hN t ht r (le_of_not_ge hr1)
    norm_num only [show (3:ℝ)+1=4 by norm_num] at H
    exact H.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr1) (by linarith)) (Real.rpow_nonneg hr0.le _) (by positivity))

end
end R532
