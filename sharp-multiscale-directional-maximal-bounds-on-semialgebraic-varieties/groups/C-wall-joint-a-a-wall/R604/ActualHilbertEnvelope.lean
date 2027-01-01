module
public import R604.ActualHilbertKernel
public import R604.ActualHLRational
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace R604
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

def radialEnvelope (a t:ℝ):ℝ:=a/(a^2+t^2)

def sharpHilbertKernel (a t:ℝ):ℂ:=if a < |t| then ((Real.pi*t)⁻¹:ℝ) else 0

theorem poissonKernel_norm_le {a:ℝ} (ha:0<a) (t:ℝ):
    ‖poissonKernel a t‖≤radialEnvelope a t:=by
  rw [poissonKernel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left ha.le (by positivity)
  have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
  calc _=1*(a^2+t^2):=by ring
       _≤_:=mul_le_mul_of_nonneg_right hp (by positivity)

theorem hilbertKernel_error_le {a:ℝ} (ha:0<a) (t:ℝ):
    ‖sharpHilbertKernel a t-conjugateKernel a t‖≤radialEnvelope a t:=by
  by_cases h:a < |t|
  · have ht:t≠0:=by
      intro H
      simp [H] at h
      linarith
    unfold sharpHilbertKernel conjugateKernel radialEnvelope
    rw [if_pos h,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hd:0<a^2+t^2:=by positivity
    have hp:0<Real.pi:=Real.pi_pos
    have hE:(Real.pi*t)⁻¹-t/(Real.pi*(a^2+t^2))=a^2/(Real.pi*t*(a^2+t^2)):=by
      field_simp [Real.pi_ne_zero,ht,hd.ne'];ring
    rw [hE,abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_pos hp,abs_of_pos hd]
    apply (div_le_div_iff₀ (by positivity) hd).mpr
    have hp1:1≤Real.pi:=by linarith [Real.pi_gt_three]
    have hs:a≤Real.pi*|t|:=h.le.trans (by simpa using mul_le_mul_of_nonneg_right hp1 (abs_nonneg t))
    calc _=a*a*(a^2+t^2):=by ring
         _≤ (Real.pi*|t|)*a*(a^2+t^2):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs ha.le) hd.le
         _=_:=by ring
  · unfold sharpHilbertKernel conjugateKernel radialEnvelope
    rw [if_neg h,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0≤Real.pi*(a^2+t^2) by positivity)]
    have hd:0<a^2+t^2:=by positivity
    have hp1:1≤Real.pi:=by linarith [Real.pi_gt_three]
    apply (div_le_div_iff₀ (by positivity) hd).mpr
    calc |t| *(a^2+t^2)≤a*(a^2+t^2):=mul_le_mul_of_nonneg_right (le_of_not_gt h) hd.le
         _=1*(a*(a^2+t^2)):=by ring
         _≤Real.pi*(a*(a^2+t^2)):=mul_le_mul_of_nonneg_right hp1 (by positivity)
         _=_:=by ring

def dyadicRadius (a:ℝ) (j:ℕ):ℝ:=a*2^j

def dyadicEnvelope (a x:ℝ) (j:ℕ) (y:ℝ):ℝ≥0∞:=
  (ball x (dyadicRadius a j)).indicator (fun _=>ENNReal.ofReal (4*a/(dyadicRadius a j)^2)) y

theorem radialEnvelope_le_dyadic {a:ℝ} (ha:0<a) (x y:ℝ):
    ENNReal.ofReal (radialEnvelope a (x-y))≤∑'j:ℕ,dyadicEnvelope a x j y:=by
  classical
  have hEx:∃j:ℕ,|x-y|<dyadicRadius a j:=by
    obtain ⟨j,hj⟩:=pow_unbounded_of_one_lt (|x-y|/a) (show (1:ℝ)<2 by norm_num)
    exact ⟨j,by unfold dyadicRadius; nlinarith [(div_lt_iff₀ ha).mp hj]⟩
  let j:=Nat.find hEx
  have hj:|x-y|<dyadicRadius a j:=Nat.find_spec hEx
  have hBall:y∈ball x (dyadicRadius a j):=by
    rwa [Metric.mem_ball,Real.dist_eq,abs_sub_comm]
  have hRad:0<dyadicRadius a j:=by unfold dyadicRadius;positivity
  have hLow:(dyadicRadius a j)^2≤4*(a^2+(x-y)^2):=by
    by_cases hj0:j=0
    · rw [hj0];simp [dyadicRadius];nlinarith [sq_nonneg a,sq_nonneg (x-y)]
    · obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hj0
      have hK:¬|x-y|<dyadicRadius a k:=Nat.find_min hEx (by omega)
      have hkR:0<dyadicRadius a k:=by unfold dyadicRadius;positivity
      have hR:dyadicRadius a j=2*dyadicRadius a k:=by rw [hk,dyadicRadius,dyadicRadius,pow_succ];ring
      have H:=pow_le_pow_left₀ hkR.le (le_of_not_gt hK) 2
      rw [sq_abs] at H
      rw [hR]
      nlinarith [sq_nonneg a]
  have hW:radialEnvelope a (x-y)≤4*a/(dyadicRadius a j)^2:=by
    unfold radialEnvelope
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hLow ha.le]
  apply (ENNReal.ofReal_le_ofReal hW).trans
  rw [←indicator_of_mem hBall (f:=fun _=>ENNReal.ofReal (4*a/(dyadicRadius a j)^2))]
  change dyadicEnvelope a x j y≤_
  exact le_tsum (fun j:ℕ=>dyadicEnvelope a x j y) j

theorem dyadicEnvelope_integral_bound {a:ℝ} (ha:0<a) (x:ℝ) (j:ℕ)
    (g:ℝ→ℝ≥0∞) (hg:Measurable g):
    (∫⁻y,dyadicEnvelope a x j y*g y)≤
      (8:ℝ≥0∞)*(2⁻¹:ℝ≥0∞)^j*realCenteredHL g x := by
  let r:=dyadicRadius a j
  have hr:0<r:=by unfold r dyadicRadius;positivity
  have hw:0≤4*a/r^2:=by positivity
  have hB:(∫⁻y in ball x r,g y)≤ENNReal.ofReal (2*r)*realCenteredHL g x:=by
    have H:=realCenteredHL_ball_average_le g hg x hr
    exact (ENNReal.div_le_iff_le_mul (Or.inl ((ENNReal.ofReal_pos.mpr (by positivity:0<2*r)).ne')) (Or.inl ENNReal.ofReal_ne_top)).mp H |>.trans_eq (mul_comm _ _)
  have hI:(∫⁻y,dyadicEnvelope a x j y*g y)=
      ENNReal.ofReal (4*a/r^2)*(∫⁻y in ball x r,g y):=by
    unfold dyadicEnvelope
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro y
    by_cases h:y∈ball x r
    · simp only [r] at h
      rw [indicator_of_mem h,indicator_of_mem h]
    · simp only [r] at h
      rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  rw [hI]
  apply (mul_le_mul' le_rfl hB).trans
  rw [←mul_assoc,←ENNReal.ofReal_mul hw]
  have hC:(4*a/r^2)*(2*r)=8*(2:ℝ)⁻¹^j:=by
    unfold r dyadicRadius
    rw [inv_pow]
    field_simp [ha.ne'] <;> ring
  rw [hC,ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),ENNReal.ofReal_pow (by norm_num :0≤(2:ℝ)⁻¹)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num :0<(2:ℝ))];norm_num

theorem radialEnvelope_integral_le {a:ℝ} (ha:0<a) (x:ℝ)
    (g:ℝ→ℝ≥0∞) (hg:Measurable g):
    (∫⁻y,ENNReal.ofReal (radialEnvelope a (x-y))*g y)≤16*realCenteredHL g x:=by
  calc
    _≤∫⁻y,(∑'j:ℕ,dyadicEnvelope a x j y)*g y:=lintegral_mono fun y=>mul_le_mul' (radialEnvelope_le_dyadic ha x y) le_rfl
    _=∑'j:ℕ,∫⁻y,dyadicEnvelope a x j y*g y:=by
      simp_rw [←ENNReal.tsum_mul_right]
      rw [lintegral_tsum]
      intro j
      exact ((measurable_const.indicator measurableSet_ball).mul hg).aemeasurable
    _≤∑'j:ℕ,(8:ℝ≥0∞)*(2⁻¹:ℝ≥0∞)^j*realCenteredHL g x:=
      ENNReal.tsum_le_tsum (fun j=>dyadicEnvelope_integral_bound ha x j g hg)
    _=_:=by rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two];norm_num

end
end R604
