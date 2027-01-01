module
public import R604.ActualJointPlaneFrameInvariant
public import R604.ActualSmoothCutoff
@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ContDiff FourierTransform SchwartzMap InnerProductSpace Convolution
noncomputable section
set_option maxHeartbeats 1000000

def actualRadialSeedFunction (d:ℕ)(x:Ambient d):ℂ:=
  smoothExtraCutoff (512*‖x‖^2)

theorem actualRadialSeedFunction_zero {d:ℕ}{x:Ambient d}(hx:1/16≤‖x‖):
    actualRadialSeedFunction d x=0:=by
  apply smoothExtraCutoff_zero
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (‖x‖-1/16)]

theorem actualRadialSeed_compact (d:ℕ):HasCompactSupport (actualRadialSeedFunction d):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Ambient d) (1/16))
  intro x hx
  simp only [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun H=>hx (actualRadialSeedFunction_zero H.le))

def actualRadialSeed (d:ℕ):AmbientPacket d:=
  (actualRadialSeed_compact d).toSchwartzMap
    (show ContDiff ℝ ∞ (actualRadialSeedFunction d) from
      smoothExtraCutoff.smooth'.comp (show ContDiff ℝ ∞ (fun x:Ambient d=>512*‖x‖^2) by simp_rw [EuclideanSpace.real_norm_sq_eq];apply contDiff_const.mul;apply ContDiff.sum;intro i hi;exact (ambientCoordCLM i).contDiff.pow 2))

theorem actualRadialSeed_zero {d:ℕ}{x:Ambient d}(hx:1/16≤‖x‖):actualRadialSeed d x=0:=
  actualRadialSeedFunction_zero hx

theorem actualRadialSeed_radial (d:ℕ):JointPsiRadial (actualRadialSeed d):=by
  intro x y h
  change smoothExtraCutoff (512*‖x‖^2)=smoothExtraCutoff (512*‖y‖^2)
  rw [h]

theorem actualRadialSeed_re_nonneg (d:ℕ)(x:Ambient d):0≤(actualRadialSeed d x).re:=by
  change 0≤(smoothExtraCutoff (512*‖x‖^2)).re
  rw [smoothExtraCutoff_value,Complex.ofReal_re]
  exact wideCutoffBump.nonneg

theorem actualRadialSeed_im_zero (d:ℕ)(x:Ambient d):(actualRadialSeed d x).im=0:=by
  change (smoothExtraCutoff (512*‖x‖^2)).im=0
  rw [smoothExtraCutoff_value,Complex.ofReal_im]

theorem actualRadialSeed_one {d:ℕ}{x:Ambient d}(hx:‖x‖≤1/32):actualRadialSeed d x=1:=by
  apply smoothExtraCutoff_one
  rw [abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]
end
end R604
