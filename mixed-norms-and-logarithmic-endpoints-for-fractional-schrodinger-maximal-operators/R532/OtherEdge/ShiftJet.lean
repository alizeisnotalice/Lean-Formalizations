module
public import R532.CFJLZ36.AnnulusKernel

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shiftPhase (u:ℝ)(x:ℝ):ℂ:=actualPhaseExp (fun z=>u*z) x

def shiftSlope (u:ℝ):ℂ:=(u:ℂ)*Complex.I

theorem shiftPhase_cont (u:ℝ):Continuous (shiftPhase u):=by unfold shiftPhase actualPhaseExp;fun_prop

theorem shiftPhase_hasDeriv (u x:ℝ):HasDerivAt (shiftPhase u) (shiftSlope u*shiftPhase u x) x:=
  actualPhaseExp_hasDeriv (by simpa using (hasDerivAt_id x).const_mul u)

theorem shiftPhase_norm (u x:ℝ):‖shiftPhase u x‖=1:=actualPhaseExp_norm _ _

theorem shiftSlope_norm (u:ℝ):‖shiftSlope u‖=|u|:=by simp [shiftSlope,Complex.norm_real,Real.norm_eq_abs]

theorem shiftPhase_sub_bound (u x:ℝ):‖shiftPhase u x-1‖≤|u| * |x|:=by
  have H:= @Real.norm_exp_I_mul_ofReal_sub_one_le (u*x)
  simpa [shiftPhase,actualPhaseExp,mul_comm Complex.I,Real.norm_eq_abs,abs_mul] using H

def shiftedJet (A:ActualAnnulusAmplitude (1/4) 4)(u:ℝ)(hu:|u|≤1):
    ActualAnnulusAmplitude (1/4) 4 where
  A:=fun x=>A.A x*(shiftPhase u x-1)
  dA:=fun x=>A.dA x*(shiftPhase u x-1)+A.A x*(shiftSlope u*shiftPhase u x)
  ddA:=fun x=>A.ddA x*(shiftPhase u x-1)+A.dA x*(shiftSlope u*shiftPhase u x)+
    (A.dA x*(shiftSlope u*shiftPhase u x)+A.A x*(shiftSlope u*(shiftSlope u*shiftPhase u x)))
  M:=8*A.M*|u|
  hM:=by have H:=A.hM;positivity
  hA:=A.hA.mul ((shiftPhase_cont u).continuousOn.sub continuousOn_const)
  hdA:=(A.hdA.mul ((shiftPhase_cont u).continuousOn.sub continuousOn_const)).add
    (A.hA.mul (continuousOn_const.mul (shiftPhase_cont u).continuousOn))
  hddA:=((A.hddA.mul ((shiftPhase_cont u).continuousOn.sub continuousOn_const)).add
    (A.hdA.mul (continuousOn_const.mul (shiftPhase_cont u).continuousOn))).add
    ((A.hdA.mul (continuousOn_const.mul (shiftPhase_cont u).continuousOn)).add
      (A.hA.mul (continuousOn_const.mul (continuousOn_const.mul (shiftPhase_cont u).continuousOn))))
  hDA:=fun x hx=>(A.hDA x hx).mul ((shiftPhase_hasDeriv u x).sub_const 1)
  hdDA:=fun x hx=>((A.hdDA x hx).mul ((shiftPhase_hasDeriv u x).sub_const 1)).add
    ((A.hDA x hx).mul ((shiftPhase_hasDeriv u x).const_mul (shiftSlope u)))
  hAa:=by rw [A.hAa,zero_mul]
  hAb:=by rw [A.hAb,zero_mul]
  hdAa:=by rw [A.hdAa,A.hAa,zero_mul,zero_mul,zero_add]
  hdAb:=by rw [A.hdAb,A.hAb,zero_mul,zero_mul,zero_add]
  hNorm:=by
    intro x hx
    have h:=A.hNorm x hx
    have hM:=A.hM
    have hz:0≤|u|:=abs_nonneg _
    have hx':|x|≤4:=by rw [abs_of_nonneg (by linarith [hx.1])];exact hx.2
    have hv:‖shiftPhase u x-1‖≤4*|u|:=(shiftPhase_sub_bound u x).trans (by nlinarith [mul_le_mul_of_nonneg_left hx' hz])
    have hU:‖shiftSlope u*shiftPhase u x‖=|u|:=by simp [norm_mul,shiftSlope_norm,shiftPhase_norm]
    have hu2:‖shiftSlope u*(shiftSlope u*shiftPhase u x)‖≤|u|:=by rw [norm_mul,shiftSlope_norm,hU];nlinarith [mul_le_mul_of_nonneg_left hu hz]
    have b0:‖A.A x*(shiftPhase u x-1)‖≤A.M*(4*|u|):=by rw [norm_mul];exact mul_le_mul h.1 hv (norm_nonneg _) hM
    have b1:‖A.dA x*(shiftPhase u x-1)‖≤A.M*(4*|u|):=by rw [norm_mul];exact mul_le_mul h.2.1 hv (norm_nonneg _) hM
    have b2:‖A.ddA x*(shiftPhase u x-1)‖≤A.M*(4*|u|):=by rw [norm_mul];exact mul_le_mul h.2.2 hv (norm_nonneg _) hM
    have d0:‖A.A x*(shiftSlope u*shiftPhase u x)‖≤A.M*|u|:=by rw [norm_mul,hU];exact mul_le_mul_of_nonneg_right h.1 hz
    have d1:‖A.dA x*(shiftSlope u*shiftPhase u x)‖≤A.M*|u|:=by rw [norm_mul,hU];exact mul_le_mul_of_nonneg_right h.2.1 hz
    have e0:‖A.A x*(shiftSlope u*(shiftSlope u*shiftPhase u x))‖≤A.M*|u|:=by rw [norm_mul];exact mul_le_mul h.1 hu2 (norm_nonneg _) hM
    exact ⟨b0.trans (by nlinarith [mul_nonneg hM hz]),
      ((norm_add_le _ _).trans (add_le_add b1 d0)).trans (by nlinarith [mul_nonneg hM hz]),
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b2 d1))
        ((norm_add_le _ _).trans (add_le_add d1 e0)))).trans (by nlinarith [mul_nonneg hM hz])⟩

end
end R532.OtherEdge
