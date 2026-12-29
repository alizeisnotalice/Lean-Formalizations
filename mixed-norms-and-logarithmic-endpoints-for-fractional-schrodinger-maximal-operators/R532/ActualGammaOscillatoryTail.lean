module
public import R532.ActualGammaLaplaceIdentity

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualGammaDampAmplitude (s ε x:ℝ):ℝ:=x^(-s)*Real.exp (-ε*x)
def actualGammaDampAmplitudeD (s ε x:ℝ):ℝ:=
  (-s*x^(-s-1))*Real.exp (-ε*x)+x^(-s)*(-ε*Real.exp (-ε*x))

theorem actualGammaDampAmplitude_hasDeriv (s ε:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (actualGammaDampAmplitude s ε) (actualGammaDampAmplitudeD s ε x) x:=by
  unfold actualGammaDampAmplitude actualGammaDampAmplitudeD
  have H:= (Real.hasDerivAt_rpow_const (p:= -s) (Or.inl hx.ne')).mul
    (((hasDerivAt_id x).const_mul (-ε)).exp)
  convert H using 1
  · funext y;rfl
  · simp only [id_eq];ring

theorem actualGammaDampAmplitude_continuousOn (s ε:ℝ){R S:ℝ}(hR:0<R):
    ContinuousOn (actualGammaDampAmplitude s ε) (Icc R S):=
  (actualRpow_continuousOn_positive hR _).mul (by fun_prop)

theorem actualGammaDampAmplitudeD_continuousOn (s ε:ℝ){R S:ℝ}(hR:0<R):
    ContinuousOn (actualGammaDampAmplitudeD s ε) (Icc R S):=by
  unfold actualGammaDampAmplitudeD
  exact ((continuousOn_const.mul (actualRpow_continuousOn_positive hR _)).mul (by fun_prop)).add
    ((actualRpow_continuousOn_positive hR _).mul (by fun_prop))

theorem actualGammaDampAmplitude_nonneg (s ε:ℝ){x:ℝ}(hx:0<x):
    0≤actualGammaDampAmplitude s ε x:=mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le

theorem actualGammaDampAmplitudeD_nonpos {s ε x:ℝ}(hs:0≤s)(hε:0≤ε)(hx:0<x):
    actualGammaDampAmplitudeD s ε x≤0:=by
  unfold actualGammaDampAmplitudeD
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
    (Real.rpow_nonneg hx.le _)) (Real.exp_pos _).le)
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx.le _)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (Real.exp_pos _).le))

theorem actualGammaDampAmplitude_factor (s ε x:ℝ):
    actualGammaLaplaceIntegrand (-s) ((ε:ℂ)-Complex.I) x=
      (actualGammaDampAmplitude s ε x:ℂ)*actualPhaseExp id x:=by
  unfold actualGammaLaplaceIntegrand actualGammaDampAmplitude actualPhaseExp
  rw [Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  simp only [id_eq]
  ring

/-- Uniform tail for the real Gamma oscillation at every nonnegative
damping parameter, on actual finite intervals. -/
theorem actualGammaDamp_interval_tail {s ε R S:ℝ}(hs:0<s)(hε:0≤ε)(hR:0<R)(hRS:R≤S):
    ‖∫x in R..S,actualGammaLaplaceIntegrand (-s) ((ε:ℂ)-Complex.I) x‖≤4*R^(-s):=by
  let A:=actualGammaDampAmplitude s ε
  let dA:=actualGammaDampAmplitudeD s ε
  have hA:ContinuousOn A (Icc R S):=actualGammaDampAmplitude_continuousOn s ε hR
  have hdA:ContinuousOn dA (Icc R S):=actualGammaDampAmplitudeD_continuousOn s ε hR
  have hD(x)(hx:x∈Icc R S):HasDerivAt A (dA x) x:=actualGammaDampAmplitude_hasDeriv s ε (hR.trans_le hx.1)
  have hBound:=actualOscillation_first_weighted hRS (show (0:ℝ)<1 by norm_num)
    id (fun _:ℝ=>1) (fun _:ℝ=>0) continuous_id.continuousOn continuousOn_const continuousOn_const
    (fun x _=>hasDerivAt_id x) (fun x _=>hasDerivAt_const x (1:ℝ))
    (fun _ _=>by norm_num) (Or.inl fun _ _=>le_rfl)
    (fun x=>(A x:ℂ)) (fun x=>(dA x:ℂ))
    (Complex.continuous_ofReal.comp_continuousOn hA) (Complex.continuous_ofReal.comp_continuousOn hdA)
    (fun x hx=>(hD x hx).ofReal_comp)
  have hEq:(∫x in R..S,‖(dA x:ℂ)‖)=A R-A S:=by
    have H:∫x in R..S,dA x=A S-A R:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hRS] using hD) (hdA.intervalIntegrable_of_Icc hRS)
    have he:(∫x in R..S,‖(dA x:ℂ)‖)=∫x in R..S,-dA x:=by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx':x∈Icc R S:=by simpa only [uIcc_of_le hRS] using hx
      change ‖(dA x:ℂ)‖= -dA x
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (actualGammaDampAmplitudeD_nonpos hs.le hε (hR.trans_le hx'.1))]
    rw [he,intervalIntegral.integral_neg,H]
    ring
  rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actualGammaDampAmplitude_nonneg s ε (hR.trans_le hRS))] at hBound
  simp_rw [actualGammaDampAmplitude_factor]
  change ‖∫x in R..S,(A x:ℂ)*actualPhaseExp id x‖≤_
  refine hBound.trans ?_
  have hM:A R≤R^(-s):=by
    unfold A actualGammaDampAmplitude
    simpa using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) hR.le)) (Real.rpow_nonneg hR.le (-s))
  linarith

theorem actualGammaDamp_ray_tail {s ε R:ℝ}(hs:0<s)(hs1:s<1)(hε:0<ε)(hR:0<R):
    ‖∫x in Ioi R,actualGammaLaplaceIntegrand (-s) ((ε:ℂ)-Complex.I) x‖≤4*R^(-s):=by
  have hI:=actualGammaLaplaceIntegrand_integrable (r:= -s) (by linarith)
    (b:=(ε:ℂ)-Complex.I) (by simpa using hε)
  have hIR:IntegrableOn (actualGammaLaplaceIntegrand (-s) ((ε:ℂ)-Complex.I)) (Ioi R):=
    hI.mono_set (Ioi_subset_Ioi hR.le)
  have hT:=intervalIntegral_tendsto_integral_Ioi R hIR (tendsto_id: Tendsto id atTop (atTop:Filter ℝ))
  apply le_of_tendsto hT.norm
  filter_upwards [eventually_ge_atTop R] with S hRS
  exact actualGammaDamp_interval_tail hs hε.le hR hRS

end
end R532
