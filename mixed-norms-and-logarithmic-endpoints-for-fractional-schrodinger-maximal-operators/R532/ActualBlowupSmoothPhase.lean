module
public import R532.ActualBlowupNormDefs
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_truncated_smooth {α M:ℝ}(hα:0<α)(hM:0<M)(s γ t:ℝ):
    ContDiff ℝ ∞ (actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 t):=by
  let A:=fun ξ:ℝ=>(Ioc (-(M*4)) (M*4)).indicator
    (fun ξ:ℝ=>(actualEndpointCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t 0 ξ) ξ
  have hA:Continuous (fun ξ:ℝ=>(actualEndpointCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t 0 ξ):=
    (Complex.continuous_ofReal.comp (actualEndpointCutoff_smooth.continuous.comp (continuous_id.div_const M))).mul
      (actualFractionalPhysicalRay_continuous hα 1 s γ 0 0 t 0)
  have hMoment(n:ℕ):Integrable (fun v:ℝ=>‖v‖^n*‖A v‖):=by
    have H:IntegrableOn (fun ξ:ℝ=>‖ξ‖^n*‖(actualEndpointCutoff (ξ/M):ℂ)*
          actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t 0 ξ‖) (Ioc (-(M*4)) (M*4)):=
      ((continuous_norm.pow n).mul hA.norm).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI:=H.integrable_indicator measurableSet_Ioc
    convert hI using 1
    funext ξ
    by_cases h:ξ∈Ioc (-(M*4)) (M*4)
    · simp [A,indicator_of_mem h]
    · simp [A,indicator_of_notMem h]
  have H:ContDiff ℝ ∞ (𝓕 A):=Real.contDiff_fourier (fun n _=>hMoment n)
  have hC:ContDiff ℝ ∞ (fun x:ℝ=>(𝓕 A) (-x/(2*Real.pi)) /(2*(Real.pi:ℂ))):=
    (H.comp (contDiff_id.neg.div_const _)).div_const _
  have hEq:actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 t =
      fun x:ℝ=>(𝓕 A) (-x/(2*Real.pi))/(2*(Real.pi:ℂ)):=by
    funext x
    unfold actualSmoothTruncatedKernel
    rw [Real.fourier_real_eq_integral_exp_smul,intervalIntegral.integral_of_le (show -(M*4)≤M*4 by linarith)]
    congr 1
    have hF:(fun ξ:ℝ=>Complex.exp (((-2*Real.pi*ξ*(-x/(2*Real.pi)):ℝ):ℂ)*Complex.I) • A ξ)=
         (Ioc (-(M*4)) (M*4)).indicator (fun ξ=>(actualEndpointCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 s γ 0 0 t x ξ):=by
      funext ξ
      by_cases h:ξ∈Ioc (-(M*4)) (M*4)
      · simp only [A,indicator_of_mem h,smul_eq_mul]
        rw [show -2*Real.pi*ξ*(-x/(2*Real.pi))=x*ξ by field_simp [Real.pi_ne_zero] <;> ring]
        have E:=actualEndpoint_phase_shift α s γ 0 0 t 0 (-x) ξ
        rw [zero_sub,neg_neg] at E
        rw [←E]
        ring
      · simp [A,indicator_of_notMem h]
    rw [hF,integral_indicator measurableSet_Ioc]
  rw [hEq]
  exact hC

def actualBlowupSoftPhase (δ:ℝ)(z:ℂ):ℂ:=
  (starRingEnd ℂ) z / (Real.sqrt (‖z‖^2+δ):ℂ)

theorem actualBlowupSoftPhase_smooth {δ:ℝ}(hδ:0<δ):ContDiff ℝ ∞ (actualBlowupSoftPhase δ):=by
  unfold actualBlowupSoftPhase
  have H:ContDiff ℝ ∞ (fun z:ℂ=>Real.sqrt (‖z‖^2+δ)):=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun z=>by positivity)
  have E:(fun z:ℂ=>(starRingEnd ℂ) z/(Real.sqrt (‖z‖^2+δ):ℂ))=
    (fun z:ℂ=>(starRingEnd ℂ) z*(((Real.sqrt (‖z‖^2+δ))⁻¹:ℝ):ℂ)):=by
    funext z
    rw [Complex.ofReal_inv,div_eq_mul_inv]
  rw [E]
  exact Complex.conjCLE.contDiff.mul (Complex.ofRealCLM.contDiff.comp
    (H.inv (fun z=> (Real.sqrt_pos.mpr (by positivity)).ne')))


theorem actualBlowupSoftPhase_bound {δ:ℝ}(hδ:0<δ)(z:ℂ):‖actualBlowupSoftPhase δ z‖≤1:=by
  unfold actualBlowupSoftPhase
  rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).2
  rw [one_mul]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)

def actualBlowupGrowingCutoff(n:ℕ)(x:ℝ):ℝ:=actualEndpointCutoff (x/(n+1:ℝ))

theorem actualBlowupGrowingCutoff_compact(n:ℕ):HasCompactSupport (actualBlowupGrowingCutoff n):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x:=0) (r:=4*(n+1:ℝ)))
  intro x hx
  change dist x 0≤4*(n+1:ℝ)
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  have H:3< |x/(n+1:ℝ)|:=by
    rw [abs_div,abs_of_pos (show (0:ℝ)<n+1 by positivity)]
    apply (lt_div_iff₀ (show (0:ℝ)<n+1 by positivity)).2
    linarith
  exact hx (actualEndpointCutoff_zero _ H)

theorem actualBlowupGrowingCutoff_eventually_one(x:ℝ):
    ∀ᶠn:ℕ in atTop,actualBlowupGrowingCutoff n x=1:=by
  have H:=tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [H.eventually (eventually_ge_atTop |x|)] with n hn
  apply actualEndpointCutoff_one
  rw [abs_div,abs_of_pos (show (0:ℝ)<n+1 by positivity)]
  exact (div_le_one (show (0:ℝ)<n+1 by positivity)).2 hn

def actualBlowupPhaseTest (α s γ c:ℝ)(n:ℕ):ℝ→ℂ:=fun y=>
  (actualBlowupGrowingCutoff n (y-c):ℂ)*actualBlowupSoftPhase (1/(n+1:ℝ))
    (actualSmoothTruncatedKernel actualEndpointCutoff 4 (n+1:ℝ) α s γ 0 0 1 (c-y))

theorem actualBlowupPhaseTest_smooth {α:ℝ}(hα:0<α)(s γ c:ℝ)(n:ℕ):
    ContDiff ℝ ∞ (actualBlowupPhaseTest α s γ c n):=by
  have hχ:ContDiff ℝ ∞ (actualBlowupGrowingCutoff n):=actualEndpointCutoff_smooth.comp (contDiff_id.div_const _)
  unfold actualBlowupPhaseTest
  exact (Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_id.sub contDiff_const))).mul
    ((actualBlowupSoftPhase_smooth (by positivity)).comp
      ((actualBlowup_truncated_smooth hα (by positivity) s γ 1).comp (contDiff_const.sub contDiff_id)))

theorem actualBlowupPhaseTest_compact (α s γ c:ℝ)(n:ℕ):HasCompactSupport (actualBlowupPhaseTest α s γ c n):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x:=c) (r:=4*(n+1:ℝ)))
  intro y hy
  change dist y c≤4*(n+1:ℝ)
  rw [Real.dist_eq]
  by_contra! hb
  have H:3< |(y-c)/(n+1:ℝ)|:=by
    rw [abs_div,abs_of_pos (show (0:ℝ)<n+1 by positivity)]
    exact (lt_div_iff₀ (show (0:ℝ)<n+1 by positivity)).2 (by linarith)
  apply hy
  unfold actualBlowupPhaseTest actualBlowupGrowingCutoff
  rw [actualEndpointCutoff_zero _ H,Complex.ofReal_zero,zero_mul]

def actualBlowupPhaseSchwartz {α:ℝ}(hα:0<α)(s γ c:ℝ)(n:ℕ):SchwartzMap ℝ ℂ:=
  (actualBlowupPhaseTest_compact α s γ c n).toSchwartzMap (actualBlowupPhaseTest_smooth hα s γ c n)

theorem actualBlowupPhaseSchwartz_bound {α:ℝ}(hα:0<α)(s γ c:ℝ)(n:ℕ)(x:ℝ):
    ‖actualBlowupPhaseSchwartz hα s γ c n x‖≤1:=by
  change ‖actualBlowupPhaseTest α s γ c n x‖≤1
  unfold actualBlowupPhaseTest actualBlowupGrowingCutoff
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actualEndpointCutoff_nonneg _)]
  exact (mul_le_mul (actualEndpointCutoff_le_one _) (actualBlowupSoftPhase_bound (by positivity) _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end
end R532
