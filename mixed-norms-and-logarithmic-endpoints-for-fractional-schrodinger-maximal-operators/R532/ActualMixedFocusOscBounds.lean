module
public import R532.ActualMixedFocusPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMixedFocus_amplitude :
    Continuous (deriv actualMixedProfile) ∧ Continuous (deriv (deriv actualMixedProfile)) ∧
    (∀x:ℝ,HasDerivAt actualMixedProfile (deriv actualMixedProfile x) x) ∧
    (∀x:ℝ,HasDerivAt (deriv actualMixedProfile) (deriv (deriv actualMixedProfile) x) x) :=by
  have hA:ContDiff ℝ 2 (actualMixedProfile:ℝ→ℂ):=actualMixedProfile.smooth 2
  have hD:ContDiff ℝ 1 (deriv actualMixedProfile):=by exact hA.deriv'
  exact ⟨hA.continuous_deriv (by norm_num),hD.continuous_deriv_one,
    fun x=>(hA.differentiable (by norm_num) x).hasDerivAt,
    fun x=>(hD.differentiable (by norm_num) x).hasDerivAt⟩

theorem actualMixedFocus_amplitude_zero {x:ℝ}(hx:1< |x|):
    actualMixedProfile x=0 ∧ deriv actualMixedProfile x=0:=by
  refine ⟨actualMixedProfile_support _ hx.le,?_⟩
  have H:(actualMixedProfile:ℝ→ℂ)=ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact actualMixedProfile_support _ hy.le
  rw [H.deriv_eq,deriv_const]

theorem actualMixedFocus_amplitude_bound:
    ∃M:ℝ,0<M∧∀x∈Icc (-2:ℝ) 2,‖actualMixedProfile x‖≤M∧
      ‖deriv actualMixedProfile x‖≤M∧‖deriv (deriv actualMixedProfile) x‖≤M:=by
  obtain ⟨hD,hDD,hA,hDA⟩:=actualMixedFocus_amplitude
  let G:=fun x:ℝ=>‖actualMixedProfile x‖+‖deriv actualMixedProfile x‖+‖deriv (deriv actualMixedProfile) x‖
  have hG:Continuous G:= (actualMixedProfile.continuous.norm.add hD.norm).add hDD.norm
  obtain ⟨q,hq,hm⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-2:ℝ)≤2)) hG.continuousOn
  refine ⟨1+G q,by dsimp[G];positivity,fun x hx=>?_⟩
  have H:=hm hx
  dsimp[G] at H ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith [norm_nonneg (actualMixedProfile x),
    norm_nonneg (deriv actualMixedProfile x),norm_nonneg (deriv (deriv actualMixedProfile) x)]

def actualMixedFocusOsc (α L X:ℝ):ℂ:=
  ∫z in (-2:ℝ)..2,actualMixedProfile z*actualPhaseExp (actualMixedFocusPhase α L X) z

theorem actualMixedFocus_osc_bounds {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃B>0,∀L X:ℝ,1≤L→
      ‖actualMixedFocusOsc α L X‖≤B*L^(-1/2:ℝ)∧
      (2*L≤ |X|→‖actualMixedFocusOsc α L X‖≤B/|X|^2):=by
  obtain ⟨M,hM,HM⟩:=actualMixedFocus_amplitude_bound
  obtain ⟨hD,hDD,hA,hDA⟩:=actualMixedFocus_amplitude
  let c:=α*(1-α)/64
  have hc:0<c:=by dsimp[c];positivity
  let B:=1+40*M/Real.sqrt c+1040*M
  refine ⟨B,by dsimp[B];positivity,fun L X hL=>?_⟩
  have hL0:0<L:=zero_lt_one.trans_le hL
  let f:=actualMixedFocusPhase α L X
  let u:=actualMixedFocusSlope α L X
  let du:=actualMixedFocusCurv α L
  let ddu:=actualMixedFocusThird α L
  obtain ⟨hf,hu,hdu,hddu⟩:=actualMixedFocus_continuity α L X
  have H (z:ℝ)(hz:z∈Icc (-2:ℝ) 2):=actualMixedFocus_derivatives α L X hz
  have H1 (z:ℝ)(hz:z∈Icc (-2:ℝ) 2):=actualMixedFocus_phase_bounds (L:=L) (X:=X) hα hα1 hL0 hz
  have hA1:actualMixedProfile (-2)=0∧deriv actualMixedProfile (-2)=0:=actualMixedFocus_amplitude_zero (by norm_num)
  have hA2:actualMixedProfile 2=0∧deriv actualMixedProfile 2=0:=actualMixedFocus_amplitude_zero (by norm_num)
  have hInt:(∫z in (-2:ℝ)..2,‖deriv actualMixedProfile z‖)≤4*M:=by
    have H:=intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-2:ℝ)≤2)
      (hD.norm.continuousOn.intervalIntegrable_of_Icc (by norm_num : (-2:ℝ)≤2))
      (intervalIntegrable_const (c:=M)) (fun z hz=>(HM z hz).2.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    norm_num at H
    exact H
  constructor
  · have S:=actualOscillation_second_weighted (by norm_num : (-2:ℝ)≤2) (mul_pos hL0 hc)
      f u du hf hu hdu (fun z hz=>(H z hz).1) (fun z hz=>(H z hz).2.1)
      (Or.inl fun z hz=>by have h:= (H1 z hz).1; dsimp[c,du]; linarith)
      actualMixedProfile (deriv actualMixedProfile) actualMixedProfile.continuous.continuousOn hD.continuousOn (fun z hz=>hA z)
    change ‖actualMixedFocusOsc α L X‖≤_ at S
    rw [hA2.1,norm_zero,zero_add] at S
    refine S.trans ?_
    calc
      _≤(10/Real.sqrt (L*c))*(4*M):=mul_le_mul_of_nonneg_left hInt (by positivity)
      _=(40*M/Real.sqrt c)*L^(-1/2:ℝ):=by
        rw [Real.sqrt_mul hL0.le,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hL0.le,←Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.2 hL0).ne',(Real.sqrt_pos.2 hc).ne'] <;> ring
      _≤_:=mul_le_mul_of_nonneg_right (by dsimp[B];linarith) (Real.rpow_nonneg hL0.le _)
  · intro hX
    have hX0:0< |X|:=(by linarith : 0<2*L).trans_le hX
    have S:=actualOscillation_nonstationary_decay (by norm_num : (-2:ℝ)≤2)
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)≤2) hM.le hX0
      f u du ddu hf hu hdu hddu (fun z hz=>(H z hz).1) (fun z hz=>(H z hz).2.1) (fun z hz=>(H z hz).2.2)
      (fun z hz=>by
        have h:= (H1 z hz).2.1
        change (1/2)*|X|≤ |actualMixedFocusSlope α L X z|
        have habs:=abs_sub_abs_le_abs_sub X (actualMixedFocusSlope α L X z)
        rw [abs_sub_comm] at habs
        linarith) 
      (fun z hz=>⟨(H1 z hz).2.2.1.trans (by linarith),(H1 z hz).2.2.2.trans (by linarith)⟩)
      actualMixedProfile (deriv actualMixedProfile) (deriv (deriv actualMixedProfile))
      actualMixedProfile.continuous.continuousOn hD.continuousOn hDD.continuousOn
      (fun z hz=>hA z) (fun z hz=>hDA z) hA1.1 hA2.1 hA1.2 hA2.2 HM
    change ‖actualMixedFocusOsc α L X‖≤_ at S
    refine S.trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp[B]
    norm_num
    linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤40) hM.le) (Real.sqrt_nonneg c)]

end
end R532
