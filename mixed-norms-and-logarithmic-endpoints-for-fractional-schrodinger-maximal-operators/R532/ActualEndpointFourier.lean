module
public import R532.ActualEndpointCommonEnvelope
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- The original unnormalized Fourier convention, obtained by rescaling
the genuine Mathlib Schwartz Fourier transform. -/
def actualEndpointFourier (f:SchwartzMap ℝ ℂ)(ξ:ℝ):ℂ:=
  (𝓕 f) (ξ/(2*Real.pi))

theorem actualEndpointFourier_integral (f:SchwartzMap ℝ ℂ)(ξ:ℝ):
    actualEndpointFourier f ξ=∫y:ℝ,Complex.exp (((-y*ξ:ℝ):ℂ)*Complex.I)*f y:=by
  unfold actualEndpointFourier
  rw [←SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y=>by
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring)

theorem actualEndpointFourier_integrable (f:SchwartzMap ℝ ℂ):Integrable (actualEndpointFourier f):=
  (SchwartzMap.integrable (𝓕 f)).comp_div (by positivity : (2*Real.pi:ℝ)≠0)

theorem actualEndpointFourier_continuous (f:SchwartzMap ℝ ℂ):Continuous (actualEndpointFourier f):=
  (𝓕 f).continuous.comp (continuous_id.div_const _)

def actualEndpointMultiplier (α s γ κ τ t x:ℝ)(f:SchwartzMap ℝ ℂ):ℂ:=
  (∫ξ:ℝ,actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ*actualEndpointFourier f ξ)/(2*(Real.pi:ℂ))

def actualEndpointTruncatedMultiplier (M α s γ κ τ t x:ℝ)(f:SchwartzMap ℝ ℂ):ℂ:=
  (∫ξ in -(M*4)..M*4,(actualEndpointCutoff (ξ/M):ℂ)*
    actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ*actualEndpointFourier f ξ)/(2*(Real.pi:ℂ))

theorem actualEndpointAmplitude_bound {s:ℝ}(hs:0<s)(γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀ξ,actualJapanese ξ ^ (-s)/actualLogWeight γ κ τ ξ≤C:=by
  obtain ⟨A,hA,hB⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  let V:=fun ξ=>actualJapanese ξ ^ (-s)/actualLogWeight γ κ τ ξ
  let W:=actualLogWeight γ κ τ 1
  have hW:0<W:=actualLogWeight_pos γ κ τ 1
  have hV:Continuous V:=
    ((actualJapanese_smooth.rpow_const_of_ne (fun x=>(zero_lt_one.trans_le (actualJapanese_ge_one x)).ne')).continuous.div
       (actualLogWeight_smooth γ κ τ).continuous (fun x=>(actualLogWeight_pos γ κ τ x).ne'))
  obtain ⟨z,hz,hMax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (-1:ℝ)≤1 by norm_num)) hV.continuousOn
  let C:=1+|V z|+A/W
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,fun ξ=>?_⟩
  by_cases hξ:|ξ| ≤1
  · exact (hMax (abs_le.mp hξ)).trans (by dsimp[C];nlinarith [le_abs_self (V z),div_nonneg hA.le hW.le])
  · let r:=|ξ|
    have hr:1≤r:=le_of_not_ge hξ
    have hr0:0<r:=zero_lt_one.trans_le hr
    have H:= (hB 1 le_rfl r hr0).2 hr
    rw [actualBesselWeight_exact s γ κ τ le_rfl,one_mul,div_one] at H
    have H':V r*W≤A*r^(-s+s/2):=by dsimp[V,W];ring_nf at H ⊢;exact H
    have H'':V r≤A/W:=(le_div_iff₀ hW).2 (H'.trans (by
      simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)) hA.le))
    have he:V ξ=V r:=by
      rcases le_total 0 ξ with hh|hh
      · simp [V,r,abs_of_nonneg hh]
      · simp [V,r,abs_of_nonpos hh,actualJapanese_even,actualLogWeight_even]
    change V ξ≤C
    rw [he]
    exact H''.trans (by dsimp[C];linarith [abs_nonneg (V z)])

theorem actualEndpointTruncatedMultiplier_limit {α s:ℝ}(hα:0<α)(hs:0<s)(γ κ τ t x:ℝ)(f:SchwartzMap ℝ ℂ):
    Tendsto (fun M=>actualEndpointTruncatedMultiplier M α s γ κ τ t x f) atTop
      (𝓝 (actualEndpointMultiplier α s γ κ τ t x f)):=by
  obtain ⟨C,hC,hB⟩:=actualEndpointAmplitude_bound hs γ κ τ
  let V:=actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x
  let u:=actualEndpointFourier f
  have hV:=actualFractionalPhysicalRay_continuous hα 1 s γ κ τ t x
  have hu:=actualEndpointFourier_continuous f
  let G(M ξ:ℝ):ℂ:=(Ioc (-(M*4)) (M*4)).indicator (fun ξ=>(actualEndpointCutoff (ξ/M):ℂ)*V ξ*u ξ) ξ
  have hG:Tendsto (fun M:ℝ=>∫ξ,G M ξ) atTop (𝓝 (∫ξ,V ξ*u ξ)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ=>C*‖u ξ‖)
    · exact Eventually.of_forall (fun M=>(((Complex.continuous_ofReal.comp
        (actualEndpointCutoff_smooth.continuous.comp (continuous_id.div_const M))).mul hV).mul hu).aestronglyMeasurable.indicator measurableSet_Ioc)
    · apply Eventually.of_forall
      intro M
      apply ae_of_all
      intro ξ
      have hNorm:‖V ξ‖≤C:=by
        unfold V actualFractionalPhysicalRayIntegrand
        rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
          (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (actualJapanese_ge_one ξ)) _) (actualLogWeight_pos γ κ τ _))]
        exact hB ξ
      have hA:‖(actualEndpointCutoff (ξ/M):ℂ)‖≤1:=by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actualEndpointCutoff_nonneg _)]
        exact actualEndpointCutoff_le_one _
      unfold G
      by_cases hx:ξ∈Ioc (-(M*4)) (M*4)
      · rw [indicator_of_mem hx,norm_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hNorm) (norm_nonneg _)
      · rw [indicator_of_notMem hx,norm_zero];positivity
    · exact (actualEndpointFourier_integrable f).norm.const_mul C
    · apply ae_of_all
      intro ξ
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (|ξ|+1)] with M hM
      have hM0:0<M:=by linarith [abs_nonneg ξ]
      have hcut:actualEndpointCutoff (ξ/M)=1:=by
        apply actualEndpointCutoff_one
        rw [abs_div,abs_of_pos hM0]
        exact (div_le_one hM0).2 (by linarith)
      have hx:ξ∈Ioc (-(M*4)) (M*4):=⟨by linarith [neg_abs_le ξ],by linarith [le_abs_self ξ]⟩
      unfold G
      rw [indicator_of_mem hx,hcut,Complex.ofReal_one,one_mul]
  have H:=hG.div_const (2*(Real.pi:ℂ))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM0
  unfold actualEndpointTruncatedMultiplier
  rw [intervalIntegral.integral_of_le (show -(M*4)≤M*4 by linarith)]
  congr 1
  rw [show G M=(Ioc (-(M*4)) (M*4)).indicator (fun ξ=>(actualEndpointCutoff (ξ/M):ℂ)*V ξ*u ξ) from rfl,
    integral_indicator measurableSet_Ioc]

end
end R532
