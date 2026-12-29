module
public import R532.ActualBlowupAwayEnvelope
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact strong operator norm on Schwartz data, with actual output
measure; the local supremum norm is the essential supremum. -/
def actualBlowupNorm (α s γ:ℝ)(U:Set ℝ)(p:Bool):ℝ≥0∞:=
  if p then sInf {C:ℝ≥0∞|∀f:SchwartzMap ℝ ℂ,∀ᵐ x∂volume.restrict U,
    actualEndpointMaximal α s γ 0 0 f x≤C*eLpNorm f ∞ volume}
  else sInf {C:ℝ≥0∞|∀f:SchwartzMap ℝ ℂ,
    (∫⁻x,actualEndpointMaximal α s γ 0 0 f x∂volume.restrict U)≤C*eLpNorm f 1 volume}

theorem actualBlowupNorm_upper {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (U:Set ℝ)(p:Bool){D E:ℝ→ℝ}(hD:Integrable D)(hDp:∀x,0≤D x)(hE:Integrable E)(hEp:∀x,0≤E x)
    (hTrunc:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→∀M≥1,
      ‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 t r‖≤D r)
    (hFull:∀t:ℝ,|t|≤1→∀r:ℝ,r≠0→‖actualFractionalKernel α s γ 0 0 t r‖≤E r):
    actualBlowupNorm α s γ U p≤ENNReal.ofReal (∫r,E r):=by
  cases p
  · unfold actualBlowupNorm
    simp only [Bool.false_eq_true,if_false]
    apply sInf_le
    intro f
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (actualEndpoint_strong_one hα hα1 hs γ 0 0 f hD hDp hE hEp hTrunc hFull)
  · unfold actualBlowupNorm
    simp only [if_true]
    apply sInf_le
    intro f
    exact ae_of_all _ (actualEndpoint_strong_infty hα hα1 hs γ 0 0 f hD hDp hE hEp hTrunc hFull)

theorem actualBlowupNorm_mono {α s γ:ℝ}{U V:Set ℝ}(hUV:U⊆V)(p:Bool):
    actualBlowupNorm α s γ U p≤actualBlowupNorm α s γ V p:=by
  cases p <;> unfold actualBlowupNorm <;> simp only [Bool.false_eq_true,if_false,if_true]
  · apply sInf_le_sInf
    intro C hC f
    exact (lintegral_mono' (Measure.restrict_mono hUV le_rfl) le_rfl).trans (hC f)
  · apply sInf_le_sInf
    intro C hC f
    exact ae_mono (Measure.restrict_mono hUV le_rfl) (hC f)

/-- True fixed-time convolution kernel, integrable from the actual
full kernel majorant (the value at zero is irrelevant). -/
theorem actualBlowup_fixed_kernel_integrable {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    {E:ℝ→ℝ}(hE:Integrable E)(hEp:∀r,0≤E r)
    (hFull:∀r:ℝ,r≠0→‖actualFractionalKernel α s γ 0 0 1 r‖≤E r):
    Integrable (actualFractionalKernel α s γ 0 0 1):=by
  have H:=actualEndpoint_kernel_ae_measurable hα hα1 hs (t:=1) (by norm_num) γ 0 0 0
  have H':AEStronglyMeasurable (actualFractionalKernel α s γ 0 0 1) volume:=by
    have H'' := H.comp_measurePreserving (Measure.measurePreserving_neg (volume:Measure ℝ))
    simpa only [Function.comp_def,zero_sub,neg_neg] using H''
  apply hE.mono' H'
  filter_upwards [(volume:Measure ℝ).ae_ne 0] with r hr
  exact hFull r hr

def actualBlowupBump(n:ℕ):ContDiffBump (0:ℝ):=
  ⟨1/(n+1:ℝ),2/(n+1:ℝ),by positivity,by
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

def actualBlowupBumpSchwartz(n:ℕ):SchwartzMap ℝ ℂ:=
  ((actualBlowupBump n).hasCompactSupport_normed (μ:=volume)).comp_left Complex.ofReal_zero |>.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (actualBlowupBump n).contDiff_normed)

theorem actualBlowupBumpSchwartz_apply(n:ℕ)(x:ℝ):
    actualBlowupBumpSchwartz n x=((actualBlowupBump n).normed volume x:ℝ):=rfl

theorem actualBlowupBumpSchwartz_norm(n:ℕ)(c:ℝ):
    eLpNorm ((actualBlowupBumpSchwartz n).compSubConstCLM ℂ c) 1 volume=1:=by
  let f:= (actualBlowupBumpSchwartz n).compSubConstCLM ℂ c
  rw [eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable]
  have he:(fun x=>‖f x‖ₑ)=(fun x=>ENNReal.ofReal ((actualBlowupBump n).normed volume (x-c))):=by
    funext x
    rw [←ofReal_norm,show f x=actualBlowupBumpSchwartz n (x-c) from rfl,actualBlowupBumpSchwartz_apply]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((actualBlowupBump n).nonneg_normed (μ:=volume) _)]
  rw [he,←ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_sub_right_eq_self,(actualBlowupBump n).integral_normed,ENNReal.ofReal_one]
  · exact ((actualBlowupBump n).integrable_normed (μ:=volume)).comp_sub_right c
  · exact ae_of_all _ fun x=>(actualBlowupBump n).nonneg_normed (μ:=volume) _

theorem actualBlowup_approx_identity {K:ℝ→ℂ}(hK:Integrable K)(c:ℝ):
    ∀ᵐ x∂(volume:Measure ℝ),Tendsto
      (fun n:ℕ=>∫y,K (x-y)*(actualBlowupBumpSchwartz n).compSubConstCLM ℂ c y) atTop
      (𝓝 (K (x-c))):=by
  let G:=fun x=>K (x-c)
  have hG:Integrable G:=hK.comp_sub_right c
  have hB:Tendsto (fun n:ℕ=>(actualBlowupBump n).rOut) atTop (𝓝 0):=by
    have H:=tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop
    have H' := (tendsto_const_nhds (x:=(2:ℝ))).mul (tendsto_inv_atTop_zero.comp H)
    rw [mul_zero] at H'
    apply H'.congr
    intro n
    change (2:ℝ)*((n:ℝ)+1)⁻¹=2/((n:ℝ)+1)
    exact (div_eq_mul_inv _ _).symm
  have H:=ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) (g:=G)
    (K:=2) hB (Eventually.of_forall fun n=>by dsimp[actualBlowupBump];ring_nf; exact le_rfl) hG.locallyIntegrable
  filter_upwards [H] with x hx
  apply hx.congr
  intro n
  rw [MeasureTheory.convolution_def]
  let J:=fun y:ℝ=>(actualBlowupBump n).normed volume (y-c) • K (x-y)
  have HJ:=integral_add_right_eq_self J c (μ:=volume)
  calc
    (∫y,(actualBlowupBump n).normed volume y • G (x-y))=(∫y,J (y+c)):=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by dsimp[J,G];rw [add_sub_cancel_right,show x-(y+c)=x-y-c by ring]
    _=∫y,J y:=HJ
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        dsimp[J]
        rw [actualBlowupBumpSchwartz_apply,mul_comm]

theorem actualBlowupNorm_one_lower {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (U:Set ℝ)(c:ℝ){D:ℝ→ℝ}(hD:Integrable D)(hDp:∀x,0≤D x)
    (hTrunc:∀r:ℝ,r≠0→∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 1 r‖≤D r)
    (hK:Integrable (actualFractionalKernel α s γ 0 0 1)):
    ENNReal.ofReal (∫x in U,‖actualFractionalKernel α s γ 0 0 1 (x-c)‖)≤actualBlowupNorm α s γ U false:=by
  unfold actualBlowupNorm
  simp only [Bool.false_eq_true,if_false]
  apply le_sInf
  intro C hC
  let f:=fun n=> (actualBlowupBumpSchwartz n).compSubConstCLM ℂ c
  let K:=actualFractionalKernel α s γ 0 0 1
  let F(n:ℕ)(x:ℝ):ℝ≥0∞:=ENNReal.ofReal ‖actualEndpointMultiplier α s γ 0 0 1 x (f n)‖
  have hF(n:ℕ):Measurable (F n):=ENNReal.continuous_ofReal.comp
    (((actualEndpoint_multiplier_continuous hα hs γ 0 0 (f n)).comp (continuous_const.prodMk continuous_id)).norm) |>.measurable
  have hMean:∀n, (∫⁻x,F n x∂volume.restrict U)≤C:=by
    intro n
    refine (lintegral_mono (fun x=>actualEndpoint_maximal_norm_le hα hs (t:=1) (by norm_num) γ 0 0 x (f n))).trans ?_
    have H:=hC (f n)
    rw [show eLpNorm (f n) 1 volume=1 from actualBlowupBumpSchwartz_norm n c,mul_one] at H
    exact H
  have hConv(n:ℕ)(x:ℝ):actualEndpointMultiplier α s γ 0 0 1 x (f n)=∫y,K (x-y)*f n y:=
    actualEndpoint_convolution hα hα1 hs (t:=1) (by norm_num) γ 0 0 x (f n) hD hDp hTrunc
  have hLim:∀ᵐ x∂volume.restrict U,Tendsto (fun n:ℕ=>F n x) atTop (𝓝 (ENNReal.ofReal ‖K (x-c)‖)):=by
    apply ae_restrict_of_ae
    filter_upwards [actualBlowup_approx_identity hK c] with x hx
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx.norm).congr
    intro n
    change ENNReal.ofReal ‖∫y,K (x-y)*f n y‖=F n x
    unfold F
    rw [hConv]
  have hI:Integrable (fun x=>‖K (x-c)‖) (volume.restrict U):=(hK.comp_sub_right c).norm.restrict
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>norm_nonneg _)]
  calc
    _=∫⁻x,liminf (fun n=>F n x) atTop ∂volume.restrict U:=lintegral_congr_ae (hLim.mono fun x hx=>hx.liminf_eq.symm)
    _≤liminf (fun n=>∫⁻x,F n x∂volume.restrict U) atTop:=lintegral_liminf_le hF
    _≤C:=liminf_le_of_frequently_le' (Frequently.of_forall hMean)

end
end R532
