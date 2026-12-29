module
public import R532.Gliding.MainSingularWeightAlgebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainPaperKernel_measurable {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(γ κ τ:ℝ){t:ℝ}(ht:|t|≤1):
    Measurable (actualFractionalKernel α s γ κ τ t):=by
  let u:=fun n:ℕ=>(n:ℝ)+1
  let V:=fun n:ℕ=>fun z:ℝ=>if z=0 then actualFractionalKernel α s γ κ τ t 0 else
    actualSmoothTruncatedKernel actualEndpointCutoff 4 (u n) α s γ κ τ t z
  have hV:∀n,Measurable (V n):=fun n=>measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
    (actualEndpoint_truncated_measurable hα (M:=u n) (by unfold u;positivity) s γ κ τ t).measurable
  have hu:Tendsto u atTop atTop:=tendsto_atTop.mpr (fun b=>by filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hn;unfold u;linarith)
  apply measurable_of_tendsto_metrizable hV
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases hz:z=0
  · subst z;simpa [V] using (tendsto_const_nhds (x:=actualFractionalKernel α s γ κ τ t 0) (f:=atTop))
  · have HH:=actual_kernel_smooth_limit hα hα1 hs ht hz γ κ τ actualEndpointCutoff
      (actualEndpointCutoff_smooth.of_le (by simp)) actualEndpointCutoff_even
      (a:=1) (S:=4) (by norm_num) (by norm_num)
      (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))
    simpa only [V,if_neg hz,Function.comp_def] using HH.comp hu

/-- Genuine physical convolution kernel for a positive order δ<1 at
time zero. The phase parameter δ is allowed since at t=0 the symbol
does not involve that parameter; δ/2<δ gives the actual integrable
envelope from the already proved power kernel theorem. -/
theorem mainPaperSmoothing_kernel {δ:ℝ}(hδ:0<δ)(hδ1:δ<1)(γ κ τ:ℝ):
    ∃K:ℝ→ℂ,Measurable K ∧ Integrable K ∧
      ∀g:GlideSchwartz,∀x:ℝ,mainPaperWeight (-δ) (-γ) (-κ) (-τ) g x=∫y,K (x-y)*g y:=by
  let K:=actualFractionalKernel δ δ γ κ τ 0
  have hKm:Measurable K:=mainPaperKernel_measurable hδ hδ1 hδ γ κ τ (by norm_num)
  obtain ⟨E,hE,hPos,hAll⟩:=actualEndpoint_common_envelope_power hδ hδ1 (s:=δ) (by linarith) hδ1 γ κ τ
  have hKI:Integrable K:=hE.mono' hKm.aestronglyMeasurable (by
    filter_upwards [(volume:Measure ℝ).ae_ne (0:ℝ)] with z hz
    exact (hAll 0 (by norm_num) z hz).1)
  refine ⟨K,hKm,hKI,?_⟩
  intro g x
  rw [mainPaperWeight_zeroTime δ δ γ κ τ x g,actualEndpoint_convolution hδ hδ1 hδ (t:=0) (by norm_num) γ κ τ x g hE hPos (fun r hr=>(hAll 0 (by norm_num) r hr).2)]

theorem mainPaperSmoothing_point {K:ℝ→ℂ}(hK:Measurable K)(g f:GlideSchwartz)
    (H:∀x:ℝ,f x=∫y,K (x-y)*g y)(x:ℝ):
    ‖f x‖ₑ≤∫⁻ y,‖K (x-y)‖ₑ*‖g y‖ₑ:=by
  rw [H x]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  apply lintegral_congr
  intro y
  rw [eNorm_mul]

theorem mainPaperSmoothing_Young {K:ℝ→ℂ}(hK:Measurable K)(hKI:Integrable K)
    {g f:GlideSchwartz}(H:∀x:ℝ,f x=∫y,K (x-y)*g y){p:ℝ≥0∞}(hp:1≤p):
    eLpNorm f p volume≤ENNReal.ofReal (∫x,‖K x‖)*eLpNorm g p volume:=by
  let D:=fun x:ℝ=>‖K x‖ₑ
  let G:=fun y:ℝ=>‖g y‖ₑ
  have hD:Measurable D:=hK.eNorm
  have hG:Measurable G:=g.continuous.measurable.eNorm
  have hEq:(∫⁻ x,D x)=ENNReal.ofReal (∫x,‖K x‖):=(ofReal_integral_norm_eq_lintegral_eNorm hKI).symm
  by_cases hpTop:p=∞
  · subst p
    rw [eLpNorm_exponent_top f.continuous.aestronglyMeasurable,eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le))
    apply ae_of_all
    intro x
    refine (mainPaperSmoothing_point hK g f H x).trans ?_
    have hAE:∀ᵐ y∂volume,G y≤eLpNorm g ∞ volume:=by
      rw [eLpNorm_exponent_top g.continuous.aestronglyMeasurable,eLpNormEssSup_eq_essSup_eNorm]
      exact ENNReal.ae_le_essSup _
    refine (lintegral_mono_ae (hAE.mono (fun y hy=>mul_le_mul_of_nonneg_left hy (by positivity:0≤D (x-y))))).trans_eq ?_
    have hM:Measurable (fun y:ℝ=>D (x-y)):=hD.comp (measurable_const.sub measurable_id)
    rw [lintegral_mul_const _ hM,((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hD,hEq]
  · have hp0:p≠0:= (zero_lt_one.trans_le hp).ne'
    let b:=p.toReal
    have hb:1≤b:=by
      have HH:=ENNReal.toReal_mono hpTop hp
      simpa only [ENNReal.toReal_one] using HH
    have hb0:0<b:=zero_lt_one.trans_le hb
    have hpEq:ENNReal.ofReal b=p:=ENNReal.ofReal_toReal hpTop
    have hConv(x:ℝ):‖f x‖ₑ≤∫⁻ y,G (x-y)*D y:=by
      refine (mainPaperSmoothing_point hK g f H x).trans_eq ?_
      let V:=fun y:ℝ=>G (x-y)*D y
      have hV:Measurable V:=(hG.comp (measurable_const.sub measurable_id)).mul hD
      have H':(∫⁻ y,V (x-y))=∫⁻ y,V y:=((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hV
      have hVE:∀y,V (x-y)=D (x-y)*G y:=by intro y;unfold V;rw [sub_sub_cancel,mul_comm]
      simpa only [hVE,V] using H'
    have HB:(∫⁻ x,‖f x‖ₑ^b)≤(∫⁻ x,G x^b)*(∫⁻ y,D y)^b:=
      (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hConv x) hb0.le)).trans (shortEndpoint_Young_power hG hD hb)
    have HH:=ENNReal.rpow_le_rpow HB (by positivity:0≤1/b)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show b*(1/b)=1 by field_simp,ENNReal.rpow_one,hEq,mul_comm] at HH
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop f.continuous.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop g.continuous.aestronglyMeasurable]
    exact HH

theorem mainPaperSmoothing_small {δ:ℝ}(hδ:0<δ)(hδ1:δ<1)(γ κ τ:ℝ):
    ∃C>0,∀p:ℝ≥0∞,1≤p→∀g:GlideSchwartz,
      eLpNorm (mainPaperWeight (-δ) (-γ) (-κ) (-τ) g) p volume≤ENNReal.ofReal C*eLpNorm g p volume:=by
  obtain ⟨K,hK,hKI,hConv⟩:=mainPaperSmoothing_kernel hδ hδ1 γ κ τ
  let C:ℝ:=(∫x,‖K x‖)+1
  have hI:0≤∫x,‖K x‖:=integral_nonneg (fun _=>norm_nonneg _)
  refine ⟨C,by unfold C;linarith,?_⟩
  intro p hp g
  exact (mainPaperSmoothing_Young hK hKI (hConv g) hp).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) (by positivity))

end
end R532
