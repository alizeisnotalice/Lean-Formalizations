module
public import R532.CFJLZ36.LowpassKernel

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem lowpassAdj_bound {α s q:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hq:1≤q):
    ∃C>0,∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→∀g:ℝ→ℂ,Measurable g→
      eLpNorm (lowpassAdj α s T g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal q) volume:=by
  obtain ⟨E,hE,hEI,hEn,hEK⟩:=lowpassKernel_envelope hα hα1 hs
  let D:=fun x=>ENNReal.ofReal (E x)
  let C:ℝ:=1+∫x,E x
  have hC:0<C:=by dsimp[C];linarith [integral_nonneg (μ:=volume) (f:=E) hEn]
  have hq0:0<q:=zero_lt_one.trans_le hq
  refine ⟨C,hC,?_⟩
  intro T hT hTb g hg
  let G:=fun x=>‖g x‖ₑ
  have hD:Measurable D:=hE.ennreal_ofReal
  have hG:Measurable G:=hg.eNorm
  have hDE:(∫⁻y,D y)=ENNReal.ofReal (∫y,E y):=(ofReal_integral_eq_lintegral_ofReal hEI (ae_of_all _ hEn)).symm
  have hConv(x:ℝ):‖lowpassAdj α s T g x‖ₑ≤∫⁻y,G (x-y)*D y:=by
    unfold lowpassAdj
    have H:‖∫y,lowpassKernel α s (-T y) (x-y)*g y‖ₑ≤∫⁻y,D (x-y)*G y:=by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      apply lintegral_mono;intro y;dsimp only [D,G]
      rw [eNorm_mul,←ofReal_norm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hEK (-T y) (by rw [abs_neg];exact hTb y) (x-y))) _
    refine H.trans_eq ?_
    let V:=fun y=>G (x-y)*D y
    have hV:Measurable V:=(hG.comp (measurable_const.sub measurable_id)).mul hD
    have H':(∫⁻ y,V (x-y))=∫⁻ y,V y:=((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hV
    have hVE:∀y,V (x-y)=D (x-y)*G y:=by intro y;unfold V;rw [sub_sub_cancel,mul_comm]
    simpa only [hVE,V] using H'
  have HB:(∫⁻ x,‖lowpassAdj α s T g x‖ₑ^q)≤(∫⁻ x,G x^q)*(∫⁻ y,D y)^q:=
    (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hConv x) hq0.le)).trans (shortEndpoint_Young_power hG hD hq)
  have HH:=ENNReal.rpow_le_rpow HB (by positivity:0≤1/q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one,hDE,mul_comm] at HH
  have Hm:=lowpassAdj_measurable hα s hT hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity:ENNReal.ofReal q≠0) ENNReal.ofReal_ne_top Hm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity:ENNReal.ofReal q≠0) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
  exact HH.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp[C];linarith)) _)

end
end R532.CFJLZ36
