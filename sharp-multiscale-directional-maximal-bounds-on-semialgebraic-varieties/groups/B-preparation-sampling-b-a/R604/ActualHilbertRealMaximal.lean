module
public import R604.ActualHilbertRealStrong
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace R604
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform NNReal Topology
noncomputable section

theorem realHilbertAt_measurable (a:ℝ) (f:ℝ→ℂ) (hf:Measurable f):
    Measurable (realHilbertAt a f):=by
  have hm:Measurable (fun p:ℝ×ℝ=>sharpHilbertKernel a (p.1-p.2)*f p.2):=
    ((sharpHilbertKernel_measurable a).comp (measurable_fst.sub measurable_snd)).mul (hf.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem sharpHilbertKernel_norm_antitone {a b:ℝ} (hab:a≤b) (t:ℝ):
    ‖sharpHilbertKernel b t‖≤‖sharpHilbertKernel a t‖:=by
  by_cases h:b < |t|
  · simp only [sharpHilbertKernel,if_pos h,if_pos (lt_of_le_of_lt hab h),le_rfl]
  · simp only [sharpHilbertKernel,if_neg h,norm_zero]
    exact norm_nonneg _

theorem realHilbertAt_continuousAt (f:ℝ→ℂ) (hf:MemLp f 2) (x:ℝ) {a:ℝ} (ha:0<a):
    ContinuousAt (fun a=>realHilbertAt a f x) a:=by
  let F:=fun r y=>sharpHilbertKernel r (x-y)*f y
  have hi:Integrable (F (a/2)) := (sharpHilbertShift_memLp (by positivity:0<a/2) x).integrable_mul hf
  apply continuousAt_of_dominated (F:=F) (bound:=fun y=>‖F (a/2) y‖)
  · exact Filter.Eventually.of_forall fun r=>((sharpHilbertKernel_measurable r).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show a/2<a by linarith)] with r hr
    exact Filter.Eventually.of_forall fun y=>by
      unfold F
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (sharpHilbertKernel_norm_antitone (le_of_lt hr) _) (norm_nonneg _)
  · exact hi.norm
  · filter_upwards [(volume:Measure ℝ).ae_ne (x-a),(volume:Measure ℝ).ae_ne (x+a)] with y h1 h2
    have hy:|x-y|≠a:=by
      intro H
      rcases abs_cases (x-y) with ⟨hh,hp⟩|⟨hh,hp⟩
      · rw [hh] at H
        apply h1
        linarith
      · rw [hh] at H
        apply h2
        linarith
    rcases lt_or_gt_of_ne hy with hlt|hgt
    · apply (show ContinuousAt (fun _:ℝ=>(0:ℂ)) a from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hlt] with r hr
      have hr':¬r < |x-y|:=by exact not_lt_of_gt hr
      simp [F,sharpHilbertKernel,hr']
    · apply (show ContinuousAt (fun _:ℝ=>(((Real.pi*(x-y))⁻¹:ℝ):ℂ)*f y) a from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hgt] with r hr
      simp [F,sharpHilbertKernel,(show r < |x-y| from hr)]

theorem realHilbertMax_eq_rat (f:ℝ→ℂ) (hf:MemLp f 2) (x:ℝ):
    realHilbertMax f x=⨆q:ℚ,⨆(_:0<q),ENNReal.ofReal ‖realHilbertAt (q:ℝ) f x‖:=by
  unfold realHilbertMax
  apply le_antisymm
  · refine iSup_le fun a=>iSup_le fun ha=>?_
    apply le_of_forall_lt
    intro c hc
    have hC:ContinuousAt (fun r:ℝ=>ENNReal.ofReal ‖realHilbertAt r f x‖) a:=
      ENNReal.continuous_ofReal.continuousAt.comp (realHilbertAt_continuousAt f hf x ha).norm
    have hev:=hC.eventually (Ioi_mem_nhds hc)
    obtain ⟨δ,hδ,hS⟩:=Metric.eventually_nhds_iff_ball.mp hev
    obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (show a<a+δ by linarith)
    have hqp:0<q:=by exact_mod_cast (ha.trans hq)
    have hB:(q:ℝ)∈ball a δ:=by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]
      linarith
    exact (hS _ hB).trans_le (le_iSup_of_le q (le_iSup_of_le hqp le_rfl))
  · refine iSup_le fun q=>iSup_le fun hq=>?_
    exact le_iSup_of_le (q:ℝ) (le_iSup_of_le (show 0<(q:ℝ) by exact_mod_cast hq) le_rfl)

theorem realHilbertMax_measurable (f:ℝ→ℂ) (hf:MemLp f 2):
    Measurable (realHilbertMax f) := by
  let g:=hf.aestronglyMeasurable.mk f
  have hG:f =ᵐ[volume] g:=hf.aestronglyMeasurable.ae_eq_mk
  have hg:Measurable g:=hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg2:MemLp g 2:=(memLp_congr_ae hG).mp hf
  rw [realHilbertMax_ae_congr hG]
  have he:realHilbertMax g=fun x=>⨆q:ℚ,⨆(_:0<q),ENNReal.ofReal ‖realHilbertAt (q:ℝ) g x‖:=funext (realHilbertMax_eq_rat g hg2)
  rw [he]
  exact Measurable.iSup fun q=>Measurable.iSup fun _=>(realHilbertAt_measurable (q:ℝ) g hg).norm.ennreal_ofReal

theorem lineL2_lintegral_square (f:LineL2):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=(eLpNorm f 2 volume)^2:=by
  have H:=eLpNorm_nnreal_pow_eq_lintegral (p:=(2:ℝ≥0)) (by norm_num) (Lp.aestronglyMeasurable f)
  rw [show ((2:ℝ≥0):ℝ)=2 by norm_num,ENNReal.rpow_two] at H
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  simpa only [←ofReal_norm,ENNReal.coe_ofNat,ENNReal.rpow_two] using H.symm

theorem hilbertL2_lintegral_square (f:LineL2):
    (∫⁻x,ENNReal.ofReal (‖hilbertL2 f x‖^2) ∂volume)=(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
  rw [lineL2_lintegral_square,lineL2_lintegral_square]
  have hA:(eLpNorm (hilbertL2 f) 2 volume)=ENNReal.ofReal ‖hilbertL2 f‖:=by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp (hilbertL2 f)).eLpNorm_ne_top]
  have hB:(eLpNorm f 2 volume)=ENNReal.ofReal ‖f‖:=by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top]
  rw [hA,hB,hilbertL2_norm]

theorem ennreal_add_sq_le (a b:ℝ≥0∞):(a+b)^2≤2*(a^2+b^2):=by
  by_cases ha:a=⊤
  · subst a;simp
  by_cases hb:b=⊤
  · subst b;simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  exact add_sq_le

theorem realHilbertMax_L2_normBound (f:LineL2):
    (∫⁻x,(realHilbertMax f x)^2 ∂volume)≤24576*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
  obtain ⟨g,h,hg,hh,hG,hH,hD⟩:=realHilbertMax_domination f
  let M:=realCenteredHL (fun y=>ENNReal.ofReal ‖g y‖)
  let H:=realCenteredHL (fun y=>ENNReal.ofReal ‖h y‖)
  have hSqG:(∫⁻y,ENNReal.ofReal (‖g y‖^2))=(∫⁻y,ENNReal.ofReal (‖f y‖^2)):=by
    apply lintegral_congr_ae
    filter_upwards [hG] with y hy
    rw [hy]
  have hSqH:(∫⁻y,ENNReal.ofReal (‖h y‖^2))=(∫⁻y,ENNReal.ofReal (‖f y‖^2)):=by
    rw [←hilbertL2_lintegral_square f]
    apply lintegral_congr_ae
    filter_upwards [hH] with y hy
    rw [hy]
  have hFin:(∫⁻y,ENNReal.ofReal (‖f y‖^2))≠⊤:=by
    rw [lineL2_lintegral_square]
    exact ENNReal.pow_ne_top (Lp.memLp f).eLpNorm_ne_top
  have hm:=realCenteredHL_strong_two _ hg.norm (fun _=>norm_nonneg _) (hSqG.symm ▸ hFin)
  have hH':=(realCenteredHL_strong_two _ hh.norm (fun _=>norm_nonneg _) (hSqH.symm ▸ hFin))
  change (∫⁻x,(M x)^2)≤_ at hm
  change (∫⁻x,(H x)^2)≤_ at hH'
  apply (lintegral_mono (g:=fun x=>512*((M x)^2+(H x)^2)) ?_).trans
  · have hM:Measurable (fun x=>(M x)^2):=(realCenteredHL_measurable _).pow_const 2
    have hHH:Measurable (fun x=>(H x)^2):=(realCenteredHL_measurable _).pow_const 2
    have hMH:Measurable (fun x=>(M x)^2+(H x)^2):=hM.add hHH
    rw [lintegral_const_mul _ hMH,lintegral_add_left hM]
    apply (mul_le_mul' le_rfl (add_le_add hm hH')).trans_eq
    rw [hSqG,hSqH,←add_mul,←mul_assoc]
    norm_num
  · intro x
    have Hx:=pow_le_pow_left' (hD x) 2
    change (realHilbertMax f x)^2≤(16*(M x+H x))^2 at Hx
    rw [mul_pow] at Hx
    exact Hx.trans (by calc _≤(16:ℝ≥0∞)^2*(2*((M x)^2+(H x)^2)):=mul_le_mul' le_rfl (ennreal_add_sq_le _ _)
                            _=_:=by rw [←mul_assoc];norm_num)

theorem realHilbertMax_strong_two (f:ℝ→ℂ) (hf:MemLp f 2):
    Measurable (realHilbertMax f) ∧
    (∫⁻x,(realHilbertMax f x)^2 ∂volume)≤24576*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume) := by
  have h:=realHilbertMax_L2_normBound (hf.toLp f)
  rw [realHilbertMax_ae_congr hf.coeFn_toLp] at h
  have hi:(∫⁻x,ENNReal.ofReal (‖hf.toLp f x‖^2))=(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    apply lintegral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [hi] at h
  exact ⟨realHilbertMax_measurable f hf,h⟩

end
end R604
