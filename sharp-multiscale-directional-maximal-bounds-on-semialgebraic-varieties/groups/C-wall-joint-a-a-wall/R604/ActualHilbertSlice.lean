module
public import R604.ActualHilbertWeakAll
public import R604.ActualLineAE

@[expose] public section
namespace R604
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform NNReal Topology
noncomputable section

theorem realHilbertAt_continuousAt_L1 (f:ℝ→ℂ) (hf:Integrable f) (x:ℝ) {a:ℝ} (ha:0<a):
    ContinuousAt (fun a=>realHilbertAt a f x) a:=by
  let F:=fun r y=>sharpHilbertKernel r (x-y)*f y
  have hi:Integrable (F (a/2)) := sharpHilbert_integrand (by positivity:0<a/2) hf x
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

theorem realHilbertMax_eq_rat_L1 (f:ℝ→ℂ) (hf:Integrable f) (x:ℝ):
    realHilbertMax f x=⨆q:ℚ,⨆(_:0<q),ENNReal.ofReal ‖realHilbertAt (q:ℝ) f x‖:=by
  unfold realHilbertMax
  apply le_antisymm
  · refine iSup_le fun a=>iSup_le fun ha=>?_
    apply le_of_forall_lt
    intro c hc
    have hC:ContinuousAt (fun r:ℝ=>ENNReal.ofReal ‖realHilbertAt r f x‖) a:=
      ENNReal.continuous_ofReal.continuousAt.comp (realHilbertAt_continuousAt_L1 f hf x ha).norm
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


def slicedHilbert {Y:Type*} [MeasurableSpace Y] (f:ℝ×Y→ℂ) (p:ℝ×Y):ℝ≥0∞:=
  ⨆q:ℚ,⨆ (_:0<q),ENNReal.ofReal ‖realHilbertAt (q:ℝ) (fun t=>f (t,p.2)) p.1‖

theorem slicedHilbert_measurable {Y:Type*} [MeasurableSpace Y] (f:ℝ×Y→ℂ) (hf:Measurable f):
    Measurable (slicedHilbert f):=by
  unfold slicedHilbert
  apply Measurable.iSup
  intro q
  apply Measurable.iSup
  intro hq
  have hm:Measurable (fun s:(ℝ×Y)×ℝ=>sharpHilbertKernel (q:ℝ) (s.1.1-s.2)*f (s.2,s.1.2)):=
    ((sharpHilbertKernel_measurable (q:ℝ)).comp (measurable_fst.fst.sub measurable_snd)).mul
      (hf.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.norm.ennreal_ofReal

theorem lineHilbertAt_slice (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (p:ℝ×(Fin n→ℝ)) (a:ℝ):
    lineHilbertTruncation u a f (directionSliceEquiv n u p)=
      realHilbertAt a (fun t=>f (directionSliceEquiv n u (t,p.2))) p.1:=by
  unfold lineHilbertTruncation realHilbertAt
  let S:Set ℝ:={t|a < |t|}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const continuous_abs.measurable
  rw [←integral_indicator hS]
  have he: (∫ y,sharpHilbertKernel a (p.1-y)*f (directionSliceEquiv n u (y,p.2)))=
      ∫t,sharpHilbertKernel a t*f (directionSliceEquiv n u (p.1-t,p.2)):=by
    have hP:MeasurePreserving (fun t:ℝ=>p.1-t) volume volume:=volume.measurePreserving_sub_left p.1
    rw [←hP.integral_comp (MeasurableEquiv.subLeft p.1).measurableEmbedding]
    simp only [sub_sub_cancel,Function.comp_apply]
  rw [he]
  apply integral_congr_ae
  filter_upwards [] with t
  have hShift:=directionSliceEquiv_shift n hu p.1 t p.2
  rw [hShift]
  by_cases ht:t∈S
  · rw [indicator_of_mem ht]
    change a < |t| at ht
    rw [sharpHilbertKernel,if_pos ht,Complex.real_smul]
  · rw [indicator_of_notMem ht]
    change ¬a < |t| at ht
    rw [sharpHilbertKernel,if_neg ht,zero_mul]

theorem lineHilbertMax_slice_eq (n:ℕ) {u:Ambient (n+1)} (hu:‖u‖=1)
    (f:Ambient (n+1)→ℂ) (p:ℝ×(Fin n→ℝ)):
    lineHilbertMaximal {u} f (directionSliceEquiv n u p)=
      realHilbertMax (fun t=>f (directionSliceEquiv n u (t,p.2))) p.1:=by
  unfold lineHilbertMaximal realHilbertMax
  simp only [Finset.mem_singleton,iSup_iSup_eq_left,lineHilbertAt_slice n hu]

end
end R604
