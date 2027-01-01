module
public import Gap.Recovery.ActualPhaseP31AccumulatedFields

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer RankOne
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}
  (W:ActualP31CommonJet B f) (h:ℝ)

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
theorem actual_P31_rotated_current_prod_memLp {a:ℝ}(ha:0<a)
    (hProd:MemLp (fun z:Amb n×ℝ=>W.grad z.2 z.1) 2 ((round n).prod (logTime T)))
    (hh:0<h):
    MemLp (fun z:Amb n×ℝ=>P31rotatedCurrent W h z.2 z.1) 2 ((round n).prod ((logTime T).restrict (Ioi a))):=by
  let μ:=round n
  let ν:=(logTime T).restrict (Ioi a)
  let C x:=ρ x • A x
  have hC:Continuous C:=pair.1.continuous.smul pair.2.1.continuous
  let F(z:Amb n×ℝ):=P31rotatedCurrent W h z.2 z.1
  let G(z:Amb n×ℝ):=C z.1 (W.grad z.2 z.1)
  let _ : IsFiniteMeasure ν:=actual_P31_late_logtime_finite B.hT ha
  have hM:Measurable F:=(actual_P31_rotated_fields_measurable W h).2.2.2.1.comp measurable_swap
  have hGL:MemLp (fun z:Amb n×ℝ=>W.grad z.2 z.1) 2 (μ.prod ν):=
    hProd.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  obtain ⟨C₀,hC₀⟩:=norm_ae_bounded_round (round_support n) hC.continuousOn
  have hGm:Measurable G:=(continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hC.measurable.comp measurable_fst).prodMk (W.measurable_grad.comp measurable_swap))
  have hGL':MemLp G 2 (μ.prod ν):=by
    refine ((hGL.norm.const_smul C₀).mono' hGm.aestronglyMeasurable ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hC₀] with z hz
    change ‖C z.1 (W.grad z.2 z.1)‖≤C₀*‖W.grad z.2 z.1‖
    exact ((C z.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  change MemLp F 2 (μ.prod ν)
  refine P31_prod_memLp_of_slice (μ:=μ) (ν:=ν) (F:=F) (G:=G) hM.aestronglyMeasurable hGL' ?_
  filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht
  change MemLp (P31rotatedCurrent W h t) 2 μ∧
    (∫x,‖P31rotatedCurrent W h t x‖^2∂μ)≤∫x,‖C x (W.grad t x)‖^2∂μ
  exact actual_P31_current_slice_L2 W h ht hh
end YauGap.Recovery
