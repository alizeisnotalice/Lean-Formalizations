module
public import R604.HelperMixedSliceBudget
public import R604.ActualHilbertFubini
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem helper_realHilbertAt_add_mixed {f g:ℝ→ℂ}(hf:Integrable f)(hg:MemLp g 2)(x:ℝ){a:ℝ}(ha:0<a):
    realHilbertAt a (f+g) x=realHilbertAt a f x+realHilbertAt a g x:=by
  unfold realHilbertAt
  simp_rw [Pi.add_apply,mul_add]
  simpa only [Pi.mul_apply,Pi.add_apply] using integral_add (sharpHilbert_integrand ha hf x) ((sharpHilbertShift_memLp ha x).integrable_mul hg)

theorem helper_realHilbertMax_add_mixed {f g:ℝ→ℂ}(hf:Integrable f)(hg:MemLp g 2)(x:ℝ):
    realHilbertMax (f+g) x≤realHilbertMax f x+realHilbertMax g x:=by
  unfold realHilbertMax
  refine iSup_le fun a=>iSup_le fun ha=>?_
  rw [helper_realHilbertAt_add_mixed hf hg x ha]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_iSup_of_le a (le_iSup_of_le ha le_rfl)) (le_iSup_of_le a (le_iSup_of_le ha le_rfl))

theorem helper_realHilbertAt_mixed_continuous {f g:ℝ→ℂ}(hf:Integrable f)(hg:MemLp g 2)(x:ℝ){a:ℝ}(ha:0<a):
    ContinuousAt (fun r=>realHilbertAt r (f+g) x) a:=by
  apply ((realHilbertAt_continuousAt_L1 f hf x ha).add (realHilbertAt_continuousAt g hg x ha)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with r hr
  exact helper_realHilbertAt_add_mixed hf hg x hr

theorem helper_realHilbertMax_mixed_rat {f g:ℝ→ℂ}(hf:Integrable f)(hg:MemLp g 2)(x:ℝ):
    realHilbertMax (f+g) x=⨆q:ℚ,⨆(_:0<q),ENNReal.ofReal ‖realHilbertAt (q:ℝ) (f+g) x‖:=by
  unfold realHilbertMax
  apply le_antisymm
  · refine iSup_le fun a=>iSup_le fun ha=>?_
    apply le_of_forall_lt
    intro c hc
    have hC:ContinuousAt (fun r:ℝ=>ENNReal.ofReal ‖realHilbertAt r (f+g) x‖) a:=
      ENNReal.continuous_ofReal.continuousAt.comp (helper_realHilbertAt_mixed_continuous hf hg x ha).norm
    obtain ⟨δ,hδ,hS⟩:=Metric.eventually_nhds_iff_ball.mp (hC.eventually (Ioi_mem_nhds hc))
    obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (show a<a+δ by linarith)
    have hqp:0<q:=Rat.cast_pos.mp (ha.trans hq)
    have hB:(q:ℝ)∈ball a δ:=by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hq)]
      linarith
    exact (hS _ hB).trans_le (le_iSup_of_le q (le_iSup_of_le hqp le_rfl))
  · refine iSup_le fun q=>iSup_le fun hq=>?_
    exact le_iSup_of_le (q:ℝ) (le_iSup_of_le (Rat.cast_pos.mpr hq) le_rfl)

end
end R604
