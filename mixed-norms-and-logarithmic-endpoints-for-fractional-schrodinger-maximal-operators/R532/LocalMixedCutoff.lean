module
public import R532.ZeroTTSobolevLiteral

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

/-- The same honest compact cutoff in the spatial variable, not an
indicator of the physical interval which would destroy smoothness. -/
def localMixedNear (R:ℝ)(hR:0<R)(f:GlideSchwartz):GlideSchwartz:=adjointCutTest R hR f

def localMixedFar (R:ℝ)(hR:0<R)(f:GlideSchwartz):GlideSchwartz:=f-localMixedNear R hR f

theorem localMixedNear_apply {R:ℝ}(hR:0<R)(f:GlideSchwartz)(x:ℝ):
    localMixedNear R hR f x=glideCutoffFn R x*f x:=rfl

theorem localMixedFar_apply {R:ℝ}(hR:0<R)(f:GlideSchwartz)(x:ℝ):
    localMixedFar R hR f x=((1-glideCutoffFn R x):ℂ)*f x:=by
  unfold localMixedFar
  rw [sub_apply,localMixedNear_apply]
  ring

theorem localMixedFar_zero {R:ℝ}(hR:0<R)(f:GlideSchwartz){x:ℝ}(hx:|x|≤R):
    localMixedFar R hR f x=0:=by
  have H:|x/R|≤1:=by rw [abs_div,abs_of_pos hR,div_le_one hR];exact hx
  simp [localMixedFar_apply,glideCutoffFn,glideCutoff_one H]

theorem localMixedNear_support {R:ℝ}(hR:0<R)(f:GlideSchwartz):
    Function.support (localMixedNear R hR f:ℝ→ℂ)⊆Icc (-2*R) (2*R):=by
  intro x hx
  apply glideCutoffFn_support hR
  intro H
  exact hx (by rw [localMixedNear_apply,H,zero_mul])

theorem localMixed_split {R:ℝ}(hR:0<R)(f:GlideSchwartz):
    localMixedNear R hR f+localMixedFar R hR f=f:=by unfold localMixedFar;abel

theorem localMixedNear_norm {R:ℝ}(hR:0<R)(f:GlideSchwartz)(p:ℝ≥0∞):
    eLpNorm (localMixedNear R hR f) p volume≤eLpNorm f p volume:=by
  apply eLpNorm_mono (localMixedNear R hR f).continuous.aestronglyMeasurable
  intro x
  rw [localMixedNear_apply,norm_mul]
  exact (mul_le_mul_of_nonneg_right (adjointCut_norm R x) (norm_nonneg _)).trans_eq (one_mul _)

theorem localMixedFar_norm {R:ℝ}(hR:0<R)(f:GlideSchwartz)(p:ℝ≥0∞):
    eLpNorm (localMixedFar R hR f) p volume≤eLpNorm f p volume:=by
  apply eLpNorm_mono (localMixedFar R hR f).continuous.aestronglyMeasurable
  intro x
  rw [localMixedFar_apply,norm_mul]
  have h:‖(1-glideCutoffFn R x:ℂ)‖≤1:=by
    unfold glideCutoffFn
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (glideCutoff_bounds _).2)]
    linarith [(glideCutoff_bounds (x/R)).1]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (one_mul _)

theorem localMixedNear_restricted_norm {R:ℝ}(hR:0<R)(f:GlideSchwartz)(p r:ℝ≥0∞)(hrp:r≤p):
    eLpNorm (localMixedNear R hR f) r volume≤
      eLpNorm f p volume*(volume (Icc (-2*R) (2*R)))^(1/r.toReal-1/p.toReal):=by
  let E:=Icc (-2*R) (2*R)
  let g:=localMixedNear R hR f
  have hInd:E.indicator (g:ℝ→ℂ)=g:=by
    funext x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact (not_ne_iff.mp (fun hn=>hx (localMixedNear_support hR f hn))).symm
  have hG:eLpNorm g r volume=eLpNorm g r (volume.restrict E):=by
    rw [←eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,hInd]
  have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=volume.restrict E) (f:=(g:ℝ→ℂ)) hrp g.continuous.aestronglyMeasurable
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  rw [hG]
  refine H.trans ?_
  exact mul_le_mul_left ((eLpNorm_restrict_le g p volume E).trans (localMixedNear_norm hR f p)) _

theorem localMixed_far_gap {R x y:ℝ}(hR:0<R)(hx:|x|+1≤R)(f:GlideSchwartz)
    (hy:localMixedFar R hR f y≠0):1 ≤ |x-y|:=by
  have H:R < |y|:=lt_of_not_ge (fun h=>hy (localMixedFar_zero hR f h))
  have H':|y|≤|x-y|+|x|:=by
    have I:=abs_add_le (y-x) x
    rw [show y-x+x=y by ring,abs_sub_comm] at I
    exact I
  linarith

end
end R532
