module
public import R532.ActualCriticalLogMixture
public import R532.Gliding.MainSingularSmoothing
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- All-p genuine positive first-log smoothing. The exact inverse
symbol is an absolutely integrable mixture of triangular frequency
windows. This includes L¹ and L∞, not just the open range. -/
theorem actualCriticalLog_weighted_bound {γ:ℝ}(hγ:0≤γ):
    ∃C>0,∀p:ℝ≥0∞,1≤p→∀g:GlideSchwartz,
      eLpNorm (actualCriticalLogWeighted γ g) p volume≤ENNReal.ofReal C*eLpNorm g p volume:=by
  rcases hγ.eq_or_lt with h|h
  · subst γ
    refine ⟨1,zero_lt_one,?_⟩
    intro p hp g
    have he:actualCriticalLogWeighted 0 g=g:=by
      change mainPaperWeight 0 (-0) 0 0 g=g
      simpa only [neg_zero] using mainPaperWeight_zero g
    rw [he,ENNReal.ofReal_one,one_mul]
  · let K:=actualCriticalLogMixKernel γ
    let C:=1+(∫x,‖K x‖)
    have hKI:Integrable K:=actualCriticalLogMixKernel_integrable h
    have hI : 0≤∫x:ℝ,‖K x‖ := integral_nonneg (fun x=>norm_nonneg (K x))
    have hC:0<C:=by unfold C;linarith
    refine ⟨C,hC,?_⟩
    intro p hp g
    exact (mainPaperSmoothing_Young (actualCriticalLogMixKernel_measurable γ) hKI
      (actualCriticalLogMixKernel_convolution h g) hp).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) (by positivity))

theorem actualCriticalLog_strong_transfer {α s γ:ℝ}{p q:ℝ≥0∞}{U:Set ℝ}
    (hp:1≤p)(hγ:0≤γ)(H:mainPaperStrongBound α s 0 0 0 p q U):
    mainPaperStrongBound α s γ 0 0 p q U:=by
  obtain ⟨A,hA,hB⟩:=H
  obtain ⟨C,hC,hW⟩:=actualCriticalLog_weighted_bound hγ
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro g
  rw [←actualCriticalLogWeighted_maximal,ENNReal.ofReal_mul hA.le,mul_assoc]
  exact (hB (actualCriticalLogWeighted γ g)).trans (mul_le_mul_of_nonneg_left (hW p hp g) (by positivity))

theorem actualCriticalLog_weak_transfer {α s γ:ℝ}{p q:ℝ≥0∞}{U:Set ℝ}
    (hp:1≤p)(hγ:0≤γ)(H:actualMixedWeakBound α s 0 0 0 p q U):
    actualMixedWeakBound α s γ 0 0 p q U:=by
  obtain ⟨A,hA,hB⟩:=H
  obtain ⟨C,hC,hW⟩:=actualCriticalLog_weighted_bound hγ
  refine ⟨A*C,mul_pos hA hC,?_⟩
  intro g E hE hEU hEP hEF ell hell hAll
  rw [←actualCriticalLogWeighted_maximal] at hAll
  rw [ENNReal.ofReal_mul hA.le,mul_assoc]
  exact (hB (actualCriticalLogWeighted γ g) E hE hEU hEP hEF ell hell hAll).trans
    (mul_le_mul_of_nonneg_left (hW p hp g) (by positivity))

end
end R532
