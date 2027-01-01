module
public import R604.ActualPlaneProductInput
@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped Classical ENNReal
noncomputable section
theorem actualPlaneProductInput_mass_power {a b:ℕ}(T:ℝ){g:Ambient b→ℂ}(hg:Measurable g){p:ℝ}(hp:0<p):
    (∫⁻x,ENNReal.ofReal (‖actualPlaneProductInput (a:=a) T g x‖^p))=
      volume (ball (0:Ambient a) T)*(∫⁻y,ENNReal.ofReal (‖g y‖^p)):=by
  let F:Ambient a×Ambient b→ℝ≥0∞:=fun q=>if ‖q.1‖<T then ENNReal.ofReal (‖g q.2‖^p) else 0
  have hF:Measurable F:=Measurable.ite (measurableSet_lt measurable_fst.norm measurable_const)
    ((hg.comp measurable_snd).norm.pow_const p).ennreal_ofReal measurable_const
  have H:∀x:Ambient (a+b),ENNReal.ofReal (‖actualPlaneProductInput T g x‖^p)=F (actualAmbientProduct a b x):=by
    intro x;unfold actualPlaneProductInput F;split <;> simp_all [Real.zero_rpow hp.ne']
  simp_rw [H]
  rw [(actualAmbientProduct_measure a b).lintegral_comp hF]
  change (∫⁻p,F p ∂(volume:Measure (Ambient a)).prod volume)=_
  rw [lintegral_prod _ hF.aemeasurable]
  have hInner:∀u:Ambient a,(∫⁻y:Ambient b,F (u,y))=(ball (0:Ambient a) T).indicator
      (fun _=>∫⁻y,ENNReal.ofReal (‖g y‖^p)) u:=by
    intro u
    have H: u∈ball (0:Ambient a) T↔‖u‖<T:=by simp [Metric.mem_ball,dist_zero_right]
    by_cases hu:‖u‖<T
    · rw [indicator_of_mem (H.mpr hu)]
      simp [F,hu]
    · rw [indicator_of_notMem (fun hh=>hu (H.mp hh))]
      simp [F,hu]
  simp_rw [hInner]
  rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ,mul_comm]

theorem actualPlaneProductInput_bounded {a b:ℕ}(T:ℝ){g:Ambient b→ℂ}(hG:∀x,‖g x‖≤1):
    ∀x:Ambient (a+b),‖actualPlaneProductInput T g x‖≤1:=by
  intro x;unfold actualPlaneProductInput;split
  · exact hG _
  · simp
theorem actualPlaneProductInput_product_mass {a b:ℕ}(L:ℝ){E:Set (Ambient b)}(hE:MeasurableSet E):
    volume ((actualAmbientProduct a b) ⁻¹' (ball (0:Ambient a) L×ˢE))=
      volume (ball (0:Ambient a) L)*volume E:=by
  rw [←Measure.map_apply (actualAmbientProduct a b).continuous.measurable (measurableSet_ball.prod hE),
    (actualAmbientProduct_measure a b).map_eq]
  exact Measure.prod_prod _ _
end
end R604
