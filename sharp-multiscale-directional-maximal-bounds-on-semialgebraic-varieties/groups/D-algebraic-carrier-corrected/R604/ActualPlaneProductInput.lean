module
public import R604.ActualContinuousShiftLocal
public import R604.ActualScalarProductMeasure
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def actualPlaneProductInput {a b:ℕ}(T:ℝ)(g:Ambient b→ℂ)(x:Ambient (a+b)):ℂ:=
  if ‖(actualAmbientProduct a b x).1‖<T then g (actualAmbientProduct a b x).2 else 0

theorem actualPlaneProductInput_measurable {a b:ℕ}(T:ℝ){g:Ambient b→ℂ}(hg:Measurable g):
    Measurable (actualPlaneProductInput (a:=a) T g):=by
  unfold actualPlaneProductInput
  exact Measurable.ite (measurableSet_lt ((actualAmbientProduct a b).continuous.fst.measurable.norm) measurable_const)
    (hg.comp (actualAmbientProduct a b).continuous.snd.measurable) measurable_const

theorem actualPlaneProductInput_mass {a b:ℕ}(T:ℝ){g:Ambient b→ℂ}(hg:Measurable g):
    (∫⁻x,ENNReal.ofReal (‖actualPlaneProductInput (a:=a) T g x‖^2))=
      volume (ball (0:Ambient a) T)*(∫⁻y,ENNReal.ofReal (‖g y‖^2)):=by
  let F:Ambient a×Ambient b→ℝ≥0∞:=fun p=>if ‖p.1‖<T then ENNReal.ofReal (‖g p.2‖^2) else 0
  have hF:Measurable F:=Measurable.ite (measurableSet_lt measurable_fst.norm measurable_const)
    ((hg.comp measurable_snd).norm.pow_const 2).ennreal_ofReal measurable_const
  have H:∀x:Ambient (a+b),ENNReal.ofReal (‖actualPlaneProductInput T g x‖^2)=F (actualAmbientProduct a b x):=by
    intro x;unfold actualPlaneProductInput F;split <;> simp_all
  simp_rw [H]
  rw [(actualAmbientProduct_measure a b).lintegral_comp hF]
  change (∫⁻p,F p ∂(volume:Measure (Ambient a)).prod volume)=_
  rw [lintegral_prod _ hF.aemeasurable]
  have hInner:∀u:Ambient a,(∫⁻y:Ambient b,F (u,y))=(ball (0:Ambient a) T).indicator
      (fun _=>∫⁻y,ENNReal.ofReal (‖g y‖^2)) u:=by
    intro u
    have H: u∈ball (0:Ambient a) T↔‖u‖<T:=by simp [Metric.mem_ball,dist_zero_right]
    by_cases hu:‖u‖<T
    · rw [indicator_of_mem (H.mpr hu)]
      simp [F,hu]
    · rw [indicator_of_notMem (fun hh=>hu (H.mp hh))]
      simp [F,hu]
  simp_rw [hInner]
  rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ,mul_comm]

theorem actualPlaneProductInput_shift {a b:ℕ}(T r:ℝ)(g:Ambient b→ℂ)(x:Ambient (a+b))
    (u:Ambient a)(v:Ambient b)(t:ℝ)(hx:‖(actualAmbientProduct a b x).1‖<T-r)
    (hu:‖u‖<r):
    actualPlaneProductInput T g (x-concatAmbient u (t•v))=g ((actualAmbientProduct a b x).2-t•v):=by
  unfold actualPlaneProductInput
  rw [map_sub,actualAmbientProduct_concat]
  change (if ‖(actualAmbientProduct a b x).1-u‖<T then
    g ((actualAmbientProduct a b x).2-t•v) else 0)=_
  rw [if_pos]
  exact (norm_sub_le _ _).trans_lt (by linarith)

def actualPlaneLowerFactor (a:ℕ):ℝ≥0∞:=HL.unitVolume a/(2:ℝ≥0∞)^a

theorem actualPlaneLowerFactor_pos (a:ℕ):0<actualPlaneLowerFactor a:=
  ENNReal.div_pos (HL.unitVolume_pos a).ne' (ENNReal.pow_ne_top (by norm_num))

theorem actualPlaneLowerFactor_finite (a:ℕ):actualPlaneLowerFactor a≠⊤:=
  ENNReal.div_ne_top (HL.unitVolume_ne_top a) (by positivity)

theorem actual_planeProduct_ball_scale {a:ℕ}{r:ℝ}(hr:0<r):
    volume (ball (0:Ambient a) r)=HL.unitVolume a*(ENNReal.ofReal r)^a:=by
  have H:=Measure.addHaar_ball_mul_of_pos (volume:Measure (Ambient a)) (0:Ambient a) hr 1
  rw [mul_one,ambient_finrank,ENNReal.ofReal_pow hr.le] at H
  rw [H,HL.unitVolume,mul_comm]
end
end R604
