module

public import Gap.Geometry.CommonW18a
public import Gap.Core.Components.Density
public import Gap.Moving.MovingPrimitiveGradientBorel

@[expose] public noncomputable section

open Filter MeasureTheory Set Function YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonRetainedPrimitiveGradient (Q : CommonPhysicalSources hn p pair s ι) (t : ℝ) :=
  stressHeatPrimitiveGradient (weighted ρ) (Q.weight-commonOmittedWeight Q t) t (cutoffTime t)

set_option maxHeartbeats 1300000 in
/-- The actual retained weak charge has one joint Borel heat-primitive
gradient after choosing a single representative of the fixed common weight. -/
theorem common_retained_primitive_borel (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) (T : ℝ) :
    ∃ G : ℝ × Amb n → Amb n, Measurable G ∧
      ∀ t ∈ Ioc 0 T, ∀ x,G (t,x) = commonRetainedPrimitiveGradient Q t x := by
  obtain ⟨W,hW⟩ := Components.density_exists Q hs.le
  let χ (t : ℝ) (x : Amb n) := sharpHighMovingCutoff s t (Q.scale t) x
  have hv := Q.scale_joint_measurable hs.le
  have hχm : Measurable (uncurry χ) := by
    unfold χ sharpHighMovingCutoff sharpHighScalarCutoff
    let F (q : ℝ × Amb n) := Q.scale q.1 q.2
    have hF : Measurable F := hv
    have hZ : Measurable (fun q : ℝ × Amb n => s/q.1^18) :=
      measurable_const.div (measurable_fst.pow_const _)
    exact Measurable.ite (measurableSet_lt measurable_const hF)
      (Real.smoothTransition.continuous.measurable.comp ((hF.div hZ).log.div_const _)) measurable_const
  let f t (x : Amb n) := (1-χ t x)*W x
  have hfm : Measurable (uncurry f) := (measurable_const.sub hχm).mul (hW.meas.comp measurable_snd)
  have hfi (t : ℝ) (_ : t ∈ Ioc 0 T) : Integrable (f t) (weighted ρ) := by
    have hMap : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
    have hfM : Measurable (χ t) := by
      change Measurable (uncurry χ ∘ (fun x : Amb n => (t,x)))
      exact hχm.comp hMap
    have ha (x : Amb n) : χ t x ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
    apply hW.int.mono' ((measurable_const.sub hfM).mul hW.meas).aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖(1-χ t x)*W x‖ ≤ W x
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (ha x).2),Real.norm_of_nonneg (hW.pos x)]
    exact mul_le_of_le_one_left (hW.pos x) (sub_le_self _ (ha x).1)
  obtain ⟨G,hG,hGe⟩ := moving_stress_primitive_gradient_borel hn pair hfm hfi
  refine ⟨G,hG,fun t ht x => (hGe t ht x).trans ?_⟩
  apply stressHeatPrimitiveGradient_congr
  filter_upwards [hW.eq] with y hy
  change (1-χ t y)*W y = Q.weight y-Q.weight y*χ t y
  rw [hy]
  ring

end YauGap.Geometry
