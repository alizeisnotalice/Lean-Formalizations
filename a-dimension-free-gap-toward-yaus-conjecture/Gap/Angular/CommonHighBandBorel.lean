module

public import Gap.Angular.ActualCommonMovingDualBandApprox

open MeasureTheory Set
open scoped ContDiff Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem movingDualBandCutoff_norm_le (s : ℝ) (v : Amb n → ℝ) (j : ℤ) (x : Amb n) :
    ‖movingDualBandCutoff s v j x‖ ≤ 1 := by
  let a := (Real.log (v x)-Real.log s)/Real.log 2
  change ‖movingDualBandBump j a‖ ≤ 1
  rw [Real.norm_of_nonneg (movingDualBandBump_bounds j a).1]
  exact (movingDualBandBump_bounds j a).2

theorem movingBandCutoff_measurable {X : Type*} [MeasurableSpace X] {u : X → ℝ}
    (hu : Measurable u) (s : ℝ) (j : ℤ) :
    Measurable (fun q : X ↦ movingDualBandBump j ((Real.log (u q)-Real.log s)/Real.log 2)) :=
  (movingDualBandBump_smooth j).continuous.measurable.comp
    (((Real.measurable_log.comp hu).sub_const (Real.log s)).div_const (Real.log 2))

theorem commonHighBandCutoff_borel {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) (j : ℤ) :
    Measurable (fun q : ℝ × Amb n ↦ movingDualBandCutoff s (Q.scale (Real.exp q.1)) j q.2) := by
  let e (q : ℝ × Amb n) := (Real.exp q.1,q.2)
  have he : Measurable e := (Real.measurable_exp.comp measurable_fst).prodMk measurable_snd
  have hv : Measurable (Function.uncurry Q.scale ∘ e) := (Q.scale_joint_measurable hs.le).comp he
  apply movingBandCutoff_measurable hv s j

theorem commonHighBandTime_measurable (T : ℝ) (j : ℤ) :
    MeasurableSet {r : ℝ | Real.exp r ≤ T ∧
      (2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)*(Real.exp r)^48 ≤ 1} := by
  have hz : Measurable (fun r : ℝ ↦ (Real.exp r)^48) := Real.measurable_exp.pow_const (48:ℕ)
  exact (measurableSet_le Real.measurable_exp (measurable_const (a := T))).inter
    (measurableSet_le (hz.const_mul ((2:ℝ)^(j+3)*Real.exp 1920000*(2^52:ℝ)))
      (measurable_const (a := (1:ℝ))))

end YauGap.Geometry
