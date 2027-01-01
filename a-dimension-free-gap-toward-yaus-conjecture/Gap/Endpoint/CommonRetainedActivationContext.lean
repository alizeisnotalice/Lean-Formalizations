module

public import Gap.Endpoint.CommonRetainedBandTrim
public import Gap.Endpoint.ActualCommonOverlap
public import Gap.Endpoint.CommonSpatialJets

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {L : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

/-- The five physical coordinate fields of the paper's common activation.
No replacement of the signed base obstacle or the moving scale is made. -/
def CommonOrderObstacleFamily.retainedContext
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ)
    (M : Lp ℝ 2 (weighted ρ))
    (X : CommonPhysicalSources hn p pair s (ℕ × (ℕ × Bool))) (t : ℝ) (x : Amb n) :
    Fin 5 → ℝ :=
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  ![a x / amplitudeLevel i,
    positiveObstacleMarker hn p pair hs (coefficientOrderParameters L j).ε_pos
      (coefficientOrderParameters L j).θ (O.up j i) x,
    weightedH2Value p (O.up j i) x,
    M x / amplitudeLevel i,
    X.scale t x / s]

theorem CommonOrderObstacleFamily.retainedContext_measurable
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ)
    (M : Lp ℝ 2 (weighted ρ))
    (X : CommonPhysicalSources hn p pair s (ℕ × (ℕ × Bool))) :
    Measurable (Function.uncurry (O.retainedContext j i M X)) := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  apply Measurable.of_eval
  intro k
  fin_cases k
  · exact (ha.continuous.measurable.comp measurable_snd).div_const _
  · exact (Lp.stronglyMeasurable (positiveObstacleMarker hn p pair hs
      (coefficientOrderParameters L j).ε_pos (coefficientOrderParameters L j).θ (O.up j i))).measurable.comp measurable_snd
  · exact (Lp.stronglyMeasurable (weightedH2Value p (O.up j i))).measurable.comp measurable_snd
  · exact ((Lp.stronglyMeasurable M).measurable.comp measurable_snd).div_const _
  · exact (X.scale_joint_measurable hs.le).div_const _

/-- The literal marker set, restricted to the sphere supporting the actual
weighted law; this intersection does not remove any mass. -/
def CommonOrderObstacleFamily.retainedMarker
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ)
    (M : Lp ℝ 2 (weighted ρ)) (K : ℝ) : Set (Amb n) :=
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  {x | a x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i) ∧
      1/2 ≤ positiveObstacleMarker hn p pair hs (coefficientOrderParameters L j).ε_pos
        (coefficientOrderParameters L j).θ (O.up j i) x ∧
      1/2 ≤ weightedH2Value p (O.up j i) x ∧ M x ≤ K*amplitudeLevel i}

theorem CommonOrderObstacleFamily.retainedMarker_sphere_mass
    (O : CommonOrderObstacleFamily hn p pair hs ha L) (j i : ℕ)
    (M : Lp ℝ 2 (weighted ρ)) (K : ℝ) :
    weighted ρ (O.retainedMarker j i M K ∩ {x | ‖x‖=Real.sqrt n}) =
      weighted ρ (O.retainedMarker j i M K) := by
  apply measure_congr
  filter_upwards [pair.2.2.1.2.1] with x hx
  exact ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩

end YauGap.Endpoint
