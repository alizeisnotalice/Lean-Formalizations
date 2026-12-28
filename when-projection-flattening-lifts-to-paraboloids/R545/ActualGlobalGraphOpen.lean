module
public import R545.ActualParaboloidANC
public import R545.ActualProjectionFailure

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- The actual closed-ball even-integer estimates imply the literal
real-moment open-ball flattening property. No new assumption on a
boundary sphere or radius is needed. -/
theorem actual_even_flattening_open {d:ℕ}(σ:Measure (EVec d))[IsProbabilityMeasure σ]
    (h:actualEvenFlattening σ):actualOpenFlattening σ:=by
  intro ε hε
  obtain ⟨p,hp,hEven,C,hC,H⟩:=h ε hε
  refine ⟨p,by exact_mod_cast (show 1 ≤ p by omega),C,hC,fun R hR=>?_⟩
  have hI:=actual_realMoment_integrable σ (p:=(p:ℝ)) (by positivity) 0 R
  calc
    _≤∫ξ in closedBall 0 R,‖fourierMeasure σ ξ‖^(p:ℝ):=
      setIntegral_mono_set hI (Eventually.of_forall fun ξ=>Real.rpow_nonneg (norm_nonneg _) _) (Eventually.of_forall fun _ hx=>ball_subset_closedBall hx)
    _=ballFourierMoment σ p R:=by unfold ballFourierMoment;simp only[Real.rpow_natCast]
    _ ≤ _:=H R hR

theorem actual_global_finite_type_graph_open {d k:ℕ}(hd:0 < d)(hk:2 ≤ k)
    (μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1 ≤ c)(hr₀:0 < r₀)(φ:ℝ → ℝ)(hφ:ancModulus φ)(hANC:supportedEuclideanANC μ c r₀ φ)
    (g:EVec d → ℝ)(hg:ContDiff ℝ k g){B m:ℝ}(hB:0 ≤ B)(hm:0 < m)
    (hDer:∀j:ℕ,2 ≤ j → j ≤ k → ∀x,‖iteratedFDeriv ℝ j g x‖ ≤ B)
    (hTop:UniformContinuous (iteratedFDeriv ℝ k g))(hJet:uniformGraphJet (k:=k) g hd m):
    actualOpenFlattening (μ.map (graphMap g)):=by
  letI:IsProbabilityMeasure (μ.map (graphMap g)):=(Measure.isProbabilityMeasure_map_iff
    (graphMap_contDiff g hg).continuous.measurable.aemeasurable).2 inferInstance
  exact actual_even_flattening_open _ (actual_global_finite_type_graph hd hk μ hc hr₀ φ hφ hANC g hg hB hm hDer hTop hJet)

theorem actual_paraboloid_ANC_open {d:ℕ}(hd:0 < d)
    (μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1 ≤ c)(hr₀:0 < r₀)(φ:ℝ → ℝ)(hφ:ancModulus φ)(hANC:supportedEuclideanANC μ c r₀ φ):
    actualOpenFlattening (μ.map (paraboloidMap (d:=d))):=by
  letI:IsProbabilityMeasure (μ.map (paraboloidMap (d:=d))):=(Measure.isProbabilityMeasure_map_iff
    (paraboloidMap_continuous d).measurable.aemeasurable).2 inferInstance
  exact actual_even_flattening_open _ (actual_paraboloid_ANC_flattening hd μ hc hr₀ φ hφ hANC)

end
end R545.Actual
