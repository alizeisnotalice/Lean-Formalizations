module
public import R545.ActualLocalTaylor

@[expose] public section
namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

/-- Cover only the actual tested subset of support; local doubled-ball
payment, not the number of centers, gives the resulting estimate. -/
theorem actual_tube_cover {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (S:Set (EVec d)) (hS:TotallyBounded S)
    (h:EVec d → ℝ) (v:ℝ){r:ℝ}(hr:0 < r) (B:ℝ≥0∞)
    (hLocal:∀x∈S∩{y| |h y| ≤ v},μ (perturbTube h x r v) ≤ B*μ (ball x (2*r))):
    μ (S∩{y| |h y| ≤ v}) ≤ B*((9^d:ℕ):ℝ≥0∞):=by
  let T:=S∩{y| |h y| ≤ v}
  obtain ⟨P,hP,hSep,hcover⟩:=actual_finite_net T (hS.subset inter_subset_left) hr
  have hsub:T⊆⋃x∈P,perturbTube h x r v:=by
    intro y hy
    obtain ⟨x,hx,hxy⟩:=mem_iUnion₂.mp (hcover hy)
    exact mem_iUnion₂.mpr ⟨x,hx,hxy,hy.2⟩
  calc
    _ ≤ μ (⋃x∈P,perturbTube h x r v):=measure_mono hsub
    _ ≤ ∑x∈P,μ (perturbTube h x r v):=measure_biUnion_finset_le P _
    _ ≤ ∑x∈P,B*μ (ball x (2*r)):=Finset.sum_le_sum (fun x hx=>hLocal x (hP hx))
    _ = B*(∑x∈P,μ (ball x (2*r))):=by rw[Finset.mul_sum]
    _ ≤ _:=by
      apply mul_le_mul_right
      simpa using actual_net_measure_overlap μ hr P hSep 2 univ MeasurableSet.univ

/-- True first derivative tests give the tube estimate on any bounded
tested set, with no regularity assumption on the tested set itself. -/
theorem actual_gradient_tube {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hρ:0 < ρ) (hC:1 ≤ C)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀ (b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀ (z:EVec d) (r t:ℝ), 0 < r → r ≤ r₀ → 0 < t → t < 1 → μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (S:Set (EVec d)) (hS:TotallyBounded S) (h:EVec d → ℝ) (L:EVec d → EVec d →L[ℝ] ℝ)
    {r v G:ℝ}(hr:0 < r) (hr₀:r ≤ r₀) (hv:0 < v) (hG:0 < G)
    (hGrad:∀x∈S,G ≤ ‖L x‖)
    (hDer:∀x∈S,∀y∈ball x r,HasFDerivAt h (L y) y)
    (hVar:∀x∈S,∀y∈ball x r,‖L y-L x‖ ≤ (ell:ℝ)*‖L x‖)
    (b:ℝ):
    μ (S∩{x| |h x-b| ≤ v}) ≤ ENNReal.ofReal (C*(v/(G*r))^ρ)*((9^d:ℕ):ℝ≥0∞):=by
  apply actual_tube_cover μ S hS (fun y=>h y-b) v hr
    (ENNReal.ofReal (C*(v/(G*r))^ρ))
  intro x hx
  obtain ⟨e,he,c,E,hE,hEq⟩:=actual_local_normal_tangent h x hr L (hDer x hx.1)
    (hG.trans_le (hGrad x hx.1)) ell (hVar x hx.1)
  exact actual_tangent_ball_estimate μ hρ hC hpert h x hr hr₀ hv hG
    (hGrad x hx.1) e he c E hE hEq b

end
end R545.Actual
