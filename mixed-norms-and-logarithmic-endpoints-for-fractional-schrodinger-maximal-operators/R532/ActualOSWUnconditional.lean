module
public import R532.ActualOSWWeakRatioTruncate
public import R532.ActualOSWNearFull
public import R532.OS29.WeakRatio

@[expose] public section
namespace R532.OS29
open Set MeasureTheory Metric
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 4000000

/-- Literal measured weak thin-tube improvement from the actual proven
OS29 all-scale finite incidence theorem. -/
theorem actual_OSW_weak {s t:ℝ}(hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2):
    R532.OSWWeakConclusion s t:=
  osw_weak_of_nice_ratio hs hs1 (hs.le.trans hst.le) ht2
    (oswWeakRatio_truncate (actual_nice_weak_ratio hs hs1 hst ht2 (by norm_num : (1:ℝ) ≤ 8)))

/-- Genuine polynomial quantitative almost-full improvement, with the
pointwise weak projection theorem supplied by actual kernel proof. -/
theorem actual_OSW_nearFull {s₀ σ t:ℝ}
    (hs₀:0 < s₀) (hsσ:s₀ < σ) (hσ1:σ < 1) (hσt:σ < t) (ht2:t < 2):
    ∃p A:ℝ,1 ≤ p ∧ 0 < A ∧ ∀B:ℝ,2 ≤ B → ∀ (μ ν:Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀G:Set (ℂ × ℂ),MeasurableSet G → G⊆R532.oswBox ×ˢ R532.oswBox →
      ∀K C κ ε:ℝ,0 < K → 0 < C → 0 < κ → 0 < ε → K ≤ B → C ≤ B → 1/κ ≤ B → 1/ε ≤ B →
      (∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|) →
      R532.oswPhysicalThin ν G K s₀ → R532.oswPhysicalThin μ (Prod.swap ⁻¹' G) K s₀ →
      (∀y:ℂ,∀r > 0,μ.real (ball y r) ≤ C*r^t) →
      (∀y:ℂ,∀r > 0,ν.real (ball y r) ≤ C*r^t) →
      1-2*ε ≤ (μ.prod ν).real G →
      ∃F:Set (ℂ × ℂ),MeasurableSet F ∧ F⊆G ∧ 1-A*ε ≤ (μ.prod ν).real F ∧
        R532.oswPhysicalThin ν F (B^p) σ ∧ R532.oswPhysicalThin μ (Prod.swap ⁻¹' F) (B^p) σ:=
  R532.osw_nearFull_of_pointwise hs₀ hsσ hσ1 hσt ht2
    (fun s hs=>actual_OSW_weak (hs₀.trans_le hs.1) (hs.2.trans_lt hσ1) (hs.2.trans_lt hσt) ht2.le)

end
end R532.OS29
