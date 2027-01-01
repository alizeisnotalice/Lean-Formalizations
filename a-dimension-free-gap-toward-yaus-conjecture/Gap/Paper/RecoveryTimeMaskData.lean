module
public import Gap.Paper.RecoveryTimeMask

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat
open scoped ENNReal ContDiff Topology Classical

namespace RecoveryGradientList
variable {n:ℕ}{ι:Type*}[MeasurableSpace ι][Countable ι][MeasurableSingletonClass ι]
  (L:RecoveryGradientList n ι)

/-- The cutoff conditions are physical only at almost every retained time;
all four nonnegative costs are the original integrated ones. -/
structure AEWeakRecoveryCutoffData (g ψ β : ι → ℝ → Amb n → ℝ)
    (dψ dβ : ι → ℝ → Amb n → Amb n) (B : ℝ) : Prop where
  cutoff : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,∀x,‖x‖=Real.sqrt n →
    0 ≤ ψ i t x ∧ ψ i t x ≤ β i t x ∧ β i t x ≤ 1
  buffer : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,∀x,‖x‖=Real.sqrt n →
    β i t x ≠ 1 → ψ i t x = 0
  patch_one : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T, ∀ᵐ y ∂L.patch i t, ψ i t y = 1
  local_charge : ∀ i ∈ L.indices, ∀ᵐ t ∂logTime L.T,∀x,‖x‖=Real.sqrt n →
    0<β i t x→L.b i x=g i t x
  area : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.detectorArea β (i,t,0,()))) ≤ ENNReal.ofReal B
  inner : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.weakDetectorGradient dψ (i,t,0,()))) ≤ ENNReal.ofReal B
  outer : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.weakDetectorGradient dβ (i,t,1,()))) ≤ ENNReal.ofReal B
  gradient : recoveryBracket L.indices L.weight L.T (fun i t =>
    ENNReal.ofReal (L.localizedGradientCost β i t)) ≤ ENNReal.ofReal B

def RecoveryGoodCutoffTime (g ψ β:ι→ℝ→Amb n→ℝ)(dψ dβ:ι→ℝ→Amb n→Amb n)
    (i:ι)(t:ℝ):Prop:=
  MemLp (fun x=>L.ρ x*g i t x) 2 (round n) ∧
  VolumeHOne (ψ i t) (dψ i t) ∧ VolumeHOne (β i t) (dβ i t) ∧
  (∀x,‖x‖=Real.sqrt n → 0≤ψ i t x ∧ ψ i t x≤β i t x ∧ β i t x≤1) ∧
  (∀x,‖x‖=Real.sqrt n → β i t x≠1→ψ i t x=0) ∧
  (∀x,‖x‖=Real.sqrt n → 0<β i t x→L.b i x=g i t x)

theorem recoveryGoodCutoffTime_ae {g ψ β:ι→ℝ→Amb n→ℝ}{dψ dβ:ι→ℝ→Amb n→Amb n}{B:ℝ}
    (c:L.AEWeakRecoveryCutoffData g ψ β dψ dβ B)
    (h₂:∀i∈L.indices,∀ᵐt∂logTime L.T,MemLp (fun x=>L.ρ x*g i t x) 2 (round n))
    (hψ:∀i∈L.indices,∀ᵐt∂logTime L.T,VolumeHOne (ψ i t) (dψ i t))
    (hβ:∀i∈L.indices,∀ᵐt∂logTime L.T,VolumeHOne (β i t) (dβ i t)):
    ∀i∈L.indices,∀ᵐt∂logTime L.T,L.RecoveryGoodCutoffTime g ψ β dψ dβ i t:=by
  intro i hi
  filter_upwards [h₂ i hi,hψ i hi,hβ i hi,c.cutoff i hi,c.buffer i hi,c.local_charge i hi]
    with t h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

/-- Actual cutoff/charge completion: only null sets of physical time
are changed, and the original four costs are untouched. -/
theorem recoveryTimeMask_cutoffs {g ψ β:ι→ℝ→Amb n→ℝ}{dψ dβ:ι→ℝ→Amb n→Amb n}{B:ℝ}
    (c:L.AEWeakRecoveryCutoffData g ψ β dψ dβ B)
    (E:ι→Set ℝ)(hE:∀i∈L.indices,∀ᵐt∂logTime L.T,t∈E i)
    (h:∀i t,t∈E i→L.RecoveryGoodCutoffTime g ψ β dψ dβ i t):
    L.WeakRecoveryCutoffData (recoveryTimeMask E g) (recoveryTimeMask E ψ) (recoveryTimeMask E β)
      (recoveryTimeMask E dψ) (recoveryTimeMask E dβ) B:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i t x hx
    by_cases ht:t∈E i
    · rw [recoveryTimeMask_eq E ψ i ht,recoveryTimeMask_eq E β i ht]
      exact (h i t ht).2.2.2.1 x hx
    · simp [recoveryTimeMask_zero E ψ i ht,recoveryTimeMask_zero E β i ht]
  · intro i t x hx
    by_cases ht:t∈E i
    · rw [recoveryTimeMask_eq E ψ i ht,recoveryTimeMask_eq E β i ht]
      exact (h i t ht).2.2.2.2.1 x hx
    · simp [recoveryTimeMask_zero E ψ i ht]
  · intro i hi
    filter_upwards [hE i hi,c.patch_one i hi] with t ht hP
    rw [recoveryTimeMask_eq E ψ i ht]
    exact hP
  · intro i t x hx
    by_cases ht:t∈E i
    · rw [recoveryTimeMask_eq E β i ht,recoveryTimeMask_eq E g i ht]
      exact (h i t ht).2.2.2.2.2 x hx
    · simp [recoveryTimeMask_zero E β i ht]
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans c.area
    intro i hi
    filter_upwards [hE i hi] with t ht
    simp only [detectorArea,recoveryTimeMask_eq E β i ht,le_refl]
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans c.inner
    intro i hi
    filter_upwards [hE i hi] with t ht
    simp only [weakDetectorGradient,recoveryTimeMask_eq E dψ i ht,le_refl]
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans c.outer
    intro i hi
    filter_upwards [hE i hi] with t ht
    simp only [weakDetectorGradient,recoveryTimeMask_eq E dβ i ht,le_refl]
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans c.gradient
    intro i hi
    filter_upwards [hE i hi] with t ht
    simp only [localizedGradientCost,recoveryTimeMask_eq E β i ht,le_refl]

theorem recoveryTimeMask_forward {g V:ι→ℝ→Amb n→ℝ}{D B:ℝ}
    (data:L.ForwardChargeData g V D B)(E:ι→Set ℝ)
    (hE:∀i∈L.indices,∀ᵐt∂logTime L.T,t∈E i):
    L.ForwardChargeData (recoveryTimeMask E g) V D B:=by
  refine ⟨?_,?_,data.source,data.target⟩
  · intro i hi
    filter_upwards [hE i hi,data.charge i hi] with t ht hc
    rw [recoveryTimeMask_eq E g i ht]
    exact hc
  · refine (recoveryBracket_mono_ae _ _ _ ?_).trans data.budget
    intro i hi
    filter_upwards [hE i hi] with t ht
    rw [recoveryTimeMask_eq E g i ht]

end RecoveryGradientList
end YauGap.Recovery
