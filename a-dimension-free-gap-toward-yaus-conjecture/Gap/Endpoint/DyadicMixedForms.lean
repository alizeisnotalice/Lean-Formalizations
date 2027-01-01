module

public import Gap.Endpoint.OverlapStressCost
public import Gap.Endpoint.DyadicTimeMeasure
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Mixed Geometry Moving Selection
open scoped ENNReal Topology ContDiff InnerProductSpace

/-- The physical time slices and their exterior derivatives share the
same logarithmic label measure. Amplitude factors belong to the fields. -/
structure DyadicExteriorFamily (n : ℕ) (indices : Finset ℕ) (T : ℝ) where
  form : Amb n × (ℕ × ℝ) → Amb n
  derivative : Amb n × (ℕ × ℝ) → TensorCoordinates n
  formLp : MemLp form 2 ((round n).prod (dyadicLogTime indices T))
  derivativeLp : MemLp derivative 2 ((round n).prod (dyadicLogTime indices T))
  formSlice : ℕ × ℝ → Form n
  derivativeSlice : ℕ × ℝ → Two n
  formRep : ∀ᵐ t ∂dyadicLogTime indices T, ⇑(formSlice t) =ᵐ[round n] fun x => form (x,t)
  derivativeRep : ∀ᵐ t ∂dyadicLogTime indices T,
    ⇑(derivativeSlice t) =ᵐ[round n] fun x => derivative (x,t)
  exteriorSlice : ∀ᵐ t ∂dyadicLogTime indices T, Exterior (formSlice t) (derivativeSlice t)

variable {n : ℕ} {ρ a : Amb n → ℝ} {A : Amb n → End n}
  {indices : Finset ℕ} {T : ℝ}

/-- Integrate the actual mixed forms. The resulting exterior graph,
three squared norms, and both physical pairings all belong to the same
time integral. -/
theorem dyadic_mixed_forms (pair : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a)
    (F : DyadicExteriorFamily n indices T)
    (S : Set (Amb n × (ℕ × ℝ))) (hS : MeasurableSet S)
    {L : ℝ} (hL : 0 ≤ L)
    (hO : ∀ᵐ x ∂round n, dyadicLogTime indices T {t | (x,t) ∈ S} ≤ ENNReal.ofReal L)
    (hFS : ∀ᵐ z ∂(round n).prod (dyadicLogTime indices T), z ∉ S → F.form z=0)
    (hDS : ∀ᵐ z ∂(round n).prod (dyadicLogTime indices T), z ∉ S → F.derivative z=0) :
    ∃ (q : Form n) (d : Two n), Exterior q d ∧
      ‖q‖^2 ≤ L*(∫ z,‖F.form z‖^2 ∂(round n).prod (dyadicLogTime indices T)) ∧
      ‖d‖^2 ≤ L*(∫ z,‖F.derivative z‖^2 ∂(round n).prod (dyadicLogTime indices T)) ∧
      intrinsic ρ A q ≤ L*(∫ z,⟪A z.1 (F.form z),F.form z⟫_ℝ ∂(weighted ρ).prod
        (dyadicLogTime indices T)) ∧
      mixedStressPair (weighted ρ) A a q =
        ∑ i ∈ indices,∫ t,mixedStressPair (weighted ρ) A a (F.formSlice (i,t)) ∂logTime T ∧
      mixedRoundPair a q =
        ∑ i ∈ indices,∫ t,mixedRoundPair a (F.formSlice (i,t)) ∂logTime T := by
  let ν := dyadicLogTime indices T
  obtain ⟨hQ,hD,hGraph,hVol,hExterior⟩ := exterior_overlap_time ν F.formLp F.derivativeLp
    F.formSlice F.derivativeSlice F.formRep F.derivativeRep F.exteriorSlice S S hS hS hL hL hO hO hFS hDS
  have hStress := overlap_stress_integral ν pair F.formLp S hS hL hO hFS hQ
  refine ⟨hQ.toLp _,hD.toLp _,hGraph,?_,?_,hStress,?_,?_⟩
  · rw [lp_norm_sq_eq_of_ae _ _ hQ.coeFn_toLp]
    exact hVol
  · rw [lp_norm_sq_eq_of_ae _ _ hD.coeFn_toLp]
    exact hExterior
  · obtain ⟨C,hC⟩ := exists_mixedStressPair_CLM pair ha
    let v := (toDual ℝ (Form n)).symm C
    have hv (q : Form n) : ⟪v,q⟫_ℝ = mixedStressPair (weighted ρ) A a q :=
      (toDual_symm_apply (𝕜 := ℝ)).trans (hC q)
    obtain ⟨hi,hId⟩ := overlap_time_inner_fubini (round n) ν F.formLp S hS hO hFS
      v F.formSlice F.formRep hQ
    simp only [hv] at hi hId
    exact hId.trans (integral_dyadic_logTime indices T _ hi)
  · obtain ⟨hi,hId⟩ := overlap_time_inner_fubini (round n) ν F.formLp S hS hO hFS
      (classOf (contDiff_gradS ha)) F.formSlice F.formRep hQ
    simp only [← mixedRoundPair_eq_inner ha] at hi hId
    exact hId.trans (integral_dyadic_logTime indices T _ hi)

end YauGap.Endpoint
