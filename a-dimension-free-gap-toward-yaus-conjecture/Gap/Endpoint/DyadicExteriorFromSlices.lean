module

public import Gap.Endpoint.ProductSliceCosts

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry Mixed
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace

/-- Actual product-space exterior family from genuine physical slices.
The only measurable objects needed are the jointly Borel representative
fields, not arbitrary choices of L² graph classes. -/
theorem dyadic_exterior_from_slices {n : ℕ} (I : Finset ℕ) {T : ℝ}
    (Q : Amb n × (ℕ × ℝ) → Amb n) (D : Amb n × (ℕ × ℝ) → TensorCoordinates n)
    (hQ : Measurable Q) (hD : Measurable D)
    (q : ℕ × ℝ → Form n) (d : ℕ × ℝ → Two n)
    (hq : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, ⇑(q (i,t)) =ᵐ[round n] fun x => Q (x,i,t))
    (hd : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, ⇑(d (i,t)) =ᵐ[round n] fun x => D (x,i,t))
    (hExt : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, Exterior (q (i,t)) (d (i,t)))
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hCost₀ : (∫⁻ t,ENNReal.ofReal (‖q t‖^2) ∂dyadicLogTime I T) ≤ ENNReal.ofReal B₀)
    (hCost₁ : (∫⁻ t,ENNReal.ofReal (‖d t‖^2) ∂dyadicLogTime I T) ≤ ENNReal.ofReal B₁) :
    ∃ F : DyadicExteriorFamily n I T, F.form=Q ∧ F.derivative=D ∧
      (∫ z,‖F.form z‖^2 ∂(round n).prod (dyadicLogTime I T)) ≤ B₀ ∧
      (∫ z,‖F.derivative z‖^2 ∂(round n).prod (dyadicLogTime I T)) ≤ B₁ := by
  let ν := dyadicLogTime I T
  have hq' : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[round n] fun x => Q (x,t) :=
    (ae_dyadic_logTime_mem I T).mono fun t ht => hq t.1 ht.1 t.2 ht.2
  have hd' : ∀ᵐ t ∂ν, ⇑(d t) =ᵐ[round n] fun x => D (x,t) :=
    (ae_dyadic_logTime_mem I T).mono fun t ht => hd t.1 ht.1 t.2 ht.2
  obtain ⟨hQL,hQB⟩ := product_memLp_of_slice_costs (round n) ν Q hQ q hq' hB₀ hCost₀
  obtain ⟨hDL,hDB⟩ := product_memLp_of_slice_costs (round n) ν D hD d hd' hB₁ hCost₁
  exact ⟨⟨Q,D,hQL,hDL,q,d,hq',hd',
    (ae_dyadic_logTime_mem I T).mono fun t ht => hExt t.1 ht.1 t.2 ht.2⟩,rfl,rfl,hQB,hDB⟩

/-- Bracket estimate for a measurable scalar dominating a physical slice
cost. This formulation handles time-slice classes with no choice
measurability assumption. -/
theorem dyadic_slice_cost_of_measurable_dom (I : Finset ℕ) (T : ℝ)
    (f : ℕ × ℝ → ℝ≥0∞) (G : ℕ × ℝ → ℝ≥0∞) (hG : Measurable G)
    (hD : ∀ i ∈ I, ∀ t ∈ Ioc 0 T, f (i,t) ≤ G (i,t)) {B : ℝ≥0∞}
    (hB : (∑ i ∈ I,∫⁻ t,G (i,t) ∂logTime T) ≤ B) :
    (∫⁻ z,f z ∂dyadicLogTime I T) ≤ B := by
  apply (lintegral_mono_ae ((ae_dyadic_logTime_mem I T).mono fun z hz =>
    hD z.1 hz.1 z.2 hz.2)).trans
  rwa [lintegral_dyadic_logTime I T G hG]

end YauGap.Endpoint
