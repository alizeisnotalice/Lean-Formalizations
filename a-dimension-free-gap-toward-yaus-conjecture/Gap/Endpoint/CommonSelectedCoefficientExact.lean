module

public import Gap.Endpoint.CommonRetainedBandTrim
public import Gap.Endpoint.SelectedCoefficientBracket

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection Geometry
open scoped NNReal ENNReal Topology ContDiff

/-- The upper retained-amplitude index is chosen prior to the diagonal
and works for both whole-input signs. -/
theorem common_selected_upper_index (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) :
    ∃ Nmin : ℕ → ℕ, ∀ k, ∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel (Nmin k) := by
  have h (k : ℕ) : ∃ N : ℕ, ∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N := by
    have hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
    obtain ⟨N,_,hN⟩ := eventually_baseMaskGraph_eq_zero hn (r.smooth k).2.1 (j := 1) (by norm_num)
    exact ⟨N,(withDensity_absolutelyContinuous _ _) hN⟩
  choose N hN using h
  exact ⟨N,hN⟩

section Local

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ}
  {a : Amb n → ℝ} {K : NNReal} {hs : 0 < s} {ha : ContDiff ℝ ∞ a}

/-- Actual signed and upper-tail scalar approximants kept from the same
order family (rather than choosing new independent resolvents). -/
def CommonOrderObstacleFamily.coefficientValue
    (O : CommonOrderObstacleFamily hn p pair hs ha K) (j i : ℕ) : Amb n → ℝ :=
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let P := coefficientOrderParameters K j
  let hr := mul_pos (half_pos P.ε_pos) hs
  let G := resolvedClippedInput p (2*P.θ) (O.up j i)-resolvedClippedInput p (2*P.θ) (O.un j i)
  weightedPhysicalResolvent hn p pair.1.continuous hr G

def CommonOrderObstacleFamily.coefficientTail
    (O : CommonOrderObstacleFamily hn p pair hs ha K) (j i : ℕ) : Amb n → ℝ :=
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let P := coefficientOrderParameters K j
  let hr := mul_pos (half_pos P.ε_pos) hs
  weightedH2Value p (physicalTailMarker hn p pair hr (2*P.θ)
    (Finset.Ico ((j+1)/2) (O.N j)) (O.up j) (O.un j) i)

/-- The actual Bellman max equations imply both required signed
inequalities for the same solved obstacles. -/
theorem CommonOrderObstacleFamily.coefficientSigns
    (O : CommonOrderObstacleFamily hn p pair hs ha K) {j i : ℕ}
    (hj : 0 < j) (hi : i < O.N j) :
    let P := coefficientOrderParameters K j
    let q := commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j i
    (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p pair s P.ε (q-O.up j i) x) ∧
    (∀ᵐ x ∂weighted ρ, 0 ≤ obstacleZ p pair s P.ε (-q-O.un j i) x) ∧
    (∀ᵐ x ∂weighted ρ, |weightedH2X p pair.1.continuous s q x| ≤ baseMaskPointwiseBound j) := by
  intro P q
  let Z := obstacleZ p pair s P.ε
  obtain ⟨hp,hm⟩ := O.equations j i hi
  have hZ (v u : RoundDomain n) (h : ∀ᵐ x ∂weighted ρ, Z u x-Z v x ≤ 0) :
      ∀ᵐ x ∂weighted ρ, 0 ≤ Z (v-u) x := by
    rw [map_sub]
    filter_upwards [h,Lp.coeFn_sub (Z v) (Z u)] with x hx hEq
    rw [hEq,Pi.sub_apply]
    linarith only [hx]
  refine ⟨hZ q (O.up j i) ?_,hZ (-q) (O.un j i) ?_,?_⟩
  · filter_upwards [hp] with x hx
    exact (le_max_right _ _).trans_eq hx
  · filter_upwards [hm] with x hx
    exact (le_max_right _ _).trans_eq hx
  · have H := O.source_X_bound hj hi true
    rw [(O.source_signed hj hi).1,(O.source_shape (j,i,true)).2.2] at H
    exact H

/-- The four exact graph errors and the amplitude bound on the prescribed
order. These are precisely the fields constructed by
physical_orders_from_coefficient_orders. -/
def CommonOrderObstacleFamily.hasCoefficientBudget
    (O : CommonOrderObstacleFamily hn p pair hs ha K) (Nmin j : ℕ) : Prop :=
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  ∃ hj : 0 < j,
    let P := coefficientOrderParameters K j
    let hr := mul_pos (half_pos P.ε_pos) hs
    let z := baseMaskGraph ha hj
    let q l := commonOrderResponse (hn := hn) (p := p) (pair := pair) hs ha j l
    let H l := physicalTailMarker hn p pair hr (2*P.θ) (Finset.Ico ((j+1)/2) (O.N j))
      (O.up j) (O.un j) l
    Nmin ≤ O.N j ∧ (∀ᵐ x ∂weighted ρ, |a x| < amplitudeLevel (O.N j)) ∧
      (∑ l : Fin (O.N j) × Fin 4, (graphClipNorm p pair s
        (amplitudeErrorGraphs (amplitudeLevel l.1) (z l.1) (q l.1) (O.up j l.1)
          (O.un j l.1) (H l.1) l.2))^2) ≤ coefficientGraphError K j

end Local

/-- Same-family coefficient approximation at every fixed late order.
The graph witnesses are already chosen and are never reselected in
response to a phase or a heat cutoff. -/
theorem common_coefficient_bracket_same_orders (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ) (K : NNReal)
    (Nmin : ℕ → ℕ)
    (O : ∀ k, CommonOrderObstacleFamily (n := (I k).dim)
      (by have := (I k).dim_ge; omega) (p k) (I k).pair (r.scale_pos k) (r.smooth k).2.1 K)
    (hO : ∀ k, ∀ j ∈ Finset.Icc 2 k, (O k).hasCoefficientBudget (Nmin k) j)
    (R : ℕ → Finset ℕ) (hR : ∀ k i, i ∈ R k → i < Nmin k)
    (time : ℕ → Measure ℝ) [∀ k, SFinite (time k)]
    (weight : ∀ k, ℕ → ℝ → Amb (I k).dim → ℝ≥0∞)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {lo hi E C : ℝ} {L : NNReal} {D₀ : ℝ → W} {ζ : ℝ → ℝ}
    (hL : LipschitzWith L D₀) (hLo : 0 < lo) (hHi : 0 ≤ hi) (hE : 0 < E) (hC : 0 ≤ C)
    (hSupport : ∀ x, D₀ x ≠ 0 → lo ≤ x ∧ x ≤ hi)
    (hζ : ∀ y, |ζ y| ≤ 1) (hζ₁ : ∀ y ≤ 1/4, ζ y = 1) (hζ₀ : ∀ y ≥ 1/2, ζ y = 0)
    (hW : ∀ k i, i ∈ R k → Measurable (Function.uncurry (weight k i)))
    (hOver : ∀ᶠ k in atTop, ∀ᵐ x ∂responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k),
      ∑ i ∈ R k, ∫⁻ t, weight k i t x ∂time k ≤ ENNReal.ofReal C) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ k in atTop,
      (∑ i ∈ R k, ∫⁻ t, ∫⁻ x, weight k i t x *
        ENNReal.ofReal (‖D₀ (r.a k x/amplitudeLevel i)-
          ζ ((O k).coefficientTail j i x) • D₀ ((O k).coefficientValue j i x)‖^2)
        ∂responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k) ∂time k) ≤ ENNReal.ofReal E := by
  filter_upwards [coefficient_bracket_fixed_schedule I r p K R time weight hL hLo hHi hE hC
      hSupport hζ hζ₁ hζ₀ hW hOver, eventually_ge_atTop 2] with j hJ hj
  have hj₀ : 0 < j := zero_lt_two.trans_le hj
  filter_upwards [hJ hj₀,eventually_ge_atTop j] with k hk hjk
  obtain ⟨hj',hN,hTop,hGraph⟩ := hO k j (Finset.mem_Icc.mpr ⟨hj,hjk⟩)
  have hR' : R k ⊆ Finset.range ((O k).N j) := fun i hi =>
    Finset.mem_range.mpr ((hR k i hi).trans_le hN)
  have hs : ∀ i < (O k).N j,
      let P := coefficientOrderParameters K j
      let q := actualAmplitudeResponse (n := (I k).dim) (by have := (I k).dim_ge; omega)
        (p k) (I k).pair.1.continuous (r.scale_pos k)
        (baseMaskGraph (r.smooth k).2.1 hj₀ i) (retainedMaskLabel i)
      (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) (I k).pair (r.s k) P.ε (q-(O k).up j i) x) ∧
      (∀ᵐ x ∂weighted (I k).ρ, 0 ≤ obstacleZ (p k) (I k).pair (r.s k) P.ε (-q-(O k).un j i) x) ∧
      (∀ᵐ x ∂weighted (I k).ρ, |weightedH2X (p k) (I k).pair.1.continuous (r.s k) q x| ≤ baseMaskPointwiseBound j) := by
    intro i hi
    simpa only [commonOrderResponse,dite_eq_left hj₀] using (O k).coefficientSigns hj₀ hi
  have hGraph' := hGraph
  simp only [commonOrderResponse,dite_eq_left hj₀] at hGraph'
  exact hk ((O k).N j) hR' hTop ((O k).up j) ((O k).un j) hs hGraph'

end YauGap.Endpoint
