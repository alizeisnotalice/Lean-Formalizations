module

public import Gap.Endpoint.CommonPhysicalOrders
public import Gap.Endpoint.CommonBaseOrder

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal NNReal Topology

/-- The signed family is extracted from the previously established
coefficient approximants while retaining their actual four-column
error on the same choices of weak obstacles. -/
theorem physical_orders_from_coefficient_orders (I : ℕ → Input) {B : ℝ}
    (r : CommonTestResponses I B) (p : ∀ k, RoundDensityBounds (I k).ρ)
    (Nmin : ℕ → ℕ) (L : NNReal) (J k : ℕ)
    (hOrd : ∀ j ∈ Finset.Icc 2 J, HasCoefficientOrder I r p Nmin L j k) :
    let h := (I k).pair
    let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
    let hn : 0 < (I k).dim := by have := (I k).dim_ge; omega
    let hs := r.scale_pos k
    let ha := (r.smooth k).2.1
    ∃ O : CommonOrderObstacleFamily hn (p k) h hs ha L,
      ∀ j, ∀ hj' : j ∈ Finset.Icc 2 J,
        let P := coefficientOrderParameters L j
        let hr := mul_pos (half_pos P.ε_pos) hs
        let hj : 0 < j := by have := (Finset.mem_Icc.mp hj').1; omega
        let z := baseMaskGraph ha hj
        let q l := commonOrderResponse (hn := hn) (p := p k) (pair := h) hs ha j l
        let H l := physicalTailMarker hn (p k) h hr (2*P.θ) (Finset.Ico ((j+1)/2) (O.N j))
          (O.up j) (O.un j) l
        Nmin k ≤ O.N j ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel (O.N j)) ∧
          (∑ l : Fin (O.N j) × Fin 4, (graphClipNorm (p k) h (r.s k)
            (amplitudeErrorGraphs (amplitudeLevel l.1) (z l.1) (q l.1) (O.up j l.1)
              (O.un j l.1) (H l.1) l.2))^2) ≤ coefficientGraphError L j := by
  classical
  intro h _ hn hs ha
  let _ : IsProbabilityMeasure (weighted (I k).ρ) := h.2.2.1.1
  have hh (j : ℕ) (hj : j ∈ Finset.Icc 2 J) : 0 < j := by
    have := (Finset.mem_Icc.mp hj).1
    omega
  let P j := coefficientOrderParameters L j
  let q j l := commonOrderResponse (hn := hn) (p := p k) (pair := h) hs ha j l
  let good (j N : ℕ) (up un : ℕ → RoundDomain (I k).dim) :=
    (∀ l < N, PairedObstacleEquations hn (p k) h (r.s k) (P j).ε (q j l) (up l) (un l)) ∧
    ∀ hj : j ∈ Finset.Icc 2 J,
      let hr := mul_pos (half_pos (P j).ε_pos) hs
      let z := baseMaskGraph ha (hh j hj)
      let H l := physicalTailMarker hn (p k) h hr (2*(P j).θ) (Finset.Ico ((j+1)/2) N) up un l
      Nmin k ≤ N ∧ (∀ᵐ x ∂weighted (I k).ρ, |r.a k x| < amplitudeLevel N) ∧
        (∑ l : Fin N × Fin 4, (graphClipNorm (p k) h (r.s k)
          (amplitudeErrorGraphs (amplitudeLevel l.1) (z l.1) (q j l.1) (up l.1)
            (un l.1) (H l.1) l.2))^2) ≤ coefficientGraphError L j
  have hGood (j : ℕ) : ∃ N up un, good j N up un := by
    by_cases hj : j ∈ Finset.Icc 2 J
    · obtain ⟨hj₀,N,hN,hTop,up,un,hEq,_,hErr⟩ := hOrd j hj
      have he (l : ℕ) : q j l =
          actualAmplitudeResponse hn (p k) h.1.continuous hs (baseMaskGraph ha hj₀ l) (retainedMaskLabel l) := by
        simp only [q,commonOrderResponse,dite_eq_left hj₀]
      refine ⟨N,up,un,?_,fun _ => ⟨hN,hTop,?_⟩⟩
      · simp only [he]
        exact hEq
      · simp only [he]
        exact hErr
    · refine ⟨0,fun _ => 0,fun _ => 0,?_,fun he => (hj he).elim⟩
      exact fun _ hL => (Nat.not_lt_zero _ hL).elim
  choose N up un hGood using hGood
  refine ⟨⟨N,up,un,fun j => (hGood j).1⟩,?_⟩
  intro j hj
  dsimp only
  exact (hGood j).2 hj

end YauGap.Endpoint
