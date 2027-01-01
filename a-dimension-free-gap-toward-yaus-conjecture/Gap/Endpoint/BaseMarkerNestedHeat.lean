module

public import Gap.Endpoint.InitialWeakActivation
public import Gap.Endpoint.ObstacleMarkerRetention

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem commonObstacle_resolved_input_bounds (O : CommonObstacle hn p h s)
    [IsFiniteMeasure (weighted ρ)] (hs : 0 ≤ s) :
    ∀ᵐ y ∂weighted ρ, resolvedClippedInput p (2*O.b) O.u y ∈ Icc 0 O.M := by
  let τ := weighted ρ
  let V := weightedH2Value p O.u
  let C := Lp.const 2 τ (2*O.b)
  have hU := commonObstacle_weight_bounds O hs
  filter_upwards [hU,Lp.coeFn_posPart (V-C),Lp.coeFn_sub V C,
    Lp.coeFn_const 2 τ (2*O.b)] with y hy hPos hSub hC
  change Lp.posPart (V-C) y ∈ Icc 0 O.M
  rw [hPos,hSub,Pi.sub_apply]
  change C y = (2*O.b) at hC
  rw [hC]
  exact ⟨le_max_right _ _,max_le (by linarith only [hy,O.b_nonneg]) O.M_nonneg⟩

/-- The localized gradient of the same positive base resolvent from
(P:10), with the cutoff made from the actual weak obstacle and
the actual common scale before this resolvent estimate is used. -/
theorem actual_base_marker_nested_heat
    {c ci di Di Ci C a b : ℝ}
    (hc : 0 < c) (hci : c < ci) (hdi : ci < di) (hii : di ≤ Di) (hDi : Di < Ci) (hCi : Ci < C)
    (ha : 0 < a) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ)
    (hφB : ∀ x, φ x ∈ Icc 0 1) (hφ₀ : ∀ x ≤ b+a, φ x = 0) :
    ∃ G ≥ 0, ∃ U ≥ 0, ∃ D ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
      i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b →
      (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
      ∀ {T t : ℝ}, (B : Transport.Range Q c C T) → t ∈ Ioc 0 T →
        let O := Q.component i
        let level := Q.c i*a^4
        let δ := O.ε/2
        let M₀ := 14*(3*(G + D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
          ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*U)))
        let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
        let input := resolvedClippedInput p (2*O.b) O.u
        let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm input
        ∃ ζ : Amb n → ℝ, ContDiff ℝ ∞ ζ ∧
          (∀ y, ‖y‖ = Real.sqrt n → y ∈ centralBand di Di s Q.scale t → ζ y = 1) ∧
          weightedH2Value p F = positiveObstacleMarker hn p h B.hs O.ε_pos O.b O.u ∧
          let v := ζ*(weakProfile O.u φ)
          ∀ x, ‖x‖ = Real.sqrt n →
            positiveHeatPrimitive n t (fun y => (v y)^2*‖roundH2Gradient F y‖^2+
              2*(v y)^2*roundH2Value F y*|roundH2D n F y|) x ≤
              ENNReal.ofReal (O.M^2+(4*O.M^2/(δ*level))*massConstant C+O.M^2*M₀) := by
  obtain ⟨G,hG,U,hU,D,hD,hActivate⟩ := exists_initial_weak_activation hc hci hdi hii hDi hCi ha hφ hφC hφB hφ₀
  refine ⟨G,hG,U,hU,D,hD,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hOb hX T t B ht
  let O := Q.component i
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  obtain ⟨ζ,hζ,hBand,hJet,hPos,hSupport,hCut⟩ := hActivate Q hi hε hOb hX B ht
  let M₀ := 14*(3*(G + D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
    ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*U)))
  have hM₀ : 0 ≤ M₀ := by
    have := O.M_nonneg
    have := O.ε_pos
    have := Q.positive i hi
    have := hc.trans_le B.hcc
    unfold M₀ massConstant
    positivity
  refine ⟨ζ,hζ,hBand,?_,?_⟩
  · exact (obstacleValueResolvent_eq_physical hn p h B.hs (half_pos O.ε_pos) _).symm
  · dsimp only
    intro x hx
    exact common_cutoff_resolvent_heat_budget Q B ht (half_pos O.ε_pos) O.M_nonneg hM₀
      (mul_pos (Q.positive i hi) (pow_pos ha 4)) (resolvedClippedInput p (2*O.b) O.u)
      (commonObstacle_resolved_input_bounds O B.hs.le) hJet hPos hSupport hx (hCut x hx)

end YauGap.Endpoint
