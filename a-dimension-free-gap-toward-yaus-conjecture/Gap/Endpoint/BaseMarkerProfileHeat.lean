module

public import Gap.Endpoint.BaseMarkerNestedHeat
public import Gap.Endpoint.LocalizedGraphProfileHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The true base resolvent cutoff has both heat-primitive derivative
budgets on the nested band and obstacle region used in the activation. -/
theorem actual_base_marker_profile_heat
    {c ci di Di Ci C a b u₀ m R : ℝ}
    (hc : 0 < c) (hci : c < ci) (hdi : ci < di) (hii : di ≤ Di) (hDi : Di < Ci) (hCi : Ci < C)
    (ha : 0 < a) {φ θ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) (hφB : ∀ x, φ x ∈ Icc 0 1)
    (hφ₀ : ∀ x ≤ b+a, φ x = 0)
    (hφ₁ : ∀ x ∈ Icc u₀ R, φ x = 1)
    (hθ : ContDiff ℝ 2 θ) (hθC : HasCompactSupport θ)
    (hm : 0 < m) (hθ₀ : ∀ x ≤ m, θ x = 0) :
    ∃ G ≥ 0, ∃ U ≥ 0, ∃ D ≥ 0, ∃ C₁ ≥ 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
      i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b → (Q.component i).M ≤ R →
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
        let S := centralBand di Di s Q.scale t ∩ {y | u₀ ≤ roundH2Value O.u y}
        ∀ x, ‖x‖ = Real.sqrt n →
          positiveHeatPrimitive n t (S.indicator (fun y => |weakProfileLaplacian F θ y|+
            ‖weakProfileGradient F θ y‖^2)) x ≤
            ENNReal.ofReal (C₁*(O.M^2+(4*O.M^2/(δ*level))*massConstant C+O.M^2*M₀)) := by
  obtain ⟨G,hG,U,hU,D,hD,hActivate⟩ := exists_initial_weak_activation hc hci hdi hii hDi hCi ha hφ hφC hφB hφ₀
  obtain ⟨C₁,hC₁,hProfile⟩ := localized_positive_graph_profile_heat hθ hθC hm hθ₀
  refine ⟨G,hG,U,hU,D,hD,C₁,hC₁,?_⟩
  intro n ρ A hn p h s ι Q i hi hε hOb hOR hX T t B ht
  let O := Q.component i
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
    (resolvedClippedInput p (2*O.b) O.u)
  let S := centralBand di Di s Q.scale t ∩ {y | u₀ ≤ roundH2Value O.u y}
  obtain ⟨ζ,hζ,hBand,hJet,hPos,hSupport,hCut⟩ := hActivate Q hi hε hOb hX B ht
  let v := ζ*(weakProfile O.u φ)
  let M₀ := 14*(3*(G + D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
    ((O.M^4)^2+(32*O.M^4/(O.ε*Q.c i))*massConstant C+(O.M^4)^2*U)))
  have hM₀ : 0 ≤ M₀ := by
    have := O.M_nonneg
    have := O.ε_pos
    have := Q.positive i hi
    have := hc.trans_le B.hcc
    unfold M₀ massConstant
    positivity
  have hS : MeasurableSet S := (band_measurable Q B.hs.le di Di t).inter
    (measurableSet_le measurable_const (Lp.stronglyMeasurable (roundH2Value O.u)).measurable)
  have hLevel := mul_pos (Q.positive i hi) (pow_pos ha 4)
  have hFInput := commonObstacle_resolved_input_bounds O B.hs.le
  have hRange := (actual_resolvent_bounded_laplacian hn p h B.hs (half_pos O.ε_pos) _ hFInput).2
  have hFPos : ∀ᵐ y ∂round n, 0 ≤ roundH2Value F y := hRange.mono fun _ hy => hy.1.1
  have hFB : ∀ᵐ y ∂round n, |roundH2Value F y| ≤ O.M :=
    hRange.mono fun y hy => by rw [abs_of_nonneg hy.1.1]; exact hy.1.2
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hOV : ∀ᵐ y ∂round n, roundH2Value O.u y ≤ R := by
    filter_upwards [hAC.ae_le (commonObstacle_weight_bounds O B.hs.le),
      hAC.ae_le (p.volumeToWeighted_ae (roundH2Value O.u))] with y hV hRep
    exact (hRep ▸ hV).trans hOR
  have hVinner : ∀ᵐ y ∂round n, y ∈ S → v y = 1 := by
    filter_upwards [round_support n,hOV] with y hy hORy hyS
    change ζ y*φ (roundH2Value O.u y) = 1
    rw [hBand y hy hyS.1,hφ₁ _ ⟨hyS.2,hORy⟩,one_mul]
  dsimp only
  intro x hx
  exact hProfile hn F hJet hFPos hFB hS hVinner hx t _
    (common_cutoff_resolvent_heat_budget Q B ht (half_pos O.ε_pos) O.M_nonneg hM₀
      hLevel _ hFInput hJet hPos hSupport hx (hCut x hx))

end YauGap.Endpoint
