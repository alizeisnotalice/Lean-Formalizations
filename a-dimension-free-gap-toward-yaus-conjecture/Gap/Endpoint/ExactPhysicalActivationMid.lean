module

public import Gap.Endpoint.ExactPhysicalActivationBase
public import Gap.Endpoint.BaseMarkerProfileHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

private def obstacleProfileCost (a M ε c C U D : ℝ) : ℝ :=
  D*(1/(16*a^6)+3/(16*a^7)+1/(8*a^7))*
    ((M^4)^2+(32*M^4/(ε*c))*massConstant C+(M^4)^2*U)

private theorem obstacleProfileCost_nonneg {a M ε c C U D : ℝ}
    (ha : 0 < a) (_hM : 0 ≤ M) (hε : 0 < ε) (hc : 0 < c) (hC : 0 < C)
    (hU : 0 ≤ U) (hD : 0 ≤ D) :
    0 ≤ obstacleProfileCost a M ε c C U D := by
  unfold obstacleProfileCost massConstant
  positivity

/-- Midpoint of the original activation proof, containing its literal
moving-band, base-obstacle and base-resolvent factors. The broader
auxiliary test only supplies the heat estimate for the base resolvent. -/
theorem actual_exact_base_factors_heat
    {c ci di Di Ci C a a₀ b m R : ℝ}
    (hc : 0 < c) (hci : c < ci) (hdi : ci < di) (hii : di ≤ Di) (hDi : Di < Ci) (hCi : Ci < C)
    (ha : 0 < a) (ha₀ : 0 < a₀) {φ ψ ψ₀ θ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφB : ∀ x, φ x ∈ Icc 0 1) (hφS : ∀ y ∉ Icc di Di, φ y = 0)
    (hψ : ContDiff ℝ 2 ψ) (hψC : HasCompactSupport ψ)
    (hψB : ∀ x, ψ x ∈ Icc 0 1) (hψZ : ∀ x ≤ b+a, ψ x = 0)
    (hψ₀ : ContDiff ℝ 2 ψ₀) (hψ₀C : HasCompactSupport ψ₀)
    (hψ₀B : ∀ x, ψ₀ x ∈ Icc 0 1) (hψ₀Z : ∀ x ≤ b+a₀, ψ₀ x = 0)
    (hψ₀O : ∀ x ∈ Icc (b+a) R, ψ₀ x = 1)
    (hθ : ContDiff ℝ 2 θ) (hθC : HasCompactSupport θ)
    (hm : 0 < m) (hθB : ∀ x, θ x ∈ Icc 0 1) (hθ₀ : ∀ x ≤ m, θ x = 0) :
    ∃ cost : ℝ → ℝ → ℝ → ℝ,
      (∀ {M ε q : ℝ}, 0 ≤ M → 0 < ε → 0 < q → 0 ≤ cost M ε q) ∧
      ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι) {i : ι},
        i ∈ Q.indices → (Q.component i).ε ≤ 1 → (Q.component i).b = b → (Q.component i).M ≤ R →
        (∀ᵐ y ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q y| ≤ (Q.component i).M) →
        ∀ {T t : ℝ}, (B : Transport.Range Q c C T) → t ∈ Ioc 0 T →
          let O := Q.component i
          let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
          let input := resolvedClippedInput p (2*O.b) O.u
          let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm input
          ∃ w : PhysicalCutoff n,
            w.value = (fun y => φ (Q.scale t y/s)*ψ (roundH2Value O.u y)*θ (roundH2Value F y)) ∧
            (∀ᵐ y ∂round n, w.value y ≠ 0 → y ∈ centralBand di Di s Q.scale t ∧
              b+a ≤ roundH2Value O.u y ∧ m ≤ roundH2Value F y ∧ Q.c i*a^4 ≤ Q.weight y) ∧
            ∀ x, ‖x‖ = Real.sqrt n →
              positiveHeatPrimitive n t w.derivativeSource x ≤ ENNReal.ofReal (cost O.M O.ε (Q.c i)) := by
  obtain ⟨G,hG,U,hU,D,hD,hBase⟩ := actual_exact_band_obstacle_heat hc (hci.trans hdi) hii (hDi.trans hCi) ha hφ hφB hφS hψ hψC hψB hψZ
  obtain ⟨G₀,hG₀,U₀,hU₀,D₀,hD₀,B₁,hB₁,hMarker⟩ := actual_base_marker_profile_heat hc hci hdi hii hDi hCi ha₀ hψ₀ hψ₀C hψ₀B hψ₀Z hψ₀O
    hθ hθC hm hθ₀
  let C_base M ε q := 3*(G+obstacleProfileCost a M ε q C U D)
  let C_marker M ε q := B₁*(M^2+(4*M^2/(ε/2*(q*a₀^4)))*massConstant C+
    M^2*(14*(3*(G₀+obstacleProfileCost a₀ M ε q C U₀ D₀))))
  let cost M ε q := 3*(C_base M ε q+C_marker M ε q)
  have hC := hc.trans (hci.trans (hdi.trans (hii.trans_lt (hDi.trans hCi))))
  have hBaseCost {M ε q : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hq : 0 < q) : 0 ≤ C_base M ε q := by
    have hO := obstacleProfileCost_nonneg ha hM hε hq hC hU hD
    unfold C_base
    positivity
  have hMarkerCost {M ε q : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hq : 0 < q) : 0 ≤ C_marker M ε q := by
    have hO := obstacleProfileCost_nonneg ha₀ hM hε hq hC hU₀ hD₀
    unfold C_marker massConstant
    positivity
  refine ⟨cost,fun hM hε hq => mul_nonneg (by norm_num) (add_nonneg (hBaseCost hM hε hq)
    (hMarkerCost hM hε hq)),?_⟩
  intro n ρ A hn p h s ι Q i hi hε hOb hOR hX T t B ht
  let O := Q.component i
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let F := (weightedGraphShift hn p h.1.continuous (mul_pos (half_pos O.ε_pos) B.hs)).symm
    (resolvedClippedInput p (2*O.b) O.u)
  let S := centralBand di Di s Q.scale t ∩ {y | b+a ≤ roundH2Value O.u y}
  let z := PhysicalCutoff.ofGraphProfile hn F hθ hθC hθB
  obtain ⟨w,hw,hwSupp,hwHeat⟩ := hBase Q hi hε hOb hX B ht
  have hS : MeasurableSet S := (band_measurable Q B.hs.le di Di t).inter
    (measurableSet_le measurable_const (Lp.stronglyMeasurable (roundH2Value O.u)).measurable)
  refine ⟨w.mul hn z,funext fun y => by change w.value y*θ (roundH2Value F y) = _; rw [hw],?_,?_⟩
  · filter_upwards [hwSupp] with y hy hN
    have hW : w.value y ≠ 0 := fun hz => hN (by change w.value y*z.value y = 0; rw [hz,zero_mul])
    have hZ : z.value y ≠ 0 := fun hz => hN (by change w.value y*z.value y = 0; rw [hz,mul_zero])
    have hF₀ : m ≤ roundH2Value F y := by
      by_contra! hF
      exact hZ (hθ₀ _ hF.le)
    exact ⟨(hy hW).1,(hy hW).2.1,hF₀,(hy hW).2.2⟩
  · intro x hx
    have hWsd : ∀ᵐ y ∂round n, w.value y ≠ 0 → y ∈ S :=
      hwSupp.mono fun _ hy hz => ⟨(hy hz).1,(hy hz).2.1⟩
    exact PhysicalCutoff.mul_heat_budget hn w z hx (hBaseCost O.M_nonneg O.ε_pos (Q.positive i hi))
      (hMarkerCost O.M_nonneg O.ε_pos (Q.positive i hi)) hS hWsd (hwHeat x hx)
      (hMarker Q hi hε hOb hOR hX B ht x hx)

end YauGap.Endpoint
