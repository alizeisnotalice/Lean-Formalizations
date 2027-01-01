module

public import Gap.Angular.LocalCurlCostOfTraces
public import Gap.Angular.CommonComponentTraces

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The localized curl of each real common obstacle component satisfies the
first source estimate of (M10), with the same common band and its true three
energy densities. The cutoff acts on the distribution through its test. -/
theorem actual_common_component_curl_on_band (hn₂ : 2 ≤ n)
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {i : ι} (hi : i ∈ Q.indices) {bnd : ℝ} (hbnd : 0 ≤ bnd)
    (hε₁ : (Q.component i).ε ≤ 1) (hb : 0 < (Q.component i).b)
    (hq₀ : weightedH2Value p (Q.component i).q ≠ 0)
    (hXq : ∀ᵐ x ∂weighted ρ, |weightedH2X p h.1.continuous s (Q.component i).q x| ≤ (Q.component i).M)
    (y : RoundDomain n) :
    let O := Q.component i
    let W := O.weight
    let T₀ x := ρ x • complement A x
    let Z x := s • roundH2Hess y x+weightedH2Value p O.q x • T₀ x
    let E x := obstacleRelativeEnergy O.b p A O.u x+
      O.b⁻¹^2*O.M^4*⟪A x (roundH2Gradient O.q x),roundH2Gradient O.q x⟫_ℝ
    ∃ D ≥ 0, ∃ P : smoothTensorLTwoSpace n,
      (P : Lp (TensorCoordinates n) 2 (round n)) =ᵐ[round n] (fun x ↦ W x • tensorCoordinates (T₀ x)) ∧
      ∀ {c C R : ℝ}, Transport.Range Q c C R →
      ∀ {t G : ℝ}, t ∈ Ioc 0 R → t ≤ 1 → 0 ≤ G → G*Real.sqrt t ≤ bnd →
      let S := centralBand c C s Q.scale t
      let J := (∫ x in S,hsSq (Z x) ∂round n)+s^2*t*(∫ x in S,‖roundH2Gradient y x‖^2 ∂round n)+
        s*(∫ x in S,E x ∂weighted ρ)
      ∀ {χ ζ : Amb n → ℝ}, ∀ hχ : ContDiff ℝ ∞ χ, ContDiff ℝ ∞ ζ →
      (∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1) →
      (∀ x, ‖x‖ = Real.sqrt n → ‖gradS χ x‖ ≤ G) →
      (∀ x, ‖x‖ = Real.sqrt n → |ζ x| ≤ 1) →
      (∀ x ∉ S, χ x = 0) → (∀ x ∉ S, ζ x = 0) → (∀ x, ζ x*χ x = χ x) →
      (∀ x, ‖x‖ = Real.sqrt n → χ x • gradS ζ x = 0) →
      ∀ F : SmoothRankThreeFields n, TangentRankThree F.val →
      (curlAgainstSmooth hn (hχ.smul (smoothRankThree F)) P)^2 ≤
        D*(1+C)*J*‖rankThreeSobolevJet n t F‖^2 := by
  let O := Q.component i
  let K := Components.traceConstant 1/(Q.c i)
  have hK : 0 ≤ K := div_nonneg (Components.traceConstant_nonneg (by norm_num)) (Q.positive i hi).le
  obtain ⟨D,hD,hBound⟩ := local_weak_curl_cost_of_traces O.ε_pos hε₁ hb O.M_nonneg hbnd hK
  obtain ⟨P,hP,hB⟩ := hBound n hn₂ ρ A p h s hs O.u O.q y O.source_bound hXq hq₀ O.obstacle_eq
  refine ⟨D,hD,P,hP,?_⟩
  intro c C R B t G ht ht₁ hG hGg
  have hC : 0 ≤ C := B.hc.le.trans B.hcc
  obtain ⟨hScalar,hTensor⟩ := common_component_traces B ht ht₁ hi
  dsimp only
  intro χ ζ hχ hζ hχ₀ hχ₁ hζ₀ hχS hζS hVal hGrad F hFT
  exact hB ht.1 ht₁ hG hGg hC _ (Transport.band_measurable Q B.hs.le c C t) hScalar hTensor
    hχ hζ hχ₀ hχ₁ hζ₀ hχS hζS hVal hGrad F hFT

end YauGap.Geometry
