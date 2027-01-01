module

public import Gap.Endpoint.BoundedPhysicalMajorant
public import Gap.Endpoint.WeakMajorantResponse
public import Gap.Endpoint.WeakMarkerLaplacian

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal

/-- The reciprocal tests have the same uniform costs for the literal
positive majorant in the five-factor activation. Boundedness of the
three input responses is used only for the graph calculus. -/
theorem actual_majorant_reciprocal_tests {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) {s : ℝ} (hs : 0 < s)
    (a b c : RoundDomain n)
    (hab : weightedH2X p h.1.continuous s a = weightedH2Value p b)
    (hbc : weightedH2X p h.1.continuous s b = weightedH2Value p c)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ᵐ x ∂weighted ρ, |weightedH2Value p a x| ≤ B)
    (hb : ∀ᵐ x ∂weighted ρ, |weightedH2Value p b x| ≤ B)
    (hc : ∀ᵐ x ∂weighted ρ, |weightedH2Value p c x| ≤ B)
    {q : Amb n → ℝ} {dq : Amb n → Amb n}
    (hq : VolumeHOne q dq) {N : ℝ} (hN : 0 ≤ N) (hqB : ∀ᵐ x ∂round n, |q x| ≤ N) :
    let M := actualAmplitudeMajorant hn p h hs a b c
    let F := ∫ x, ρ x*q x^2/s ∂round n
    let G := ∫ x, ‖dq x‖^2 ∂round n
    (∫ x, q x^2*‖roundH2Gradient M x‖^2/(roundH2Value M x)^2 ∂round n) ≤ 2*F+4*G ∧
    (∫ x, q x^2*‖roundH2Gradient a x‖^2/(roundH2Value M x)^2 ∂round n) ≤ 18*F+40*G := by
  let V := weightedH2Value p
  let U (u : RoundDomain n) := roundH2Value u
  let X := weightedH2X p h.1.continuous s
  let M := actualAmplitudeMajorant hn p h hs a b c
  let μ := round n
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hValues (u : RoundDomain n) : V u =ᵐ[μ] U u := hAC.ae_le (p.volumeToWeighted_ae (U u))
  have hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x := (round_support n).mono fun x hx => (h.2.2.2 x hx).1.le
  have hOrder := actualAmplitudeMajorant_order hn p h hs a b c hab hbc
  have hMajor : ∀ᵐ x ∂μ, |U a x|+|U b x| ≤ U M x := by
    filter_upwards [hAC.ae_le hOrder.1,hValues a,hValues b,hValues M] with x hx ha hb hm
    rwa [← ha,← hb,← hm]
  have hLapM : ∀ᵐ x ∂μ, -(ρ x*U M x) ≤ s*roundH2D n M x := by
    filter_upwards [hAC.ae_le hOrder.2, hValues M, hρ, weightedH2X_volume_charge p h s M]
      with x hx hv hρx hD
    have hp := mul_le_mul_of_nonneg_left hx hρx
    change ρ x*(-V M x) ≤ ρ x*X M x at hp
    rw [hv,hD] at hp
    simpa only [mul_neg] using hp
  have hLapa : ∀ᵐ x ∂μ, s*roundH2D n a x = ρ x*U b x := by
    filter_upwards [hValues b,weightedH2X_volume_charge p h s a] with x hv hD
    rw [← hD,← hv,hab]
  have hBound := actual_majorant_bounded_away_from_zero hn p h hs a b c ha hb hc
  have hLog := weak_round_majorant_log_gradient hn hs h.1.continuous M hN hBound hq hqB hLapM
  have hResp := weak_round_majorant_response_gradient hn hs h.1.continuous M a b
    (by positivity : 0 ≤ 1+6*B) hN hBound hq hqB hρ hMajor hLapa
  exact ⟨hLog,by linarith only [hLog,hResp]⟩

end YauGap.Endpoint
