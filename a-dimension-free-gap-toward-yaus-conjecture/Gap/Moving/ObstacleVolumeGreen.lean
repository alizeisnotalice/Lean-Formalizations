module

public import Gap.Moving.ObstacleVolumePointwise
public import Gap.Endpoint.WeakRoundChain

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace YauGap.Moving

open YauGap.Selection YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Identify every graph charge with the concrete volume Laplacian and the
physical density on the sphere. -/
theorem weightedH2X_ae_round (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    (s : ℝ) (u : RoundDomain n) :
    weightedH2X p hρ s u =ᵐ[round n] fun x => (s/ρ x)*roundH2D n u x := by
  let k := fun x => (p.positiveExtension x)⁻¹
  have hk : Continuous k :=
    (p.continuous_positiveExtension hρ).inv₀ (fun x => (p.positiveExtension_pos x).ne')
  let D := roundH2D n u
  let X := roundMul (round_support n) k hk (s • D)
  have hV := (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (p.volumeToWeighted_ae X)
  change weightedH2X p hρ s u =ᵐ[round n] X at hV
  refine hV.trans ?_
  filter_upwards [roundMul_ae (round_support n) hk (s • D), Lp.coeFn_smul s D,
    p.positiveExtension_ae] with x h₁ h₂ h₃
  change X x = _
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul]
  change (p.positiveExtension x)⁻¹*(s*D x) = (s/ρ x)*D x
  rw [h₃]
  ring

/-- The physical weak positive round Laplacian of the bounded quartic
obstacle on the round graph. -/
def obstacleRoundExpression (b : ℝ) (u : RoundDomain n) (x : Amb n) : ℝ :=
  4*posPow 3 (roundH2Value u x-b)*roundH2D n u x -
    12*posPow 2 (roundH2Value u x-b)*‖roundH2Gradient u x‖^2

theorem obstacleVolumeExpression_ae_round (b s : ℝ) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) :
    obstacleVolumeExpression b s p h u =ᵐ[round n] fun x => (s/ρ x)*obstacleRoundExpression b u x := by
  have hV := (Measure.absolutelyContinuous_of_le_smul p.le_weighted) (p.volumeToWeighted_ae (roundH2Value u))
  filter_upwards [hV,weightedH2X_ae_round p h.1.continuous s u] with x hv hX
  change weightedH2Value p u x = roundH2Value u x at hv
  rw [obstacleVolumeExpression,obstacleRoundExpression,hv,hX]
  ring

/-- The volume weak Green identity holds for the same quartic and any
smooth ambient test, with no contact boundary term. -/
theorem obstacle_round_weakGreen (hn : 0 < n) (u : RoundDomain n) (b B : ℝ)
    (hu : ∀ᵐ x ∂round n, roundH2Value u x < B)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, obstacleWeight b (roundH2Value u) x * (-lapS g x) ∂round n) =
      ∫ x, obstacleRoundExpression b u x * g x ∂round n := by
  let U := roundH2Value u
  let D := roundH2D n u
  let G := roundH2Gradient u
  let φ := cappedQuartic b B
  have h := Endpoint.weak_round_chain_C2 hn u hg (cappedQuartic_contDiff b B) (cappedQuartic_support b B)
  have h₀ : (∫ x, φ (U x) * (-lapS g x) ∂round n) =
      ∫ x, obstacleWeight b U x * (-lapS g x) ∂round n := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [show φ (U x) = _ from (cappedQuartic_jet_eq hx).1]
    rfl
  have h₁ : (∫ x, deriv φ (U x) * D x * g x ∂round n) =
      ∫ x, 4*posPow 3 (U x-b)*D x*g x ∂round n := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [show deriv φ (U x) = _ from (cappedQuartic_jet_eq hx).2.1]
  have h₂ : (∫ x, deriv (deriv φ) (U x) * ‖G x‖^2 * g x ∂round n) =
      ∫ x, 12*posPow 2 (U x-b)*‖G x‖^2*g x ∂round n := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [show deriv (deriv φ) (U x) = _ from (cappedQuartic_jet_eq hx).2.2]
  have hW : Integrable (obstacleRoundExpression b u) (round n) := by
    let ρ₁ : Amb n → ℝ := fun _ => 1
    let p : RoundDensityBounds ρ₁ := ⟨1,1,zero_lt_one,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    have hμ : weighted ρ₁ = round n := YauGap.Selection.weighted_one_eq_round n
    have hθ : weighted ρ₁ ≪ round n := by rw [hμ]
    have hθ' : round n ≪ weighted ρ₁ := by rw [hμ]
    have hV : weightedH2Value p u =ᵐ[weighted ρ₁] U := p.volumeToWeighted_ae U
    have hub : ∀ᵐ x ∂weighted ρ₁, weightedH2Value p u x ≤ B := by
      filter_upwards [hθ hu,hV] with x hx hv
      rw [hv]
      exact hx.le
    let : IsProbabilityMeasure (weighted ρ₁) := hμ ▸ round_probability n
    have hD : Integrable D (weighted ρ₁) := by rw [hμ]; exact (Lp.memLp D).integrable (by norm_num)
    have hG : Integrable (fun x => ‖G x‖^2) (weighted ρ₁) := by
      rw [hμ]
      exact (Lp.memLp G).integrable_norm_pow (by norm_num)
    have hI := (obstacle_posPow_integrable_mul p u b B hub 3 4 hD).sub
      (obstacle_posPow_integrable_mul p u b B hub 2 12 hG)
    have he : Integrable (obstacleRoundExpression b u) (weighted ρ₁) := by
      apply hI.congr
      filter_upwards [hV] with x hx
      simp only [Pi.sub_apply,obstacleRoundExpression,U,D,G] at hx ⊢
      rw [hx]
    rwa [hμ] at he
  obtain ⟨Cb,hCb⟩ := norm_ae_bounded_round (round_support n) hg.continuous.continuousOn
  have hI₁ : Integrable (fun x => 4*posPow 3 (U x-b)*D x*g x) (round n) := by
    let ρ₁ : Amb n → ℝ := fun _ => 1
    let p : RoundDensityBounds ρ₁ := ⟨1,1,zero_lt_one,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    have hμ : weighted ρ₁ = round n := YauGap.Selection.weighted_one_eq_round n
    have hθ : weighted ρ₁ ≪ round n := by rw [hμ]
    have hθ' : round n ≪ weighted ρ₁ := by rw [hμ]
    have hV : weightedH2Value p u =ᵐ[weighted ρ₁] U := p.volumeToWeighted_ae U
    have hub : ∀ᵐ x ∂weighted ρ₁, weightedH2Value p u x ≤ B := by
      filter_upwards [hθ hu,hV] with x hx hv
      rw [hv]
      exact hx.le
    let : IsProbabilityMeasure (weighted ρ₁) := hμ ▸ round_probability n
    have hD : Integrable D (weighted ρ₁) := by rw [hμ]; exact (Lp.memLp D).integrable (by norm_num)
    have he := obstacle_posPow_integrable_mul p u b B hub 3 4 hD
    have he' : Integrable (fun x => 4*posPow 3 (U x-b)*D x) (weighted ρ₁) := by
      apply he.congr
      filter_upwards [hV] with x hx
      rw [hx]
    rw [hμ] at he'
    exact he'.mul_bdd hg.continuous.aestronglyMeasurable hCb
  have hI₂ : Integrable (fun x => 12*posPow 2 (U x-b)*‖G x‖^2*g x) (round n) := by
    apply (hI₁.sub (hW.mul_bdd hg.continuous.aestronglyMeasurable hCb)).congr
    exact ae_of_all _ fun x => by
      change _ - obstacleRoundExpression b u x * g x = _
      unfold obstacleRoundExpression
      dsimp only [U,D,G]
      ring
  change (∫ x, φ (U x)*(-lapS g x) ∂round n) =
    (∫ x, deriv φ (U x)*D x*g x ∂round n) -(∫ x, deriv (deriv φ) (U x)*‖G x‖^2*g x ∂round n) at h
  rw [h₀,h₁,h₂,← integral_sub hI₁ hI₂] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  unfold obstacleRoundExpression
  dsimp only [Pi.sub_apply,U,D,G]
  ring

/-- Weighted Green identity for the original (X) and the same quartic. -/
theorem obstacle_volume_weakGreen (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) (b B s : ℝ)
    (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x < B)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, obstacleWeight b (weightedH2Value p u) x * Xop s ρ g x ∂weighted ρ) =
      ∫ x, obstacleVolumeExpression b s p h u x * g x ∂weighted ρ := by
  let U := roundH2Value u
  let V := weightedH2Value p u
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hV : V =ᵐ[round n] U := hAC (p.volumeToWeighted_ae U)
  have hUb : ∀ᵐ x ∂round n, U x < B := by
    filter_upwards [hAC hu,hV] with x hx he
    exact he ▸ hx
  rw [weighted_integral_eq_mul h, weighted_integral_eq_mul h]
  have h₀ : (∫ x, ρ x * (obstacleWeight b V x * Xop s ρ g x) ∂round n) =
      s * ∫ x, obstacleWeight b U x * (-lapS g x) ∂round n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hV,round_support n] with x hx hR
    rw [show obstacleWeight b V x = obstacleWeight b U x by simp only [obstacleWeight,hx],Xop]
    field_simp [(h.2.2.2 x hR).1.ne']
  have h₁ : (∫ x, ρ x * (obstacleVolumeExpression b s p h u x * g x) ∂round n) =
      s * ∫ x, obstacleRoundExpression b u x * g x ∂round n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [obstacleVolumeExpression_ae_round b s p h u,round_support n] with x hx hR
    rw [hx]
    change ρ x*((s/ρ x)*obstacleRoundExpression b u x*g x) = _
    field_simp [(h.2.2.2 x hR).1.ne']
  change (∫ x, ρ x * (obstacleWeight b V x * Xop s ρ g x) ∂round n) =
    ∫ x, ρ x * (obstacleVolumeExpression b s p h u x * g x) ∂round n
  rw [h₀,h₁,obstacle_round_weakGreen hn u b B hUb hg]

end YauGap.Moving
