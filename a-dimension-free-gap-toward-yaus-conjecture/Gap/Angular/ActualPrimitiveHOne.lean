module

public import Gap.Angular.ActualPrimitiveJetApprox
public import Gap.Angular.UniformVolumeHOne
public import Gap.Angular.WeakSobolevGreen
public import Gap.Moving.ActualPotentialWeakLaplacian

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Uniform approximation for the physical moving primitive normalized by its
positive charge scale. -/
theorem actual_normalized_primitive_uniform_jet_approx (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) {δ : ℝ} (hδ : 0 < δ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |scalePrimitive v t x/s-f x| ≤ δ ∧
        ‖s⁻¹ • scalePrimitiveGradient v t x-gradS f x‖ ≤ δ := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  obtain ⟨f,hf,hx⟩ := actual_primitive_uniform_jet_approx hn p h hs hε hb hM u q hq hq₀ hu ht htU
    (mul_pos hs hδ)
  change ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ _
  have hg : ContDiff ℝ ∞ (s⁻¹ • f) := by
    change ContDiff ℝ ∞ (fun x ↦ s⁻¹ • f x)
    exact hf.const_smul s⁻¹
  refine ⟨s⁻¹ • f,hg,fun x hxR ↦ ⟨?_,?_⟩⟩
  · change |scalePrimitive v t x/s-s⁻¹*f x| ≤ δ
    rw [show scalePrimitive v t x/s-s⁻¹*f x = s⁻¹*(scalePrimitive v t x-f x) by ring,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left (hx x hxR).1 (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel_left₀ hs.ne' δ)
  · rw [gradS_smul _ hf,Pi.smul_apply,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left (hx x hxR).2 (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel_left₀ hs.ne' δ)

/-- The normalized moving primitive is in the actual volume first-order graph. -/
theorem actual_normalized_primitive_HOne (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    VolumeHOne (fun x ↦ scalePrimitive v t x/s) (fun x ↦ s⁻¹ • scalePrimitiveGradient v t x) := by
  apply volumeHOne_of_uniform_jet_approx
  exact fun _ hδ ↦ actual_normalized_primitive_uniform_jet_approx hn p h hs hε hb hM u q hq hq₀ hu ht htU hδ

/-- Green's formula with one smooth and one weak first-order volume test. -/
theorem round_green_smooth_HOne (hn : 0 < n) {F : Amb n → ℝ} {G : Amb n → Amb n}
    (h : VolumeHOne F G) {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ x, F x*(-lapS g x) ∂round n) = ∫ x,⟪G x,gradS g x⟫_ℝ ∂round n := by
  let q := smoothRoundH2 (round n) (round_support n) g hg
  have hq : roundH2Gradient q =ᵐ[round n] gradS g :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous).coeFn_toLp
  have hLap : roundH2D n q =ᵐ[round n] fun x ↦ -lapS g x := roundH2D_smooth_ae hg
  calc
    _ = ∫ x, roundH2D n q x * F x ∂round n := integral_congr_ae (hLap.mono fun x hx ↦ by
      change F x * -lapS g x = roundH2D n q x * F x
      rw [hx,mul_comm])
    _ = ∫ x, ⟪roundH2Gradient q x,G x⟫_ℝ ∂round n := round_graph_green_HOne hn q h
    _ = _ := integral_congr_ae (hq.mono fun x hx ↦ by
      change ⟪roundH2Gradient q x,G x⟫_ℝ = ⟪G x,gradS g x⟫_ℝ
      rw [hx,real_inner_comm])

end YauGap.Geometry
