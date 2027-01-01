module

public import Gap.Endpoint.MarkerHeatMultipliers
public import Gap.Endpoint.TangentMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal InnerProductSpace

/-- The physical (P:20) marker multiplier on actual tangent fields
for a shifted bounded charge. The charge shift and the second marker
regularization can be chosen independently. -/
theorem actual_marker_resolvent_multiplier {a : ℝ} (ha : 0 < a)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχC : HasCompactSupport χ)
    (hχB : ∀ y, χ y ∈ Icc 0 1) (hχ₀ : ∀ y ≤ a, χ y = 0) :
    ∃ C ≥ 0, ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      (p : RoundDensityBounds ρ) (h : SmoothPair ρ A) [IsFiniteMeasure (weighted ρ)]
      {s t δ M Hmass Hgrad : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1) (hδ : 0 < δ)
      (hM : 0 ≤ M) (hMass : 0 ≤ Hmass) (hGrad : 0 ≤ Hgrad)
      (F : RoundDomain n) (G : Lp ℝ 2 (weighted ρ))
      (hFB : ∀ᵐ y ∂round n, roundH2Value F y ∈ Icc 0 1)
      (hG : ∀ᵐ y ∂weighted ρ, G y ∈ Icc 0 M)
      (hFmass : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ρ y*(roundH2Value F y)^2/s) x ≤ ENNReal.ofReal Hmass)
      (hFgrad : ∀ᵐ x ∂round n,
        positiveHeatPrimitive n t (fun y => ‖roundH2Gradient F y‖^2) x ≤ ENNReal.ofReal Hgrad)
      {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
      (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0),
      let J := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm G
      (∫ x, (χ (roundH2Value F x))^2*‖roundH2Gradient J x‖^2*‖Y x‖^2 ∂round n) ≤
        3*(2*M*(M/δ)*(((a^2)⁻¹*Hmass)/(1-Real.exp (-1)))+
          8*M^2*((C^2*Hgrad)/(1-Real.exp (-1))+1)) * roundFieldCost n t Y := by
  obtain ⟨C,hC,hScalar⟩ := second_marker_cutoff_multiplier ha hχ hχC hχB hχ₀
  refine ⟨C,hC,?_⟩
  intro n hn ρ A p h _ s t δ M Hmass Hgrad hs ht ht₁ hδ hM hMass hGrad F G hFB hG hFmass hFgrad Y hY hTan
  let J := (weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm G
  let c := 2*M*(M/δ)*(((a^2)⁻¹*Hmass)/(1-Real.exp (-1)))+
          8*M^2*((C^2*Hgrad)/(1-Real.exp (-1))+1)
  let E x := (χ (roundH2Value F x))^2*‖roundH2Gradient J x‖^2
  have hβ : 0 < 1-Real.exp (-1) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc : 0 ≤ c := by unfold c; positivity
  have hE : Integrable E (round n) := by
    have hf : AEStronglyMeasurable (fun y => χ (roundH2Value F y)) (round n) :=
      (hχ.continuous.measurable.comp (Lp.stronglyMeasurable (roundH2Value F)).measurable).aestronglyMeasurable
    exact ((Lp.memLp (roundH2Gradient J)).integrable_norm_pow (p := 2) (by norm_num)).bdd_mul
      (hf.pow 2) (c := 1) (Eventually.of_forall fun y => by
        change ‖(χ (roundH2Value F y))^2‖ ≤ 1
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hχB _).1 (hχB _).2)
  have hρ₀ : ∀ᵐ y ∂round n, 0 ≤ ρ y := (round_support n).mono fun y hy => (h.2.2.2 y hy).1.le
  have hJ := (actual_resolvent_bounded_laplacian hn p h hs hδ G hG).2
  have hJB : ∀ᵐ y ∂round n, |roundH2Value J y| ≤ M := hJ.mono fun y hy => by
    change roundH2Value J y ∈ Icc 0 M ∧ |-(roundH2D n J y)| ≤ _ at hy
    rw [abs_of_nonneg hy.1.1]
    exact hy.1.2
  have hJL : ∀ᵐ y ∂round n, |roundH2D n J y| ≤ (M/δ)*ρ y/s := hJ.mono fun y hy => by
    change roundH2Value J y ∈ Icc 0 M ∧ |-(roundH2D n J y)| ≤ _ at hy
    simpa only [abs_neg] using hy.2
  exact round_integrable_multiplier_to_tangent hn ht ht₁ hc hE
    (fun q hq => hScalar hn h.1.continuous hs ht hM (div_nonneg hM hδ.le) hMass hGrad hρ₀ hq
      F J hFB hJB hJL hFmass hFgrad) hY hTan

end YauGap.Endpoint
