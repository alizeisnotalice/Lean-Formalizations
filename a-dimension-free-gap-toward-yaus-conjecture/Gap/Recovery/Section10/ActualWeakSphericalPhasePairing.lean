module

public import Gap.Recovery.Section10.ActualWeakPhasePairing
public import Gap.Recovery.Section10.ActualWeakPhaseSourceEquation

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Borel multipliers bounded by one on the true sphere need no false
continuity hypothesis: actual spherical kernel is integrable and the
multipliers preserve this integrability. -/
theorem integrable_actual_heat_bdd_multiplier {n : ℕ}(hn:0<n){t:ℝ}(ht:0<t)
    (μ ν:Measure (Amb n))[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (hμ:∀ᵐx∂μ,‖x‖=Real.sqrt n)(hν:∀ᵐy∂ν,‖y‖=Real.sqrt n)
    {F:Amb n×Amb n→ℝ}(hF:Measurable F)(hFB:∀x,|F x|≤1):
    Integrable (fun p:Amb n×Amb n=>kernel n t p.1 p.2*F p) (μ.prod ν):=by
  have hK:=integrable_round_product μ ν hμ hν (kernel_smooth hn ht).continuous
  apply hK.mul_bdd hF.aestronglyMeasurable (c:=1)
  exact Eventually.of_forall fun p=>by rw [Real.norm_eq_abs];exact hFB p

/-- Exact real P32 scalar-product identity, now for the constructed round
heat and the true weak H1 marker, and actual measurable phase source. -/
theorem weak_actual_round_oscillatory_heat_pairing {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (hPair : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) (u marker amplitude : Amb n → ℝ)
    (Lreal Limag : RoundDomain n) (Dreal Dimag : Amb n → Amb n)
    (frequency s : ℝ)
    (hu : Measurable u) (huB : ∀ x, |u x| ≤ 1)
    (hm : Measurable marker) (hmB : ∀ x, |marker x| ≤ 1) (ha : Measurable amplitude)
    (hR : VolumeHOne (fun x=>marker x*Real.cos (frequency*amplitude x)) Dreal)
    (hI : VolumeHOne (fun x=>marker x*Real.sin (frequency*amplitude x)) Dimag)
    (hEquationReal : ∀ᵐ x ∂round n,
      s * roundH2D n Lreal x = ρ x * (u x * Real.cos (frequency * amplitude x)) -
        ∫ y, kernel n t x y * u y * Real.cos (frequency * amplitude y) ∂weighted ρ)
    (hEquationImag : ∀ᵐ x ∂round n,
      s * roundH2D n Limag x = ρ x * (u x * Real.sin (frequency * amplitude x)) -
        ∫ y, kernel n t x y * u y * Real.sin (frequency * amplitude y) ∂weighted ρ) :
    s * ((∫ x, ⟪roundH2Gradient Lreal x,Dreal x⟫_ℝ ∂round n) +
      ∫ x, ⟪roundH2Gradient Limag x,Dimag x⟫_ℝ ∂round n) =
      ∫ y, ∫ x, kernel n t x y * markerPhase (u y) (marker y) (marker x) frequency
        (amplitude x - amplitude y) ∂round n ∂weighted ρ := by
  let _ : IsProbabilityMeasure (weighted ρ) := hPair.2.2.1.1
  have hτ := hPair.2.2.1.2.1
  have hcos:Measurable (fun x=>Real.cos (frequency*amplitude x)):=
    Real.continuous_cos.measurable.comp (ha.const_mul frequency)
  have hsin:Measurable (fun x=>Real.sin (frequency*amplitude x)):=
    Real.continuous_sin.measurable.comp (ha.const_mul frequency)
  refine weak_round_oscillatory_heat_pairing hn hPair (kernel n t) u marker amplitude
    Lreal Limag Dreal Dimag frequency s hu huB hm hmB ha hR hI ?_ ?_ ?_ ?_
    hEquationReal hEquationImag
  · filter_upwards [hτ] with y hy
    simp_rw [kernel_symm t _ y]
    exact kernel_mass hn ht hy
  · let F (p:Amb n×Amb n):ℝ := (marker p.1*Real.cos (frequency*amplitude p.1))*
         (u p.2 * Real.cos (frequency*amplitude p.2))
    have hF : Measurable F := ((hm.mul hcos).comp measurable_fst).mul
      ((hu.mul hcos).comp measurable_snd)
    have hFB (p:Amb n×Amb n): |F p|≤1 := by
      dsimp [F]
      rw [abs_mul,abs_mul,abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (hmB _) (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_one₀ (huB _) (abs_nonneg _) (Real.abs_cos_le_one _))
    apply (integrable_actual_heat_bdd_multiplier hn ht (round n) (weighted ρ)
      (round_support n) hτ hF hFB).congr
    exact Eventually.of_forall fun x=>by dsimp [F];ring
  · let F (p:Amb n×Amb n):ℝ := (marker p.1*Real.sin (frequency*amplitude p.1))*
         (u p.2 * Real.sin (frequency*amplitude p.2))
    have hF : Measurable F := ((hm.mul hsin).comp measurable_fst).mul
      ((hu.mul hsin).comp measurable_snd)
    have hFB (p:Amb n×Amb n): |F p|≤1 := by
      dsimp [F]
      rw [abs_mul,abs_mul,abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (hmB _) (abs_nonneg _) (Real.abs_sin_le_one _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_one₀ (huB _) (abs_nonneg _) (Real.abs_sin_le_one _))
    apply (integrable_actual_heat_bdd_multiplier hn ht (round n) (weighted ρ)
      (round_support n) hτ hF hFB).congr
    exact Eventually.of_forall fun x=>by dsimp [F];ring
  · let F (p:Amb n×Amb n):ℝ:=u p.1*marker p.1
    have hF:Measurable F:=(hu.mul hm).comp measurable_fst
    have hFB (p:Amb n×Amb n):|F p|≤1:=by
      dsimp [F];rw [abs_mul];exact mul_le_one₀ (huB _) (abs_nonneg _) (hmB _)
    apply (integrable_actual_heat_bdd_multiplier hn ht (weighted ρ) (round n)
      hτ (round_support n) hF hFB).congr
    exact Eventually.of_forall fun x=>by dsimp [F];rw [kernel_symm];ring

end YauGap.Recovery
