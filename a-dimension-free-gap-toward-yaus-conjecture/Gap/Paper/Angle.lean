module
public import Gap.Angular.ActualAngleComparison
public import Gap.Paper.AbsoluteDensity

/-! # Lemma 6.1. Comparison of the two angular integrals -/

@[expose] public noncomputable section
open MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.RoundNormal

variable {n : ℕ} {ρ F G : Amb n → ℝ} {A : Amb n → End n}

theorem weighted_integrability (h : SmoothPair ρ A) (hf : Integrable F (weighted ρ)) :
    Integrable (fun x => ρ x * F x) (round n) := by
  have hm := ENNReal.measurable_ofReal.comp h.1.continuous.measurable
  apply ((integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf).congr
  filter_upwards [round_support n] with x hx
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (h.2.2.2 x hx).1.le, smul_eq_mul]

theorem radial_mass (h : SmoothPair ρ A) (hf : MemLp F 2 (weighted ρ)) :
    Integrable (fun z => ρ (radial n z)*F (radial n z)^2) (Rotation.sphericalProbability (Amb n)) ∧
    (∫ z, ρ (radial n z)*F (radial n z)^2 ∂Rotation.sphericalProbability (Amb n)) =
      ∫ x, F x ^ 2 ∂weighted ρ := by
  have he := weighted_integrability h hf.integrable_sq
  rw [weighted_integral_eq_mul h]
  exact ⟨he.comp_measurable (continuous_radial n).measurable,
    (integral_map (continuous_radial n).measurable.aemeasurable he.aestronglyMeasurable).symm⟩

/-- In angular coordinates both arguments are pulled back by the same radial
dilation. Their squared norms use the original probability measure. -/
theorem lemma_6_1 (hn : 2 ≤ n) {t r κ : ℝ}
    (ht : 0 < t) (htr : t ≤ r^2) (hκ : 0 ≤ κ) (h : SmoothPair ρ A)
    (hK : ∀ u, 0 < u → u ≤ r^2 → ∀ y, ‖y‖ = Real.sqrt n →
      heatApply (kernel n) u ρ y ≤ κ / Real.sqrt u)
    (hmF : Measurable F) (hmG : Measurable G)
    (hF0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ F x) (hG0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ G x)
    (hFR : MemLp F 2 (weighted ρ)) (hGR : MemLp G 2 (weighted ρ)) :
    angularIHat n (by omega) ρ A t (F ∘ radial n) (G ∘ radial n) ≤
      2 * angularI n (by omega) ρ A t (F ∘ radial n) (G ∘ radial n) +
      2880 * κ * Real.sqrt t * Real.sqrt (∫ x, F x ^ 2 ∂weighted ρ) *
        Real.sqrt (∫ x, G x ^ 2 ∂weighted ρ) := by
  obtain ⟨hf,hf'⟩ := radial_mass h hFR
  obtain ⟨hg,hg'⟩ := radial_mass h hGR
  rw [← hf',← hg']
  refine rotation_to_bivector_comparison hn ht htr hκ h ?_ _ _
    (hmF.comp (continuous_radial n).measurable) (hmG.comp (continuous_radial n).measurable)
    (fun z => hF0 _ (norm_radial z)) (fun z => hG0 _ (norm_radial z)) hf hg
  intro u hu hur y hy
  simpa only [heatApply,ite_eq_right hu.ne'] using hK u hu hur y hy

end YauGap.Paper
