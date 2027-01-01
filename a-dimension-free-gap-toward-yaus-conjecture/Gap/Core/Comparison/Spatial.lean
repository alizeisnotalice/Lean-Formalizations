module
public import Gap.Core.Comparison.WedgeError

/-! # Positive spacetime comparison with the same spatial measure -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal

def spatial (μ : Measure (Amb n)) (T : ℝ) (J : ℝ → Amb n → ℝ) :=
  ∫⁻ t, (∫⁻ x, ENNReal.ofReal (J t x) ∂μ) ∂logTime T

theorem spatial_bound {Ω : Measure (Amb n)} [SFinite Ω] {T : ℝ}
    {L R E : ℝ → Amb n → ℝ} (hE : Measurable (Function.uncurry E))
    (hp : ∀ᵐ t ∂logTime T, ∀ᵐ x ∂Ω, L t x ≤ 2*R t x + E t x) :
    spatial Ω T L ≤ 2*spatial Ω T R + spatial Ω T E := by
  have hm : Measurable (fun t => ∫⁻ x, ENNReal.ofReal (E t x) ∂Ω) :=
    hE.ennreal_ofReal.lintegral_prod_right'
  rw [spatial,spatial,spatial,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    ← lintegral_add_right _ hm]
  apply lintegral_mono_ae
  filter_upwards [hp] with t ht
  have he : Measurable (fun x => ENNReal.ofReal (E t x)) :=
    (slice_measurable hE t).ennreal_ofReal
  rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),← lintegral_add_right _ he]
  apply lintegral_mono_ae
  filter_upwards [ht] with x hx
  exact (ENNReal.ofReal_le_ofReal hx).trans (ENNReal.ofReal_add_le.trans_eq (by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]))

end YauGap.Comparison
