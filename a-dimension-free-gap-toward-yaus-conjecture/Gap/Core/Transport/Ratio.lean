module
public import Gap.Core.Transport.Summed

/-! # Finite inverse-weight cost and behavior on the zero set -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v : ℝ × Amb n → E} {Y : ℝ → Amb n → E}

def sourceCost (S : CommonPhysicalSources hn p h s ι) (T : ℝ) (Y : ℝ → Amb n → E) :=
  ∫⁻ t, ∫⁻ y, ‖Y t y‖ₑ^2 / ENNReal.ofReal (S.weight y) ∂weighted ρ ∂logTime T

def centralSource (S : CommonPhysicalSources hn p h s ι) (c C T : ℝ)
    (Y : ℝ → Amb n → E) : Prop :=
  ∀ᵐ t ∂logTime T, ∀ᵐ y ∂weighted ρ, y ∉ centralBand c C s S.scale t → Y t y = 0

omit [CompleteSpace E] in
theorem inverse_weight {a : ℝ} (ha : 0 ≤ a) (z : E)
    (hz : ‖z‖ₑ^2 / ENNReal.ofReal a < ⊤) :
    a • (a⁻¹ • z) = z ∧
      ENNReal.ofReal a * ‖a⁻¹ • z‖ₑ^2 = ‖z‖ₑ^2 / ENNReal.ofReal a := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    have h0 : z = 0 := by
      by_contra hne
      exact hz.ne (ENNReal.div_eq_top_iff.mpr (Or.inl ⟨pow_ne_zero 2 (by simpa using hne), by simp⟩))
    simp [h0]
  refine ⟨smul_inv_smul₀ ha.ne' _,?_⟩
  rw [← ofReal_norm,← ofReal_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ a⁻¹ * ‖z‖),
    ← ENNReal.ofReal_mul ha.le,← ENNReal.ofReal_pow (norm_nonneg z),
    ← ENNReal.ofReal_div_of_pos ha]
  congr 1
  field_simp

omit [CompleteSpace E] in
theorem cost_measurable {Y : ℝ → Amb n → E} (hY :
    AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s) :
    AEMeasurable (fun q : ℝ × Amb n => ‖Y q.1 q.2‖ₑ^2 / ENNReal.ofReal (S.weight q.2))
      ((logTime T).prod (weighted ρ)) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hw := (S.weight_bounded hs.le).2.1.aemeasurable
  have hW : AEMeasurable (fun q : ℝ × Amb n => S.weight q.2) ((logTime T).prod (weighted ρ)) :=
    hw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact (hY.eNorm.pow_const (2 : ℕ)).div hW.ennreal_ofReal

omit [CompleteSpace E] in
theorem ratio_finite (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hi : sourceCost S T Y ≠ ⊤) :
    ∀ᵐ t ∂logTime T, ∀ᵐ y ∂weighted ρ, ‖Y t y‖ₑ^2 / ENNReal.ofReal (S.weight y) < ⊤ := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hm := cost_measurable hY S hs
  apply Measure.ae_ae_of_ae_prod (ae_lt_top' hm ?_)
  rw [lintegral_prod _ hm]
  exact hi

end YauGap.Transport
