module
public import Gap.Core.Rough.Borel

/-! # Converting the extended inverse-weight integral on its finite domain -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Recovery YauGap.Endpoint YauGap.Comparison
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {S : CommonPhysicalSources hn p h s ι}
  {Y g : ℝ → Amb n → ℝ}
  (B : Transport.Range S c C T)
open YauGap.Transport

theorem BorelBand.total (hG : BorelBand S c C T Y g) : sourceCost S T g = sourceCost S T Y :=
  lintegral_congr_ae (hG.rep.mono fun _ ht => lintegral_congr_ae (ht.mono fun x hx =>
    congrArg (fun z : ℝ => ‖z‖ₑ^2/ENNReal.ofReal (S.weight x)) hx))

def ratio (S : CommonPhysicalSources hn p h s ι) (g : ℝ → Amb n → ℝ) (q : ℝ × Amb n) : ℝ :=
  (g q.1 q.2)^2 / S.weight q.2

include B in
theorem BorelBand.vanish (hG : BorelBand S c C T Y g) (hi : sourceCost S T Y ≠ ⊤) :
    vanishes S T g := by
  filter_upwards [ratio_finite S B.hs hG.meas.aestronglyMeasurable
    (hG.total.trans_ne hi)] with t ht
  filter_upwards [ht] with x hx
  intro he
  have h := (inverse_weight ((S.weight_bounded B.hs.le).1 x) _ hx).1
  rw [he,zero_smul] at h
  exact h.symm

include B in
theorem BorelBand.cost (hG : BorelBand S c C T Y g) (hi : sourceCost S T Y ≠ ⊤) :
    Integrable (ratio S g) ((logTime T).prod (weighted ρ)) ∧
      (∫ q, ratio S g q ∂(logTime T).prod (weighted ρ)) = (sourceCost S T Y).toReal := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hw := S.weight_bounded B.hs.le
  have hW : AEMeasurable (fun q : ℝ × Amb n => S.weight q.2) ((logTime T).prod (weighted ρ)) :=
    hw.2.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm : AEMeasurable (ratio S g) ((logTime T).prod (weighted ρ)) :=
    (hG.meas.pow_const (2:ℕ)).aemeasurable.div hW
  have hp : 0 ≤ᵐ[(logTime T).prod (weighted ρ)] ratio S g :=
    ae_of_all _ fun q => div_nonneg (sq_nonneg _) (hw.1 q.2)
  have he : (∫⁻ q, ENNReal.ofReal (ratio S g q) ∂(logTime T).prod (weighted ρ)) =
      sourceCost S T Y := by
    rw [lintegral_prod _ hm.ennreal_ofReal,← hG.total,cost_real S B.hs (hG.vanish B hi)]
    simp only [ratio,Real.norm_eq_abs,sq_abs]
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
    (lt_top_iff_ne_top.mpr (he.trans_ne hi))⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable,he]

end YauGap.Rough
