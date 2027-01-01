module
public import Gap.Core.Transport.Ratio

/-! # Representation of arbitrary measurable physical sources by their density -/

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

omit [CompleteSpace E] in
theorem ratio_exists (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hb : centralSource S c C T Y) (hi : sourceCost S T Y ≠ ⊤) :
    ∃ v : ℝ × Amb n → E, StronglyMeasurable v ∧ Represents S c C T Y v ∧
      (∫⁻ q, ‖v q‖ₑ^2 ∂(logTime T).prod S.law) = sourceCost S T Y := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let : IsFiniteMeasure S.law := law_finite S hs.le
  have hw := S.weight_bounded hs.le
  have hW : AEMeasurable (fun q : ℝ × Amb n => S.weight q.2) ((logTime T).prod (weighted ρ)) :=
    hw.2.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  let g (q : ℝ × Amb n) := (S.weight q.2)⁻¹ • Y q.1 q.2
  have hg : AEStronglyMeasurable g ((logTime T).prod (weighted ρ)) :=
    hW.inv.aestronglyMeasurable.smul hY
  let v := hg.mk g
  have hv : StronglyMeasurable v := hg.stronglyMeasurable_mk
  have hq : ∀ᵐ t ∂logTime T, ∀ᵐ y ∂weighted ρ,
      S.weight y • v (t,y) = Y t y ∧
      ENNReal.ofReal (S.weight y) * ‖v (t,y)‖ₑ^2 =
        ‖Y t y‖ₑ^2 / ENNReal.ofReal (S.weight y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hg.ae_eq_mk,ratio_finite S hs hY hi] with t he hf
    filter_upwards [he,hf] with y hy hy'
    rw [show v (t,y) = (S.weight y)⁻¹ • Y t y from hy.symm]
    exact inverse_weight (hw.1 y) _ hy'
  refine ⟨v,hv,?_,?_⟩
  · filter_upwards [hq,hb] with t ht hbt
    filter_upwards [ht,hbt] with y hy hby
    unfold supportedSource
    by_cases hmem : y ∈ centralBand c C s S.scale t
    · rw [indicator_of_mem hmem,hy.1]
    · rw [indicator_of_notMem hmem,hby hmem]
  · rw [lintegral_prod _ (hv.eNorm.pow_const (2 : ℕ)).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hq] with t ht
    have hm : StronglyMeasurable (fun y => v (t,y)) :=
      hv.comp_measurable (measurable_const.prodMk measurable_id)
    unfold CommonPhysicalSources.law
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.2.1.aemeasurable.ennreal_ofReal
      (hm.eNorm.pow_const (2 : ℕ)).aemeasurable]
    exact lintegral_congr_ae (ht.mono fun x hx => hx.2)

include B in
/-- The trace term in (M:20), in its stronger squared-exponent form. -/
theorem M20_trace (hr : r ∈ Ioc 0 1)
    (hY : AEStronglyMeasurable (Function.uncurry Y) ((logTime T).prod (weighted ρ)))
    (hb : centralSource S c C T Y) (hi : sourceCost S T Y ≠ ⊤) :
    (∀ᵐ x ∂S.law, Integrable (fun t => integrateHeat (r*t) (weighted ρ) (Y t) x) (logTime T)) ∧
    (∫⁻ x, ‖projected s r T ρ Y x‖ₑ^2 ∂S.law) ≤
      ENNReal.ofReal (transportConstant C*residence c C*r^(2*gainExponent)) * sourceCost S T Y := by
  obtain ⟨v,hv,hy,he⟩ := ratio_exists S B.hs hY hb hi
  have hf := ne_of_eq_of_ne he hi
  rw [← he]
  exact ⟨(projected_eq B hr hv hf hy).mono fun _ hx => hx.1,summed_square B hr hv hf hy⟩

end YauGap.Transport
