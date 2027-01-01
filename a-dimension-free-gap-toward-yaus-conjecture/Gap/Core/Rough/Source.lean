module
public import Gap.Core.Rough.Cost

/-! # From measure classes to simultaneous physical slices -/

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

theorem BorelBand.slices (hG : BorelBand S c C T Y g) (t : ℝ) : Measurable (g t) :=
  hG.meas.comp (measurable_const.prodMk measurable_id)

include B in
theorem BorelBand.source (hG : BorelBand S c C T Y g) (hi : sourceCost S T Y ≠ ⊤) :
    ∀ᵐ t ∂logTime T, Source S c C t (g t) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  filter_upwards [hG.vanish B hi,(hG.cost B hi).1.prod_right_ae] with t hz ht
  exact ⟨hG.slices t,fun x _ => hG.supp t x,hz,ht⟩

include B in
theorem BorelBand.time_cost (hG : BorelBand S c C T Y g) (hi : sourceCost S T Y ≠ ⊤) :
    Integrable (fun t => Components.cost S (g t)) (logTime T) ∧
    (∫ t, Components.cost S (g t) ∂logTime T) = (sourceCost S T Y).toReal := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  obtain ⟨hi',he⟩ := hG.cost B hi
  exact ⟨hi'.integral_prod_left,(integral_prod _ hi').symm.trans he⟩

theorem ae_ticks {P : ℝ → Prop} (hT : 0 < T) (hp : ∀ᵐ t ∂logTime T, P t) :
    ∀ᵐ a ∂ticks T, P (Real.exp a) := by
  rw [time_map hT] at hp
  exact ae_of_ae_map Real.measurable_exp.aemeasurable hp

def input (ρ : Amb n → ℝ) (g : ℝ → Amb n → ℝ) (q : ℝ × Amb n) := ρ q.2*g (Real.exp q.1) q.2

theorem BorelBand.input_meas (hG : BorelBand S c C T Y g) : Measurable (input ρ g) :=
  (h.1.continuous.measurable.comp measurable_snd).mul (hG.meas.comp
    ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd))

include B in
theorem BorelBand.near (hG : BorelBand S c C T Y g) :
    Near (commonMovingHeatLevel S B.hs) (radius c C) T (input ρ g) := by
  filter_upwards with q
  intro hq
  have hx : q.2 ∉ centralBand c C s S.scale (Real.exp q.1) :=
    fun hx => not_lt_of_ge (support_radius B hx) hq
  rw [input,hG.supp _ _ hx,mul_zero]

end YauGap.Rough
