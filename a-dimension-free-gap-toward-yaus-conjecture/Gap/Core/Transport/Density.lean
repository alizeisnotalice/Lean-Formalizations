module
public import Gap.Core.Transport.Vector
public import Gap.Core.Transport.RowColumn

/-! # Identification of transported heat with the physical weighted density -/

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

theorem law_integral (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s) (v : Amb n → E) :
    (∫ y, v y ∂S.law) = ∫ y, S.weight y • v y ∂weighted ρ := by
  have hw := S.weight_bounded hs.le
  unfold CommonPhysicalSources.law
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.2.1.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hw.1 _)]

def supportedSource (S : CommonPhysicalSources hn p h s ι) (c C t : ℝ)
    (v : Amb n → E) (y : Amb n) :=
  (centralBand c C s S.scale t).indicator (fun z => S.weight z • v z) y

theorem convert_at (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    (c C r t : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {v : Amb n → E} (hv : StronglyMeasurable v)
    (hi : Schur.action S.law (localKernel s c C r S.scale t) (fun y => ‖v y‖ₑ) x < ⊤) :
    integrateHeat (r*t) (weighted ρ) (supportedSource S c C t v) x =
      Schur.transform S.law (localKernel s c C r S.scale t) v x := by
  let : IsFiniteMeasure S.law := law_finite S hs.le
  let I := centralBand c C s S.scale t
  have hI : MeasurableSet I := band_measurable S hs.le _ _ _
  have ha : (∫⁻ y in I, primitiveKernel (r*t) x y * ‖v y‖ₑ ∂S.law) < ⊤ := by
    rw [← lintegral_indicator hI]
    apply lt_of_le_of_lt _ hi
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ I
    · simp only [le_refl,indicator_of_mem hy,localKernel,show centralBand c C s S.scale t = I from rfl]
    · simp [indicator_of_notMem hy]
  have he : integrateHeat (r*t) (weighted ρ) (supportedSource S c C t v) x =
      integrateHeat (r*t) (S.law.restrict I) v x := by
    apply integral_congr_ae
    filter_upwards with l
    rw [← integral_indicator hI,law_integral S hs]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ I
    · simp only [supportedSource,show centralBand c C s S.scale t = I from rfl,indicator_of_mem hy]
      exact smul_comm _ _ _
    · simp [supportedSource,show centralBand c C s S.scale t = I from rfl,hy]
  rw [he,heat_eq hn (ae_restrict_of_ae (law_support S)) _ hx hv ha,← integral_indicator hI]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ I <;>
    simp [localKernel,show centralBand c C s S.scale t = I from rfl,hy]

end YauGap.Transport
