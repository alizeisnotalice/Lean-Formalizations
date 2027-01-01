module
public import Gap.Core.Transport.Local

/-! # Exact row and column controls for the heat primitive -/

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

theorem local_row (hs : 0 < s) (S : CommonPhysicalSources hn p h s ι) (c C r t : ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ y, localKernel s c C r S.scale t x y ∂S.law) =
      primitiveMass (S.law.restrict (centralBand c C s S.scale t)) r t x := by
  let : IsFiniteMeasure S.law := law_finite S hs.le
  unfold localKernel
  rw [lintegral_indicator (band_measurable S hs.le _ _ _)]
  exact primitive_row hn (ae_restrict_of_ae (law_support S)) r t hx

include B in
theorem local_col (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1)
    {y : Amb n} (hy : ‖y‖ = Real.sqrt n) :
    (∫⁻ x, localKernel s c C r S.scale t x y ∂S.law) ≤ ENNReal.ofReal (columnMass C s r) := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  by_cases hb : y ∈ centralBand c C s S.scale t
  · simp only [localKernel,indicator_of_mem hb,primitive_symm (r*t) _ y]
    exact (primitive_row hn (law_support S) r t hy).trans_le (B.column ht hr hy hb)
  · simp [localKernel,indicator_of_notMem hb]

include B in
theorem local_schur (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 1) :
    Schur.Bounds S.law S.law (localKernel s c C r S.scale t)
      (ENNReal.ofReal (spatialMass C s r)) (ENNReal.ofReal (columnMass C s r)) := by
  refine ⟨local_measurable s c C r (S.scale_joint_measurable B.hs.le) measurable_const
    measurable_fst measurable_snd,?_,?_⟩
  · exact (law_support S).mono fun x hx =>
      (local_row B.hs S c C r t hx).trans_le (B.row ht hr hx)
  · exact (law_support S).mono fun y hy => local_col B ht hr hy

def summedKernel (s c C r : ℝ) (v : ℝ → Amb n → ℝ) (x : Amb n) (q : ℝ × Amb n) :=
  localKernel s c C r v q.1 x q.2

theorem measurable_at {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : X → Y → Z} (h : Measurable (Function.uncurry f)) (x : X) : Measurable (f x) :=
  h.comp (measurable_const.prodMk measurable_id)

include B in
theorem summed_schur (hr : r ∈ Ioc 0 1) :
    Schur.Bounds S.law ((logTime T).prod S.law) (summedKernel s c C r S.scale)
      (ENNReal.ofReal (spatialMass C s r*residence c C)) (ENNReal.ofReal (columnMass C s r)) := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  have hm : Measurable (Function.uncurry (summedKernel s c C r S.scale)) :=
    local_measurable s c C r (S.scale_joint_measurable B.hs.le)
      (measurable_fst.comp measurable_snd) measurable_fst (measurable_snd.comp measurable_snd)
  refine ⟨hm,?_,?_⟩
  · filter_upwards [law_support S] with x hx
    have hx' : Measurable (summedKernel s c C r S.scale x) :=
      measurable_at hm x
    rw [lintegral_prod _ hx'.aemeasurable]
    unfold summedKernel
    simp_rw [local_row B.hs S c C r _ hx]
    exact M9 B hr hx
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_time T),
      Measure.quasiMeasurePreserving_snd.ae (law_support S)] with q ht hy
    exact local_col B ht hr hy

end YauGap.Transport
