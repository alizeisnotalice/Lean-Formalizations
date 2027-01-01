module
public import Gap.Core.Transport.Kernel

/-! # Band truncation of the positive heat primitive and its two marginals -/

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

theorem law_support (S : CommonPhysicalSources hn p h s ι) :
    ∀ᵐ y ∂S.law, ‖y‖ = Real.sqrt n :=
  (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1

theorem law_finite (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) : IsFiniteMeasure S.law := by
  obtain ⟨W,hW,_,he⟩ := exists_common_density S hs
  rw [← he]
  exact ((rho_charge p h).mul hW).finite

def localKernel (s c C r : ℝ) (v : ℝ → Amb n → ℝ) (t : ℝ) (x y : Amb n) :=
  (centralBand c C s v t).indicator (primitiveKernel (r*t) x) y

theorem band_measurable (S : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) (c C t : ℝ) :
    MeasurableSet (centralBand c C s S.scale t) := by
  have hv := slice_measurable (v := S.scale) (S.scale_joint_measurable hs) t
  exact (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)

theorem local_measurable {X : Type*} [MeasurableSpace X] {v : ℝ → Amb n → ℝ}
    {t : X → ℝ} {x y : X → Amb n} (s c C r : ℝ) (hv : Measurable (Function.uncurry v))
    (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun j => localKernel s c C r v (t j) (x j) (y j)) := by
  let I := {j | c*s ≤ v (t j) (y j) ∧ v (t j) (y j) ≤ C*s}
  have hq : Measurable (fun j => v (t j) (y j)) := hv.comp (ht.prodMk hy)
  have hI : MeasurableSet I := (measurableSet_le measurable_const hq).inter
    (measurableSet_le hq measurable_const)
  exact (primitive_measurable (measurable_const.mul ht) hx hy).indicator hI

end YauGap.Transport
