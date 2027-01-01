module
public import Gap.Core.Rough.Summed
public import Gap.Core.Components.Smooth

/-! # A common Borel representative with exact band support -/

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

structure BorelBand (S : CommonPhysicalSources hn p h s ι)
    (c C T : ℝ) (Y g : ℝ → Amb n → ℝ) : Prop where
  meas : Measurable (Function.uncurry g)
  supp : ∀ t x, x ∉ centralBand c C s S.scale t → g t x = 0
  rep : ∀ᵐ t ∂logTime T, g t =ᵐ[weighted ρ] Y t

include B in
theorem borel_exists (hm : AEStronglyMeasurable (Function.uncurry Y)
    ((logTime T).prod (weighted ρ))) (hb : centralSource S c C T Y) :
    ∃ g, BorelBand S c C T Y g := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let v := hm.mk (Function.uncurry Y)
  let I := {q : ℝ × Amb n | q.2 ∈ centralBand c C s S.scale q.1}
  have hv := S.scale_joint_measurable B.hs.le
  have hi : MeasurableSet I :=
    (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
  refine ⟨Function.curry (I.indicator v),hm.stronglyMeasurable_mk.measurable.indicator hi,?_,?_⟩
  · intro t x hx
    exact indicator_of_notMem (show (t,x) ∉ I from hx) v
  · filter_upwards [Measure.ae_ae_of_ae_prod hm.ae_eq_mk,hb] with t ht hb'
    filter_upwards [ht,hb'] with x hx hbx
    change I.indicator v (t,x) = Y t x
    by_cases he : (t,x) ∈ I
    · rw [indicator_of_mem he]
      exact hx.symm
    · rw [indicator_of_notMem he,hbx he]

theorem BorelBand.project (hG : BorelBand S c C T Y g) (r : ℝ) :
    projected s r T ρ g = projected s r T ρ Y := by
  funext x
  unfold projected
  exact congrArg (fun z : ℝ => s⁻¹ • z)
    (integral_congr_ae (hG.rep.mono fun t ht => heat_congr ht (r*t) x))

end YauGap.Rough
