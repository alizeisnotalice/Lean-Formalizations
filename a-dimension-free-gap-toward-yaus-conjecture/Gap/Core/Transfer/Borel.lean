module
public import Gap.Core.Transfer.InstantJoint
public import Gap.Core.Measure.WeakKernel

/-! # Joint Borel integration for the time-dependent rotation law -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open ProbabilityTheory

theorem tensor_law_measurable (hn : 0 < n) :
    Measurable (fun t : ℝ => tensorHeatLaw n hn t.toNNReal) :=
  measurable_law_of_weak _ fun _ hf => (tensorHeatLaw_integral_continuous hn hf).measurable

theorem rotation_integral_measurable (hn : 0 < n) {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t : X → ℝ} (ht : Measurable t)
    {q : X × TensorRotationGroup n → E} (hq : StronglyMeasurable q) :
    StronglyMeasurable (fun x => ∫ g, q (x,g) ∂tensorHeatLaw n hn (t x).toNNReal) := by
  let μ : Kernel X (TensorRotationGroup n) := ⟨fun x => tensorHeatLaw n hn (t x).toNNReal,
    (tensor_law_measurable hn).comp ht⟩
  have : IsMarkovKernel μ := ⟨fun x => tensorHeatLaw_probability hn _⟩
  exact hq.integral_kernel_prod_right' (κ := μ)

end YauGap.Transfer
