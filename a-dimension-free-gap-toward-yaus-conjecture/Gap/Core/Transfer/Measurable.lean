module
public import Gap.Core.Transfer.Borel

/-! # Measurability of the physical angular observables with moving weights -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat

variable {X : Type*} [MeasurableSpace X] {l : X → ℝ} {x a : X → Amb n}
  {q : X → Amb n → ℝ}

theorem kernel_measurable (hl : Measurable l) {y : X → Amb n}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun r => kernel n (l r) (x r) (y r)) := by
  have hC : Measurable (fun r => coord (x r) (y r)) :=
    (coord_pair_smooth n).continuous.measurable.comp (hx.prodMk hy)
  apply Measurable.tsum
  exact fun j => (term_continuous n 0 0 j).measurable.comp (hl.prodMk hC)

theorem moving_scalar (hn : 0 < n) (hl : Measurable l) (hx : Measurable x)
    (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => scalarRotationHeat hn (l r).toNNReal (q r) (x r)) := by
  have ha : Measurable (fun p : X × TensorRotationGroup n => (p.2 : End n) (x p.1)) := by
    have hm : Continuous (fun z : TensorRotationGroup n × Amb n => (z.1 : End n) z.2) :=
      (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
    exact hm.measurable.comp (measurable_snd.prodMk (hx.comp measurable_fst))
  exact (rotation_integral_measurable hn hl
    (hq.comp (measurable_fst.prodMk ha)).stronglyMeasurable).measurable

theorem moving_tensor (hn : 0 < n) (hl : Measurable l) (hx : Measurable x)
    {V : X → Amb n → End n} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun r => tensorRotationHeat hn (l r).toNNReal (V r) (x r)) := by
  have hm : Continuous (fun z : TensorRotationGroup n × Amb n => (z.1 : End n) z.2) :=
    (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
  have ha : Measurable (fun p : X × TensorRotationGroup n => (p.2 : End n) (x p.1)) :=
    hm.measurable.comp (measurable_snd.prodMk (hx.comp measurable_fst))
  have hg : Measurable (fun p : X × TensorRotationGroup n => (p.2 : End n)) :=
    measurable_subtypeVal.comp measurable_snd
  have hs := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.measurable.comp hg
  exact (rotation_integral_measurable hn hl
    ((hs.mul (hV.comp (measurable_fst.prodMk ha))).mul hg).stronglyMeasurable).measurable

end YauGap.Transfer
