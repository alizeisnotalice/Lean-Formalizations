module
public import Gap.Core.RankOne.Local
public import Gap.Core.Measure.ParamIntegral
public import Gap.Core.Measure.Directional
public import Gap.Core.Transfer.Measurable

/-! # Joint measurability of a time-dependent heat primitive -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {X : Type*} [MeasurableSpace X] {l : X → ℝ} {x : X → Amb n}

theorem moving_vector (hn : 0 < n) (hl : Measurable l) (hx : Measurable x)
    {V : X → Amb n → Amb n} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun r => vectorRotationHeat hn (l r).toNNReal (V r) (x r)) := by
  have hm : Continuous (fun z : TensorRotationGroup n × Amb n => (z.1 : End n) z.2) :=
    (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
  have ha : Measurable (fun p : X × TensorRotationGroup n => (p.2 : End n) (x p.1)) :=
    hm.measurable.comp (measurable_snd.prodMk (hx.comp measurable_fst))
  have hs : Continuous (fun z : TensorRotationGroup n × Amb n => (star z.1 : End n) z.2) :=
    ((ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp
      (continuous_subtypeVal.comp continuous_fst)).clm_apply continuous_snd
  have hr : Measurable (fun p : X × TensorRotationGroup n => rotateVector p.2 (V p.1) (x p.1)) :=
    hs.measurable.comp (measurable_snd.prodMk (hV.comp (measurable_fst.prodMk ha)))
  exact (Transfer.rotation_integral_measurable hn hl hr.stronglyMeasurable).measurable

theorem primitive_measurable (hn : 0 < n) {L : X → ℝ} (hL : Measurable L)
    (h0 : ∀ t, 0 ≤ L t) {F : X → Amb n → Amb n} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun q : X × Amb n => primitive hn (L q.1) (F q.1) q.2) := by
  let G (q : X × Amb n) (a : ℝ) := vectorRotationHeat hn a.toNNReal (F q.1) q.2
  have hm : Measurable (Function.uncurry G) := by
    apply moving_vector hn (V := fun q : (X × Amb n) × ℝ => F q.1.1)
      measurable_snd (measurable_snd.comp measurable_fst)
    exact hF.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact (measurable_primitive hm.stronglyMeasurable (hL.comp measurable_fst)
    (fun q => h0 q.1)).measurable

end YauGap.RankOne
