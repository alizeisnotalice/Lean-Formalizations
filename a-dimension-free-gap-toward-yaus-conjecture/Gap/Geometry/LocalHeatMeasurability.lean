module

public import Gap.Geometry.LocalTensorPrimitives
public import Gap.Core.Transfer.Measurable
public import Gap.Core.Measure.ParamIntegral

/-! # Joint Borel measurability of common-time tensor heat primitives -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Interval
namespace YauGap.Geometry
open YauGap.Selection
variable {n : ℕ} {X : Type*} [MeasurableSpace X]

theorem rankThreePullback_joint_smooth :
    ContDiff ℝ ∞ (fun p : End n × RankThree n => rankThreePullback p.1 p.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hE (i : Fin (n+2)) : ContDiff ℝ ∞ (fun p : End n × RankThree n => p.1 (e i)) :=
    contDiff_fst.clm_apply contDiff_const
  apply contDiff_euclidean.mpr
  rintro ⟨i,j,k⟩
  change ContDiff ℝ ∞ (fun p : End n × RankThree n =>
    rankThreePair p.2 (p.1 (e i)) (p.1 (e j)) (p.1 (e k)))
  exact rankThreePair_contDiff contDiff_snd (hE i) (hE j) (hE k)

theorem moving_rankThree (hn : 0 < n) {l : X → ℝ} {x : X → Amb n}
    (hl : Measurable l) (hx : Measurable x)
    {V : X → Amb n → RankThree n} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun r => rankThreeRotationHeat hn (l r).toNNReal (V r) (x r)) := by
  have hm : Continuous (fun z : TensorRotationGroup n × Amb n => (z.1 : End n) z.2) :=
    (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
  have ha : Measurable (fun p : X × TensorRotationGroup n => (p.2 : End n) (x p.1)) :=
    hm.measurable.comp (measurable_snd.prodMk (hx.comp measurable_fst))
  have hg : Measurable (fun p : X × TensorRotationGroup n => (p.2 : End n)) :=
    measurable_subtypeVal.comp measurable_snd
  have h := rankThreePullback_joint_smooth (n := n)
  exact (Transfer.rotation_integral_measurable hn hl
    (h.continuous.measurable.comp (hg.prodMk (hV.comp (measurable_fst.prodMk ha)))).stronglyMeasurable).measurable

theorem rankThree_primitive_measurable (hn : 0 < n) {L : X → ℝ} (hL : Measurable L)
    (h0 : ∀ r, 0 ≤ L r) {V : X → Amb n → RankThree n} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun q : X × Amb n => (∫ a in 0..L q.1, rankThreeRotationHeat hn a.toNNReal (V q.1) q.2)) := by
  let G (q : X × Amb n) (a : ℝ) := rankThreeRotationHeat hn a.toNNReal (V q.1) q.2
  have hm : Measurable (Function.uncurry G) := by
    apply moving_rankThree hn (V := fun q : (X × Amb n) × ℝ => V q.1.1)
      measurable_snd (measurable_snd.comp measurable_fst)
    exact hV.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact (measurable_primitive hm.stronglyMeasurable (hL.comp measurable_fst)
    (fun q => h0 q.1)).measurable

theorem tensor_primitive_measurable (hn : 0 < n) {L : X → ℝ} (hL : Measurable L)
    (h0 : ∀ r, 0 ≤ L r) {V : X → Amb n → End n} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun q : X × Amb n => (∫ a in 0..L q.1, tensorRotationHeat hn a.toNNReal (V q.1) q.2)) := by
  let G (q : X × Amb n) (a : ℝ) := tensorRotationHeat hn a.toNNReal (V q.1) q.2
  have hm : Measurable (Function.uncurry G) := by
    apply Transfer.moving_tensor hn (V := fun q : (X × Amb n) × ℝ => V q.1.1)
      measurable_snd (measurable_snd.comp measurable_fst)
    exact hV.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact (measurable_primitive hm.stronglyMeasurable (hL.comp measurable_fst)
    (fun q => h0 q.1)).measurable

end YauGap.Geometry
