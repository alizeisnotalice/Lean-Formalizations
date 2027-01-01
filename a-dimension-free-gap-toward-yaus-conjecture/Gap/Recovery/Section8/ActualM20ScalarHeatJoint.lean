module
public import Gap.Core.Transport.Representative
public import Gap.Recovery.Section8.ActualM20NearResidence
@[expose] public noncomputable section
namespace YauGap.Transport
open MeasureTheory Filter Set Geometry Selection Moving Recovery Endpoint Comparison Transfer Heat
open scoped ENNReal ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000 in
theorem M20_scalar_heat_joint {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)(r:ℝ){Y:ℝ→Amb n→ℝ}
    (hY:Measurable (Function.uncurry Y)):
    Measurable (fun q:ℝ×Amb n=>integrateHeat (r*q.1) (weighted ρ) (Y q.1) q.2):=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let D(q:((ℝ×Amb n)×ℝ)×Amb n):ℝ:=kernel n q.1.2 q.1.1.2 q.2 *Y q.1.1.1 q.2
  have hD:Measurable D:=(Transfer.kernel_measurable measurable_fst.snd measurable_fst.fst.snd measurable_snd).mul
    (hY.comp (measurable_fst.fst.fst.prodMk measurable_snd))
  let U(q:(ℝ×Amb n)×ℝ):ℝ:=∫y,D (q,y)∂τ
  have hU:Measurable U:=hD.stronglyMeasurable.integral_prod_right'.measurable
  let I: Set ((ℝ×Amb n)×ℝ):={q | q.2∈Ioo 0 (r*q.1.1)}
  have hI:MeasurableSet I:=(measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst.fst))
  have hEq(q:ℝ×Amb n):integrateHeat (r*q.1) τ (Y q.1) q.2=∫l,I.indicator U (q,l):=by
    unfold integrateHeat
    rw [←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply ae_of_all
    intro l
    by_cases hl:l∈Ioo 0 (r*q.1)
    · rw [indicator_of_mem hl]; dsimp only; rw [indicator_of_mem (show (q,l)∈I from hl)]
      rfl
    · rw [indicator_of_notMem hl]; dsimp only; rw [indicator_of_notMem (show (q,l)∉I from hl)]
  rw [show (fun q:ℝ×Amb n=>integrateHeat (r*q.1) (weighted ρ) (Y q.1) q.2)=(fun q=>∫l,I.indicator U (q,l)) from funext hEq]
  exact (hU.indicator hI).stronglyMeasurable.integral_prod_right'.measurable

variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{s c C T:ℝ}{ι:Type*}
  {S:CommonPhysicalSources hn p pair s ι}
theorem M20_near_heat_joint (B:Range S c C T)(r L:ℝ){Y:ℝ→Amb n→ℝ}(hY:Measurable (Function.uncurry Y)):
    Measurable (fun q:ℝ×Amb n=>(M20NearTimes S c C L q.2).indicator
      (fun t=>integrateHeat (r*t) (weighted ρ) (Y t) q.2) q.1):=by
  have hV:=S.scale_joint_measurable B.hs.le
  have hD:Measurable (fun q:ℝ×Amb n=>distBand c C s S.scale q.1 q.2):=by
    unfold distBand logBandDistance
    have h:=Real.measurable_log.comp hV
    exact measurable_const.max ((measurable_const.sub h).max (h.sub measurable_const))
  let I: Set (ℝ×Amb n):={q | distBand c C s S.scale q.1 q.2≤L}
  have hI:MeasurableSet I:=measurableSet_le hD measurable_const
  have hEq:(fun q:ℝ×Amb n=>(M20NearTimes S c C L q.2).indicator (fun t=>integrateHeat (r*t) (weighted ρ) (Y t) q.2) q.1)=
    I.indicator (fun q=>integrateHeat (r*q.1) (weighted ρ) (Y q.1) q.2):=by
    funext q
    by_cases h:distBand c C s S.scale q.1 q.2≤L <;> simp [M20NearTimes,I,h]
  rw [hEq]
  exact (M20_scalar_heat_joint pair r hY).indicator hI
end YauGap.Transport
