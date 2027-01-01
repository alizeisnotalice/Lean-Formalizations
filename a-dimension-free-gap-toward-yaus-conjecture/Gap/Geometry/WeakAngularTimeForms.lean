module

public import Gap.Geometry.WeakAngularHeatPairs

/-! # The two continuous bilinear forms in the physical integrated angular identity -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def weakAngularBoundary (h : SmoothPair ρ A) (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ]
    (u v : AngularVolumeJet n) : ℝ :=
  angularScalarPair μ (angularScalarSource h u) (angularScalarSource h v)-
    angularTensorPair μ (angularTensorSource h u) (angularTensorSource h v)

def weakAngularTimeForm (h : SmoothPair ρ A) (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ]
    (u v : AngularVolumeJet n) : ℝ :=
  (1/2 : ℝ)*angularRankThreePair μ (angularCurlSource h u) (angularCurlSource h v)+
  angularVectorPair μ (angularCurrentSource h u) (angularCurrentSource h v)-
  angularVectorPair μ (angularCurrentSource h u) (angularGradientSource h v)-
  angularVectorPair μ (angularCurrentSource h v) (angularGradientSource h u)+
  (((n : ℝ)+1)/n)*(angularTensorPair μ (angularTensorSource h u) (angularTensorSource h v)-
    angularScalarPair μ (angularScalarSource h u) (angularScalarSource h v)/((n : ℝ)+1))

theorem weakAngularBoundary_continuous (h : SmoothPair ρ A)
    (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] :
    Continuous (Function.uncurry (weakAngularBoundary h μ)) := by
  exact (((angularScalarPair μ).continuous.comp ((angularScalarSource_continuous h).comp continuous_fst)).clm_apply
    ((angularScalarSource_continuous h).comp continuous_snd)).sub
    (((angularTensorPair μ).continuous.comp ((angularTensorSource_continuous h).comp continuous_fst)).clm_apply
      ((angularTensorSource_continuous h).comp continuous_snd))

theorem weakAngularTimeForm_continuous (h : SmoothPair ρ A)
    (μ : Measure (TensorRotationGroup n)) [IsFiniteMeasure μ] :
    Continuous (Function.uncurry (weakAngularTimeForm h μ)) := by
  let a := angularScalarSource_continuous h
  let b := angularTensorSource_continuous h
  let c := angularCurlSource_continuous h
  let d := angularCurrentSource_continuous h
  let g := angularGradientSource_continuous h
  exact
    ((((((angularRankThreePair μ).continuous.comp (c.comp continuous_fst)).clm_apply
      (c.comp continuous_snd)).const_mul (1/2)).add
      (((angularVectorPair μ).continuous.comp (d.comp continuous_fst)).clm_apply (d.comp continuous_snd))).sub
      (((angularVectorPair μ).continuous.comp (d.comp continuous_fst)).clm_apply (g.comp continuous_snd))).sub
      (((angularVectorPair μ).continuous.comp (d.comp continuous_snd)).clm_apply (g.comp continuous_fst))
    |>.add ((((angularTensorPair μ).continuous.comp (b.comp continuous_fst)).clm_apply (b.comp continuous_snd)).sub
      ((((angularScalarPair μ).continuous.comp (a.comp continuous_fst)).clm_apply (a.comp continuous_snd)).div_const _)
      |>.const_mul _)

set_option maxHeartbeats 1450000 in
theorem weakAngularTimeForm_interval (hn : 0 < n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0 ≤ t)
    (u v : AngularVolumeJet n) :
    weakAngularTimeForm h (rotationTimeMixture hn 0 t) u v =
      ∫ r in 0..t,weakAngularTimeForm h (tensorHeatLaw n hn (Real.toNNReal r)) u v := by
  let μ r := tensorHeatLaw n hn (Real.toNNReal r)
  let C r := angularRankThreePair (μ r) (angularCurlSource h u) (angularCurlSource h v)
  let W r := angularVectorPair (μ r) (angularCurrentSource h u) (angularCurrentSource h v)
  let X r := angularVectorPair (μ r) (angularCurrentSource h u) (angularGradientSource h v)
  let Y r := angularVectorPair (μ r) (angularCurrentSource h v) (angularGradientSource h u)
  let T r := angularTensorPair (μ r) (angularTensorSource h u) (angularTensorSource h v)
  let P r := angularScalarPair (μ r) (angularScalarSource h u) (angularScalarSource h v)
  have hC : IntervalIntegrable C volume 0 t :=
    weakRotationVolumePair_interval_integrable hn ht angularRankThreeAction angularRankThreeAction_continuous.measurable
      angularRankThreeAction_isometry _ _
  have hW : IntervalIntegrable W volume 0 t :=
    weakRotationVolumePair_interval_integrable hn ht angularVectorAction angularVectorAction_continuous.measurable
      angularVectorAction_isometry _ _
  have hX : IntervalIntegrable X volume 0 t :=
    weakRotationVolumePair_interval_integrable hn ht angularVectorAction angularVectorAction_continuous.measurable
      angularVectorAction_isometry _ _
  have hY : IntervalIntegrable Y volume 0 t :=
    weakRotationVolumePair_interval_integrable hn ht angularVectorAction angularVectorAction_continuous.measurable
      angularVectorAction_isometry _ _
  have hT : IntervalIntegrable T volume 0 t :=
    weakRotationVolumePair_interval_integrable hn ht angularTensorAction angularTensorAction_continuous.measurable
      angularTensorAction_isometry _ _
  have hP : IntervalIntegrable P volume 0 t :=
    weakRotationVolumePair_interval_integrable hn ht angularScalarAction angularScalarAction_continuous.measurable
      angularScalarAction_isometry _ _
  unfold weakAngularTimeForm angularRankThreePair angularVectorPair angularTensorPair angularScalarPair
  repeat rw [weakRotationVolumePair_interval hn ht]
  change (1/2 : ℝ)*(∫ r in 0..t,C r)+(∫ r in 0..t,W r)-(∫ r in 0..t,X r)-(∫ r in 0..t,Y r)+
      (((n : ℝ)+1)/n)*((∫ r in 0..t,T r)-(∫ r in 0..t,P r)/((n : ℝ)+1)) =
    ∫ r in 0..t,(1/2 : ℝ)*C r+W r-X r-Y r+(((n : ℝ)+1)/n)*(T r-P r/((n : ℝ)+1))
  let Q := (n:ℝ)+1
  rw [intervalIntegral.integral_add ((((hC.const_mul (1/2:ℝ)).add hW).sub hX).sub hY)
    ((hT.sub (hP.div_const Q)).const_mul _),
    intervalIntegral.integral_sub (((hC.const_mul (1/2:ℝ)).add hW).sub hX) hY,
    intervalIntegral.integral_sub ((hC.const_mul (1/2:ℝ)).add hW) hX,
    intervalIntegral.integral_add (hC.const_mul (1/2:ℝ)) hW,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hT (hP.div_const _),
    intervalIntegral.integral_div]

end YauGap.Geometry
