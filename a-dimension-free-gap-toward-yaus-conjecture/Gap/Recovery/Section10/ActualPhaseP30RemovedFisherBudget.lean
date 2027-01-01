module
public import Gap.Recovery.Section10.ActualPhaseP30RemovedFisher
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseSecondMarkerData
variable (S:ActualPhaseSecondMarkerData P δ C hδ)
set_option maxHeartbeats 1300000 in
theorem phaseRemovedD_fisher_row {φ:ℝ→ℝ}{D:ℝ}(hD:0≤D)(hd:∀v,|deriv φ v|≤D)
    (hSupport:∀v,4 < |v|→deriv φ v=0){ℓ:ℝ}(hℓ:0<ℓ)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    let ν:=responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k)
    (∫⁻ x,ENNReal.ofReal (weakFisherDensity (I k).A (S.enlargedValue i t) (S.phaseRemovedD φ ℓ i t) x)∂weighted (I k).ρ)≤
      ENNReal.ofReal (27*D^2)*
      (ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*
        (∫⁻x, ({x | |P.list.f i x|≤4 ∧ ℓ<localizedMajorValue (r:=r) (p:=p) (k:=k) i x}).indicator
          (fun x=>ENNReal.ofReal (S.F i (t,x))) x∂ν)):=by
  intro ν
  let τ:=weighted (I k).ρ
  let E x:=ENNReal.ofReal ⟪(I k).A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ
  let U: Set (Amb (I k).dim):={x | |P.list.f i x|≤4 ∧ ℓ<localizedMajorValue (r:=r) (p:=p) (k:=k) i x}
  let f x:=U.indicator (fun x=>ENNReal.ofReal (S.F i (t,x))) x
  have hE:Measurable E:=(((I k).pair.2.1.continuous.clm_apply (contDiff_gradS (r.smooth k).2.1).continuous).inner
      (contDiff_gradS (r.smooth k).2.1).continuous).measurable.ennreal_ofReal
  have hU:MeasurableSet U:=by
    change MeasurableSet ({x | |P.list.f i x|≤(4:ℝ)}∩{x | ℓ<localizedMajorValue (r:=r) (p:=p) (k:=k) i x})
    exact (measurableSet_le (P.list.f_smooth i).continuous.abs.measurable measurable_const).inter
      (measurableSet_lt measurable_const (by
      change Measurable ((amplitudeLevel i)⁻¹ • (roundH2Value (recoverySelectedMajorant I r p k):Amb (I k).dim→ℝ))
      exact measurable_const.smul (Lp.stronglyMeasurable _).measurable))
  have hf:Measurable f:=((S.fields i hi).1.ennreal_ofReal.comp (measurable_const.prodMk measurable_id)).indicator hU
  have hν:τ.withDensity E≤ν:=by
    rw [show ν=responseGradientLaw (I k).ρ (I k).A (r.s k) (r.a k) from rfl,
      responseGradientLaw_eq_tangent (I k).pair]
    exact Measure.le_add_right le_rfl
  have hSlice:(∫⁻x,E x*f x∂τ)≤∫⁻x,f x∂ν:=by
    change (∫⁻ x,(E*f) x∂τ)≤_
    rw [←lintegral_withDensity_eq_lintegral_mul _ hE hf]
    exact lintegral_mono' hν le_rfl
  refine (lintegral_mono_ae (g:=fun x=>ENNReal.ofReal (27*D^2)*(ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*(E x*f x))) ?_).trans ?_
  · filter_upwards [S.phaseRemovedD_fisher_bound hD hd hSupport hℓ i hi t] with x hx
    refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
    have hfx:ENNReal.ofReal (U.indicator (fun x=>S.F i (t,x)) x)=f x:=by
      by_cases h:x∈U
      · simp [f,Set.indicator_of_mem h]
      · simp [f,Set.indicator_of_notMem h]
    have hNon:0≤U.indicator (fun x=>S.F i (t,x)) x:=by
      by_cases h:x∈U
      · rw [Set.indicator_of_mem h];exact ((S.fields i hi).2.2.2.2.1 (t,x)).1
      · rw [Set.indicator_of_notMem h]
    change ENNReal.ofReal (27*D^2*((amplitudeLevel i)⁻¹)^2*U.indicator (fun x=>S.F i (t,x)) x*⟪(I k).A x (gradS (r.a k) x),gradS (r.a k) x⟫_ℝ)=_
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) (sq_nonneg _)) hNon),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) (sq_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg D)),hfx]
    change _=ENNReal.ofReal (27*D^2)*(ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*(E x*f x))
    dsimp only [E];ac_rfl
  · have hm:Measurable (fun x=>E x*f x):=hE.mul hf
    have hm2:Measurable (fun x=>ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*(E x*f x)):=measurable_const.mul hm
    rw [lintegral_const_mul (μ:=τ) (ENNReal.ofReal (27*D^2)) hm2,lintegral_const_mul (μ:=τ) (ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)) hm]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hSlice)
end ActualPhaseSecondMarkerData
end YauGap.Recovery
