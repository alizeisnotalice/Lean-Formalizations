module
public import Gap.Recovery.Section10.ActualM13RetainedSlice

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Geometry Endpoint Moving Selection Heat Transport Comparison Filter Function
open scoped ENNReal NNReal InnerProductSpace Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1800000 in
/-- Integrate the exact physical retained first mixed primitive energy,
with pointwise stress difference and actual high omitted energy. -/
theorem actual_m13_retained_time (Q : CommonPhysicalSources hn p pair s ι)
    {c C T η : ℝ} (B : Transport.Range Q c C T) (hη : η ∈ Ioc 0 1)
    {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) (hLaw : raw (ρ*W) = Q.law) :
    let τ := weighted ρ
    let L t x := stressHeatPrimitiveGradient τ Q.weight t (η*t) x
    let R t x := stressHeatPrimitiveGradient τ (commonRetainedWeight Q W t) t (η*t) x
    let O t x := stressHeatPrimitiveGradient τ (commonOmittedWeight Q t) t (η*t) x
    (∫⁻t,∫⁻ x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (R t x),R t x⟫_ℝ) ∂τ ∂logTime T) ≤
      2*(∫⁻t,∫⁻x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (L t x),L t x⟫_ℝ) ∂τ ∂logTime T)+
      2*(∫⁻t,∫⁻x in centralBand c C s Q.scale t,ENNReal.ofReal (‖O t x‖^2) ∂Q.law ∂logTime T) := by
  intro τ L R O
  obtain ⟨U,V,hU,hV,hUE,hVE⟩ := actual_m13_primitive_borel Q B (η:=η) hW hWL
  let X (q:ℝ×Amb n) := ENNReal.ofReal (F q.1 q.2*⟪A q.2 (U q),U q⟫_ℝ)
  let S := {q : ℝ×Amb n | q.2 ∈ centralBand c C s Q.scale q.1}
  let Y (q:ℝ×Amb n) := S.indicator (fun r => ENNReal.ofReal (‖V r‖^2)) q
  have hC : Continuous (fun z:End n×Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hAm : Measurable (fun q:ℝ×Amb n=>A q.2) := pair.2.1.continuous.measurable.comp measurable_snd
  have hX : Measurable X := (m.meas.mul ((hC.measurable.comp (hAm.prodMk hU)).inner hU)).ennreal_ofReal
  have hv := Q.scale_joint_measurable B.hs.le
  have hS : MeasurableSet S := (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
  have hY : Measurable Y := (hV.norm.pow_const 2).ennreal_ofReal.indicator hS
  let P t := ∫⁻x,X (t,x) ∂Q.law
  let Q' t := ∫⁻x,Y (t,x) ∂Q.law
  let _ : IsFiniteMeasure Q.law := law_finite Q B.hs.le
  have hPm : Measurable P := hX.lintegral_prod_right'
  have hQm : Measurable Q' := hY.lintegral_prod_right'
  have hYe (t:ℝ)(ht:t∈Ioc 0 T): Q' t = ∫⁻x in centralBand c C s Q.scale t,ENNReal.ofReal (‖O t x‖^2) ∂Q.law := by
    have hvt : Measurable (Q.scale t) := slice_measurable hv t
    have hb : MeasurableSet (centralBand c C s Q.scale t) :=
      (measurableSet_le measurable_const hvt).inter (measurableSet_le hvt measurable_const)
    rw [←lintegral_indicator hb]
    apply lintegral_congr
    intro x
    unfold Y O
    by_cases hx : x ∈ centralBand c C s Q.scale t
    · rw [indicator_of_mem (show (t,x)∈S from hx),indicator_of_mem hx,hVE t ht]
    · rw [indicator_of_notMem (show (t,x)∉S from hx),indicator_of_notMem hx]
  have hPe (t:ℝ)(ht:t∈Ioc 0 T): P t = ∫⁻x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (L t x),L t x⟫_ℝ) ∂τ := by
    unfold P CommonPhysicalSources.law
    have hXt : Measurable (fun x => X (t,x)) := hX.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul₀ ((Q.weight_bounded B.hs.le).2.1.aemeasurable.ennreal_ofReal)
      hXt.aemeasurable]
    apply lintegral_congr
    intro x
    unfold X L
    rw [Pi.mul_apply,hUE t ht,←ENNReal.ofReal_mul ((Q.weight_bounded B.hs.le).1 x),mul_assoc]
  have hSlice (t:ℝ)(ht:t∈Ioc 0 T): (∫⁻x,ENNReal.ofReal (Q.weight x*F t x*⟪A x (R t x),R t x⟫_ℝ) ∂τ) ≤
      2*P t+2*Q' t := by
    have hum : Measurable (fun x:Amb n=>U (t,x)) := hU.comp (measurable_const.prodMk measurable_id)
    have hvm : Measurable (fun x:Amb n=>V (t,x)) := hV.comp (measurable_const.prodMk measurable_id)
    have h := actual_m13_retained_slice Q B hη ht m hWL hum hvm (hUE t ht) (hVE t ht)
    rw [hYe t ht]
    simpa only [P,X,O,hVE t ht] using h
  refine (lintegral_mono_ae ((ae_time T).mono hSlice)).trans ?_
  rw [lintegral_add_left (hPm.const_mul _),lintegral_const_mul _ hPm,lintegral_const_mul _ hQm,
    lintegral_congr_ae ((ae_time T).mono hPe),lintegral_congr_ae ((ae_time T).mono hYe)]

end YauGap.Recovery
