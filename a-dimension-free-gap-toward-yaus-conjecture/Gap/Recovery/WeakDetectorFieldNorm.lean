module

public import Gap.Recovery.WeakShortTimeBracket
public import Gap.Recovery.WeakLocalFieldVolume
public import Gap.Recovery.WeakRecoveryTensorCosts

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint Limit Moving
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- Tangency is preserved in the closed round second-order graph. -/
theorem roundH2_gradient_tangent_ae (hn : 0 < n) (u : RoundDomain n) :
    ∀ᵐ x ∂round n, ⟪roundH2Gradient u x,x⟫_ℝ = 0 := by
  obtain ⟨hU,_,V,hV,hTan,hMass,_⟩ := roundH2_gradient_volumeTangentVectorHOne hn u
  have hV₂ (j : ℕ) : MemLp (V j) 2 (round n) :=
    memLp_roundSupport (round_support n) (hV j).continuous
  have hL := tendsto_toLp_of_norm_sq_difference hV₂ hU hMass
  have hM : TendstoInMeasure (round n) V atTop (roundH2Gradient u) :=
    (tendstoInMeasure_of_tendsto_Lp hL).congr (fun j => (hV₂ j).coeFn_toLp) hU.coeFn_toLp
  obtain ⟨j,_,hPoint⟩ := hM.exists_seq_tendsto_ae
  filter_upwards [hPoint,round_support n] with x hx hx'
  have hc : Continuous (fun y : Amb n => ⟪y,x⟫_ℝ) := continuous_id.inner continuous_const
  have hLim := (hc.continuousAt (x := roundH2Gradient u x)).tendsto.comp hx
  have hZero : (fun k : ℕ => ⟪V (j k) x,x⟫_ℝ) = (fun _ => 0) := funext fun k => hTan (j k) x hx'
  exact tendsto_nhds_unique (hLim.congr' (Eventually.of_forall (congrFun hZero))) tendsto_const_nhds

namespace RecoveryGradientList

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
variable {L : RecoveryGradientList n ι} {hn : 0 < n} {g : ι → ℝ → Amb n → ℝ}

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
/-- The literal fixed bivector observation detects the norm of the
weak physical short-time gradient on the same spherical row. -/
theorem weakShortLocalField_norm_ae (J : L.WeakRecoveryJets hn g)
    (i : ι) {t r : ℝ} (hq : 0 ≤ r*t) :
    let U := closedRecoveryPrimitive hn hq (J.source i t)
    let W := smoothRoundH2 (round n) (round_support n) (L.f i) (L.f_smooth i)-L.s⁻¹ • U
    ∀ᵐ x ∂round n, ‖weakShortLocalField J (i,t,r,x)‖ = Real.sqrt t*‖roundH2Gradient W x‖ := by
  let U := closedRecoveryPrimitive hn hq (J.source i t)
  let W := smoothRoundH2 (round n) (round_support n) (L.f i) (L.f_smooth i)-L.s⁻¹ • U
  have hP := weakPotentialBivector_slice_repr J (fun t r => r*t) i t r hq
  have hW := roundH2_difference_smooth_gradient (L.f_smooth i) L.s⁻¹ U
  filter_upwards [hP,hW,roundH2_gradient_tangent_ae hn W,round_support n] with x hx hw hTan hs
  have hF :
      weakShortLocalField J (i,t,r,x) = Real.sqrt t • sphereBivector n x (roundH2Gradient W x) := by
    unfold weakShortLocalField
    rw [hx]
    change Real.sqrt t • sphereBivectorCLM n x (gradS (L.f i) x)-
      (Real.sqrt t/L.s) • sphereBivectorCLM n x (roundH2Gradient U x)=
        Real.sqrt t • sphereBivectorCLM n x (roundH2Gradient W x)
    rw [hw,map_sub,map_smul,smul_sub,smul_smul,div_eq_mul_inv]
  rw [hF,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sphereBivector_norm_sq_tangent hn hs hTan)]

end RecoveryGradientList

end YauGap.Recovery
