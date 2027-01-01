module
public import Gap.Recovery.ActualPhaseStationaryCancel
public import Gap.Recovery.RecoveryBracket
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint InnerProductSpace
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1500000

/-- Dyadic cancellation and Fubini for the actual integrated stationary
derivative, from a true joint cutoff occupation bound. -/
theorem phase_stationary_integrated {n:ℕ}(τ:Measure (Amb n))[SFinite τ]
    (I:Finset ℕ)(T:ℝ)(A:Amb n→End n)(v:Amb n→Amb n)
    (hA:Measurable A)(hv:Measurable v)
    (ζ:ℕ→ℝ→Amb n→ℝ)(hm:∀i∈I,Measurable (Function.uncurry (ζ i)))
    {H:ℝ≥0∞}(hO:∀ᵐx∂τ,(∑i∈I,∫⁻t,ENNReal.ofReal ((ζ i t x)^2)∂logTime T)≤H):
    recoveryBracket I (fun i=>ENNReal.ofReal ((amplitudeLevel i)^2)) T
      (fun i t=>∫⁻x,ENNReal.ofReal ((ζ i t x)^2*
        ⟪A x ((amplitudeLevel i)⁻¹ • v x),(amplitudeLevel i)⁻¹ • v x⟫_ℝ)∂τ)≤
      H*(∫⁻x,ENNReal.ofReal ⟪A x (v x),v x⟫_ℝ ∂τ):=by
  let g x:=ENNReal.ofReal ⟪A x (v x),v x⟫_ℝ
  have hg:Measurable g:=(((continuous_fst.clm_apply continuous_snd :
    Continuous (fun z:End n×Amb n=>z.1 z.2)).measurable.comp (hA.prodMk hv)).inner hv).ennreal_ofReal
  let f i t x:=ENNReal.ofReal ((ζ i t x)^2)
  have hf (i:ℕ)(hi:i∈I):Measurable (fun z:ℝ×Amb n=>f i z.1 z.2):=(hm i hi).pow_const 2 |>.ennreal_ofReal
  have hRow (i:ℕ)(hi:i∈I):
      ENNReal.ofReal ((amplitudeLevel i)^2)*(∫⁻t,∫⁻x,ENNReal.ofReal ((ζ i t x)^2*
        ⟪A x ((amplitudeLevel i)⁻¹ • v x),(amplitudeLevel i)⁻¹ • v x⟫_ℝ)∂τ∂logTime T)=
      ∫⁻x,(∫⁻t,f i t x∂logTime T)*g x∂τ:=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ = ∫⁻t,∫⁻x,f i t x*g x∂τ∂logTime T:=by
        apply lintegral_congr
        intro t
        rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro x
        exact phase_stationary_weight_cancel (A x) (v x) (amplitudeLevel_pos i) (ζ i t x)
      _ = _ :=by
        rw [lintegral_lintegral_swap ((hf i hi).mul (hg.comp measurable_snd)).aemeasurable]
        apply lintegral_congr
        intro x
        exact lintegral_mul_const _ ((hf i hi).comp (measurable_id.prodMk measurable_const))
  unfold recoveryBracket
  calc
    _ = ∑i∈I,∫⁻x,(∫⁻t,f i t x∂logTime T)*g x∂τ:=Finset.sum_congr rfl hRow
    _ = ∫⁻x,(∑i∈I,∫⁻t,f i t x∂logTime T)*g x∂τ:=by
      have hMeas (i:ℕ)(hi:i∈I):Measurable (fun x=>(∫⁻t,f i t x∂logTime T)*g x):=((hf i hi).lintegral_prod_left').mul hg
      rw [←lintegral_finsetSum I hMeas]
      apply lintegral_congr
      intro x
      rw [Finset.sum_mul]
    _ ≤ H*(∫⁻x,g x∂τ):=by
      rw [←lintegral_const_mul _ hg]
      exact lintegral_mono_ae (hO.mono fun x hx=>mul_le_mul' hx le_rfl)
end YauGap.Recovery
