module
public import Gap.Recovery.Section10.ActualCommonM21GradientIntegral
public import Gap.Recovery.Section10.ActualCommonM21AccumulatedNormal
public import Gap.Recovery.Section10.ActualCommonM21TransportAccumulated
public import Gap.Recovery.ActualPhaseP31TransportBorel
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {Q:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

set_option maxHeartbeats 2000000 in
theorem commonM21_charge_law_cost (B:Transport.Range Q c C T){W F:Amb n→ℝ}(hW:Charge W)
    (hWL:W=ᵐ[weighted ρ]Q.weight)(hF:Measurable F)(hF₀:∀ᵐx∂weighted ρ,0≤F x):
    (∫⁻x,ENNReal.ofReal (W x*F x)∂weighted ρ)=∫⁻x,ENNReal.ofReal (F x)∂Q.law:=by
  let τ:=weighted ρ
  have hWlaw:Q.law=τ.withDensity (fun x=>ENNReal.ofReal (W x)):=(withDensity_congr_ae (hWL.mono fun _ hx=>congrArg ENNReal.ofReal hx)).symm
  rw [hWlaw,lintegral_withDensity_eq_lintegral_mul _ hW.meas.ennreal_ofReal hF.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [pair.2.2.1.2.1] with x hx
  rw [ENNReal.ofReal_mul (hW.pos x hx)]
  rfl

set_option maxHeartbeats 2000000 in
theorem commonM21_integrated_quadratic_cost (B:Transport.Range Q c C T){W:Amb n→ℝ}(hW:Charge W)(hWL:W=ᵐ[weighted ρ]Q.weight)
    (H:Lp (Amb n) 2 (round n)){P E:Amb n→RoundBivector n}(hPm:Measurable P)(hEm:Measurable E)
    (hPoint:∀ᵐx∂Q.law,⟪A x (H x),H x⟫_ℝ≤2*(‖P x‖^2+roundBivectorStressQuad n A x (E x)))
    {K:ℝ≥0∞}(hPBound:(∫⁻x,‖s⁻¹ • P x‖ₑ^2∂Q.law)≤K):
    (∫⁻x,ENNReal.ofReal (W x*⟪A x (H x),H x⟫_ℝ)∂weighted ρ)≤
      2*(ENNReal.ofReal (s^2)*K+(∫⁻x,ENNReal.ofReal (W x*roundBivectorStressQuad n A x (E x))∂weighted ρ)):=by
  let τ:=weighted ρ
  have hHm:Measurable (fun x=>⟪A x (H x),H x⟫_ℝ):=
    (((continuous_fst.clm_apply continuous_snd : Continuous (fun q:End n×Amb n=>q.1 q.2)).measurable.comp
      (pair.2.1.continuous.measurable.prodMk (Lp.stronglyMeasurable H).measurable)).inner (Lp.stronglyMeasurable H).measurable)
  have hNorm₀:∀ᵐx∂τ,0≤⟪A x (H x),H x⟫_ℝ:=pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _
  have hEm':Measurable (fun x=>roundBivectorStressQuad n A x (E x)):=by
    have hA:Continuous (fun q:Amb n×RoundBivector n=>roundBivectorStressQuad n A q.1 q.2):=by
      unfold roundBivectorStressQuad
      have hLine:Continuous (fun q:Amb n×RoundBivector n=>lineTensor q.2):=((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp continuous_snd).clm_apply continuous_snd
      have hr:Continuous (fun q:Amb n×RoundBivector n=>(Real.sqrt (n:ℝ))⁻¹ • q.1):=(continuous_const (y:=(Real.sqrt (n:ℝ))⁻¹)).smul continuous_fst
      have hB:Continuous (fun q:Amb n×RoundBivector n=>bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • q.1) (complement A q.1)):=continuous_bivectorTensor (Heat.basis n) hr ((continuous_complement pair.2.1.continuous).comp continuous_fst)
      exact (continuous_snd.norm.pow 2).sub (hLine.inner hB)
    let arg(x:Amb n):Amb n×RoundBivector n:=(x,E x)
    have hArg:Measurable arg:=measurable_id.prodMk hEm
    change Measurable ((fun q:Amb n×RoundBivector n=>roundBivectorStressQuad n A q.1 q.2) ∘ arg)
    exact hA.measurable.comp hArg
  rw [commonM21_charge_law_cost B hW hWL hHm hNorm₀,
    commonM21_charge_law_cost B hW hWL hEm' (pair.2.2.1.2.1.mono fun x hx=>(roundBivectorStressQuad_nonneg_le_norm hn pair hx _).1)]
  have hPnorm:(∫⁻x,ENNReal.ofReal (‖P x‖^2)∂Q.law)≤ENNReal.ofReal (s^2)*K:=by
    have he:(∫⁻x,ENNReal.ofReal (‖P x‖^2)∂Q.law)=ENNReal.ofReal (s^2)*(∫⁻x,‖s⁻¹ • P x‖ₑ^2∂Q.law):=by
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      rw [←ofReal_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le),←ENNReal.ofReal_pow (mul_nonneg (inv_nonneg.mpr B.hs.le) (norm_nonneg _)),←ENNReal.ofReal_mul (sq_nonneg s)]
      congr 1
      field_simp [B.hs.ne']
    rw [he]
    exact mul_le_mul' le_rfl hPBound
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add hPnorm le_rfl))
  rw [←lintegral_add_left (hPm.norm.pow_const 2).ennreal_ofReal,←lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠⊤)]
  apply lintegral_mono_ae
  filter_upwards [hPoint,law_support Q] with x hx hxS
  refine (ENNReal.ofReal_le_ofReal hx).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (roundBivectorStressQuad_nonneg_le_norm hn pair hxS _).1]
end YauGap.Recovery
