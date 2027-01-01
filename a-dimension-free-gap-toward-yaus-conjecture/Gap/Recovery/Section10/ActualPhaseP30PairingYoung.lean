module
public import Gap.Recovery.Section10.ActualPhaseP30Difference
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

set_option maxHeartbeats 1500000 in
theorem phase_P30_bracket_young {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    (I:Finset ℕ)(w:ℕ→ℝ≥0∞)(T:ℝ)
    (V:ℕ→ℝ→Amb n→ℝ)(u v:ℕ→ℝ→Amb n→Amb n)
    (hV:∀i∈I,Measurable (Function.uncurry (V i)))
    (hu:∀i∈I,Measurable (Function.uncurry (u i)))
    (hV₀:∀ i∈I,∀t x,0≤V i t x)(hZ:∀i∈I,∀t x,V i t x=0→u i t x=0)
    {β:ℝ}(hβ:0<β):
    recoveryBracket I w T (fun i t=>∫⁻x,ENNReal.ofReal |⟪A x (u i t x),v i t x⟫_ℝ|∂weighted ρ)≤
      ENNReal.ofReal (β/2)*recoveryBracket I w T (fun i t=>∫⁻x,ENNReal.ofReal (V i t x*⟪A x (v i t x),v i t x⟫_ℝ)∂weighted ρ)+
      ENNReal.ofReal (1/(2*β))*recoveryBracket I w T (fun i t=>∫⁻x,ENNReal.ofReal (weakFisherDensity A (V i t) (u i t) x)∂weighted ρ):=by
  let τ:=weighted ρ
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  let a:=ENNReal.ofReal (β/2)
  let b:=ENNReal.ofReal (1/(2*β))
  let E i t x:=ENNReal.ofReal (V i t x*⟪A x (v i t x),v i t x⟫_ℝ)
  let F i t x:=ENNReal.ofReal (weakFisherDensity A (V i t) (u i t) x)
  let EE i t:=∫⁻x,E i t x∂τ
  let FF i t:=∫⁻x,F i t x∂τ
  have hF(i:ℕ)(hi:i∈I):Measurable (Function.uncurry (F i)):=by
    have hAp:Continuous (fun z:End n×Amb n=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
    have hAg:Measurable (fun z:ℝ×Amb n=>A z.2 (u i z.1 z.2)):=
      hAp.measurable.comp ((pair.2.1.continuous.measurable.comp measurable_snd).prodMk (hu i hi))
    exact ((hAg.inner (hu i hi)).div (hV i hi)).ennreal_ofReal
  have hRow(i:ℕ)(hi:i∈I)(t:ℝ):
      (∫⁻x,ENNReal.ofReal |⟪A x (u i t x),v i t x⟫_ℝ|∂τ)≤a*EE i t+b*FF i t:=by
    have hFt:Measurable (F i t):=(hF i hi).comp (measurable_const.prodMk measurable_id)
    calc
      _≤∫⁻x,a*E i t x+b*F i t x∂τ:=by
        apply lintegral_mono_ae
        filter_upwards [pair.2.2.1.2.2.2.1] with x hx
        have h:=phase_P30_weighted_young hx.2.1 hx.2.2.1 (hV₀ i hi t x) hβ (u i t x) (v i t x) (hZ i hi t x)
        refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
        have hE₀:0≤V i t x*⟪A x (v i t x),v i t x⟫_ℝ:=mul_nonneg (hV₀ i hi t x) (hx.2.2.1 _)
        have hF₀:0≤⟪A x (u i t x),u i t x⟫_ℝ/V i t x:=div_nonneg (hx.2.2.1 _) (hV₀ i hi t x)
        have hEq:(β*(V i t x*⟪A x (v i t x),v i t x⟫_ℝ)+⟪A x (u i t x),u i t x⟫_ℝ/V i t x/β)/2=
            β/2*(V i t x*⟪A x (v i t x),v i t x⟫_ℝ)+1/(2*β)*(⟪A x (u i t x),u i t x⟫_ℝ/V i t x):=by field_simp [hβ.ne']
        rw [hEq,ENNReal.ofReal_add (mul_nonneg (by positivity) hE₀) (mul_nonneg (by positivity) hF₀),
          ENNReal.ofReal_mul (by positivity : 0≤β/2),ENNReal.ofReal_mul (by positivity : 0≤1/(2*β))]
        rfl
      _=a*EE i t+b*FF i t:=by
        have hm:Measurable (fun x=>b*F i t x):=measurable_const.mul hFt
        rw [lintegral_add_right (fun x=>a*E i t x) hm,
          lintegral_const_mul' a (E i t) ENNReal.ofReal_ne_top,lintegral_const_mul b hFt]
  refine (recoveryBracket_mono_ae I w T (G:=fun i t=>a*EE i t+b*FF i t) ?_).trans ?_
  · intro i hi
    exact Eventually.of_forall (hRow i hi)
  unfold recoveryBracket
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hFF:Measurable (FF i):=(hF i hi).lintegral_prod_right'
  have he:(∫⁻ t,a*EE i t+b*FF i t∂logTime T)=
      a*(∫⁻t,EE i t∂logTime T)+b*(∫⁻t,FF i t∂logTime T):=by
    have hm:Measurable (fun t=>b*FF i t):=measurable_const.mul hFF
    rw [lintegral_add_right (fun t=>a*EE i t) hm,lintegral_const_mul' a (EE i) ENNReal.ofReal_ne_top,lintegral_const_mul b hFF]
  change w i*(∫⁻ t,a*EE i t+b*FF i t∂logTime T)≤a*(w i*∫⁻ t,EE i t∂logTime T)+b*(w i*∫⁻t,FF i t∂logTime T)
  rw [he,mul_add]
  exact le_of_eq (by ac_rfl)
end YauGap.Recovery
