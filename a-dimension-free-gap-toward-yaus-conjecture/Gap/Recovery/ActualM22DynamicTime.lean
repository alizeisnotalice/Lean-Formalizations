module
public import Gap.Recovery.ActualM22DynamicBothAnglesAt
public import Gap.Recovery.ActualPhaseP31CostFields
public import Gap.Recovery.ActualPhaseP31LinearBracket

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}
  {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}

def actualM22DynamicCostCoeff (M δ s C:ℝ):Fin 7→ℝ:=
  ![4*M*s⁻¹,4*M*s⁻¹,4*M*massConstant C,
    2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2,8*M+M^2,M*δ⁻¹*s⁻¹,4*δ⁻¹*M^2]

def actualM22DynamicCosts (W:ActualP31CommonJet B f){h:ℝ}(hh:0<h)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)(W₀:Amb n→ℝ)
    (Wg:ℝ→Lp ℝ 2 (weighted ρ))(dG:ℝ→Amb n→Amb n)(k:Fin 7)(t:ℝ):ℝ:=
    (![‖Z.tensor t‖^2,
      ∫x,chargeDefectDensity ρ (W.val t) A x∂round n,
      ∫x,W.val t x∂weighted ρ,
      ‖Wg t‖^2+(∫x,weakStressEnergyDensity A (dG t) x∂weighted ρ),
      ∫x,⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x∂weighted ρ,
      RoundNormal.angularI n hn ρ A (h*t) (W₀∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n),
      if ht:t∈Ioc 0 T then ∫x,X.weight x*⟪A x (roundH2Gradient (actualP31CommonPrimitive W h t hh ht) x),
        roundH2Gradient (actualP31CommonPrimitive W h t hh ht) x⟫_ℝ∂weighted ρ else 0] : Fin 7→ℝ) k

theorem actualM22DynamicCosts_measurable (W:ActualP31CommonJet B f){h:ℝ}(hh:0<h)
    (Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hf:ContDiff ℝ ∞ f)(hF:∀x,|f x|≤1)
    (Wg:ℝ→Lp ℝ 2 (weighted ρ))(dG:ℝ→Amb n→Amb n)
    (hWgm:Measurable (fun t=>‖Wg t‖^2))(hdG:Measurable (Function.uncurry dG))(k:Fin 7):
    AEMeasurable (fun t=>ENNReal.ofReal (actualM22DynamicCosts W hh Z W₀ Wg dG k t)) (logTime T):=by
  have H:=actual_P31_common_cost_measurable W
  let _ : IsProbabilityMeasure (weighted ρ):=pair.2.2.1.1
  fin_cases k
  · unfold actualM22DynamicCosts
    simp only [Matrix.cons_val_zero]
    exact Z.integrable.aemeasurable.ennreal_ofReal
  · unfold actualM22DynamicCosts
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact H.1.ennreal_ofReal.aemeasurable
  · unfold actualM22DynamicCosts
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact H.2.1.ennreal_ofReal.aemeasurable
  · unfold actualM22DynamicCosts
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    have hA:Measurable (fun z:ℝ×Amb n=>A z.2):=pair.2.1.continuous.measurable.comp measurable_snd
    exact (hWgm.add ((((continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hdG)).inner hdG).stronglyMeasurable.integral_prod_right'.measurable)).ennreal_ofReal.aemeasurable
  · unfold actualM22DynamicCosts
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact H.2.2.ennreal_ofReal.aemeasurable
  · unfold actualM22DynamicCosts
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact (actual_P31_common_angle_measurable W W₀ hW₀ hW hf hF hh).ennreal_ofReal
  · unfold actualM22DynamicCosts
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
    exact (actual_P31_common_trace_measurable W W₀ hW₀ hW hh).ennreal_ofReal

set_option maxHeartbeats 4000000 in
theorem actual_M22_dynamic_both_angles_time
    (W:ActualP31CommonJet B f)(W₀:Amb n→ℝ)(hW₀:Charge W₀)(hW:W₀=ᵐ[weighted ρ]X.weight)
    (hLaw:raw (ρ*W₀)=X.law)
    (hf:ContDiff ℝ ∞ f)(hfC:HasCompactSupport f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0)
    {h:ℝ}(hh:h∈Ioc 0 1)(hT:T≤1)(Z:CommonOrderSquareTensorData (T:=T) (h:=h) X f)
    {δ M B₀ WC:ℝ}(hδ:0<δ)(hB₀:0≤B₀)(hM:2≤M)
    (hB₁:B₀≤M)(hB₂:2*B₀/δ≤M)(hC:M≥massConstant C)
    (hWM:WC≤M)(hUpper:∀ᵐx∂round n,X.weight x≤WC)
    (Wg:ℝ→Lp ℝ 2 (weighted ρ))(G:ℝ→Amb n→ℝ)(dG:ℝ→Amb n→Amb n)
    (hWgm:Measurable (fun t=>‖Wg t‖^2))(hdG:Measurable (Function.uncurry dG))
    (hWg:∀t∈Ioc 0 T,Wg t=ᵐ[weighted ρ]G t)
    (hG:∀t∈Ioc 0 T,VolumeHOne (G t) (dG t))
    (hGB:∀t∈Ioc 0 T,∀ᵐx∂round n,|G t x|≤B₀)
    (hGS:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x=0∧dG t x=0)∨1≤M*X.weight x)
    (hGW:∀t∈Ioc 0 T,∀ᵐx∂round n,(G t x)^2≤M*X.weight x):
    let u t:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ B.hs)).symm (Wg t)
    let F₀ t:=actualM22Target (u t) M
    (∫⁻t,(∫⁻x,ENNReal.ofReal (directionCost hn (h*t) ρ A (W₀*commonScaleFactor X (f^2) t) x (roundH2Gradient (u t) x))∂round n)+
      ENNReal.ofReal s⁻¹*(ENNReal.ofReal (RoundNormal.angularI n hn ρ A (h*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n))+
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (h*t) (F₀ t∘radial n) ((W₀*commonScaleFactor X (f^2) t)∘radial n)))∂logTime T)≤
      ENNReal.ofReal (1+3*δ)*(∑k:Fin 7,ENNReal.ofReal (actualM22DynamicCostCoeff M δ s C k)*
        (∫⁻t,ENNReal.ofReal (actualM22DynamicCosts W hh.1 Z W₀ Wg dG k t)∂logTime T))+
      ENNReal.ofReal (mixedFactor 1 (restrictedCoeff 1 C))*(∫⁻t,ENNReal.ofReal (‖Wg t‖^2)∂logTime T):=by
  intro u F₀
  let a:=actualM22DynamicCostCoeff M δ s C
  let Q:=actualM22DynamicCosts W hh.1 Z W₀ Wg dG
  let J(t:ℝ):=∑k:Fin 7,ENNReal.ofReal (a k)*ENNReal.ofReal (Q k t)
  let R:=ENNReal.ofReal (mixedFactor 1 (restrictedCoeff 1 C))
  have hs:=B.hs
  have hM₀:0≤M:=by linarith
  have hC₀:0≤massConstant C:=by unfold massConstant;have hcp:=B.hc.trans_le B.hcc;positivity
  have ha (k:Fin 7):0≤a k:=by
    fin_cases k
    · change 0≤4*M*s⁻¹;positivity
    · change 0≤4*M*s⁻¹;positivity
    · change 0≤4*M*massConstant C;positivity
    · change 0≤2*M*(2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2;positivity
    · change 0≤8*M+M^2;positivity
    · change 0≤M*δ⁻¹*s⁻¹;positivity
    · change 0≤4*δ⁻¹*M^2;positivity
  have hm(k:Fin 7):AEMeasurable (fun t=>ENNReal.ofReal (Q k t)) (logTime T):=
    actualM22DynamicCosts_measurable W hh.1 Z W₀ hW₀ hW hf hF Wg dG hWgm hdG k
  have hJ:AEMeasurable J (logTime T):=by
    have H:=Finset.aemeasurable_sum Finset.univ (fun k _=>(hm k).const_mul (ENNReal.ofReal (a k)))
    have he:J=∑k:Fin 7,(fun t=>ENNReal.ofReal (a k)*ENNReal.ofReal (Q k t)):=by
      funext t
      simp only [J,Finset.sum_apply]
    rw [he]
    exact H
  have hJintegral:(∫⁻t,J t∂logTime T)=∑k:Fin 7,ENNReal.ofReal (a k)*(∫⁻t,ENNReal.ofReal (Q k t)∂logTime T):=by
    unfold J
    rw [lintegral_finsetSum' _ (fun k _=>(hm k).const_mul _)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _≤∫⁻t,ENNReal.ofReal (1+3*δ)*J t+R*ENNReal.ofReal (‖Wg t‖^2)∂logTime T:=by
      apply lintegral_mono_ae
      filter_upwards [ae_time T] with t ht
      have hRow:=actual_M22_dynamic_both_angles_at B hf hfC hF hSupp W ht hh hT Z W₀ hW₀ hW hLaw
        hδ hB₀ hM hB₁ hB₂ hC hWM hUpper (Wg t) (hWg t ht) (hG t ht) (hGB t ht) (hGS t ht) (hGW t ht)
      refine hRow.trans (add_le_add (mul_le_mul' le_rfl ?_) le_rfl)
      have hq:ENNReal.ofReal (∑k:Fin 7,a k*Q k t)≤J t:=by
        refine (ofReal_finsetSum_le Finset.univ (fun k=>a k*Q k t)).trans_eq ?_
        unfold J
        apply Finset.sum_congr rfl
        intro k hk
        exact ENNReal.ofReal_mul (ha k)
      convert hq using 1
      simp only [a,Q,actualM22DynamicCostCoeff,actualM22DynamicCosts,dif_pos ht,
        Fin.sum_univ_succ,Fin.sum_univ_one,Matrix.cons_val_succ,Matrix.cons_val_zero]
      ring
    _=_:=by
      rw [lintegral_add_left' (hJ.const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hJintegral,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
end YauGap.Recovery
