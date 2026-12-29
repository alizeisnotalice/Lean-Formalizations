module
public import R532.LocalMixedFarKernel

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem localMixed_far_multiplier {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (γ κ τ:ℝ){p:ℝ≥0∞}(hp:1<p):
    ∃C>0,∀{R:ℝ}(hR:0<R)(f:GlideSchwartz)(x:ℝ),|x|+1≤R→∀t:ℝ,|t|≤1→
      ‖actualEndpointMultiplier α s γ κ τ t x (localMixedFar R hR f)‖ₑ≤
        ENNReal.ofReal C*eLpNorm f p volume:=by
  obtain ⟨A,hA,hKer⟩:=localMixed_trunc_far_estimate hα hα1 hs γ κ τ
  obtain ⟨B,hB,hPair⟩:=localMixedEnvelope_pair hα hp
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro R hR f x hx t ht
  let g:=localMixedFar R hR f
  let P:=fun y:ℝ=>ENNReal.ofReal (localMixedEnvelope α (x-y))*‖g y‖ₑ
  have hP:Measurable P:=(ENNReal.measurable_ofReal.comp ((localMixedEnvelope_continuous α).measurable.comp
    (measurable_const.sub measurable_id))).mul g.continuous.measurable.eNorm
  have H(M:ℝ)(hM:1≤M):‖actualEndpointTruncatedMultiplier M α s γ κ τ t x g‖ₑ≤
      ENNReal.ofReal A*(ENNReal.ofReal B*eLpNorm f p volume):=by
    rw [actualEndpoint_truncated_convolution hα (zero_lt_one.trans_le hM)]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc
      _≤∫⁻y,ENNReal.ofReal A*P y:=by
        apply lintegral_mono
        intro y
        dsimp only
        by_cases hy:g y=0
        · simp [hy]
        · have hgap:=localMixed_far_gap hR hx f hy
          have h:=hKer M hM t ht (x-y) hgap
          unfold P
          rw [eNorm_mul,←ofReal_norm,←mul_assoc,←ENNReal.ofReal_mul hA.le]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
      _=ENNReal.ofReal A*(∫⁻y,P y):=lintegral_const_mul _ hP
      _≤ENNReal.ofReal A*(ENNReal.ofReal B*eLpNorm g p volume):=mul_le_mul_right (hPair g x) _
      _≤_:=mul_le_mul_right (mul_le_mul_right (localMixedFar_norm hR f p) _) _
  have hLim:=actualEndpointTruncatedMultiplier_limit hα hs γ κ τ t x g
  have hL:Tendsto (fun M=>‖actualEndpointTruncatedMultiplier M α s γ κ τ t x g‖ₑ) atTop
      (𝓝 ‖actualEndpointMultiplier α s γ κ τ t x g‖ₑ):=continuous_eNorm.continuousAt.tendsto.comp hLim
  have hFinal:=le_of_tendsto hL ((eventually_ge_atTop (1:ℝ)).mono (fun M hM=>H M hM))
  rw [ENNReal.ofReal_mul hA.le,mul_assoc]
  exact hFinal

theorem localMixed_endpoint_term_integrable {α s:ℝ}(hα:0<α)(hs:0<s)(γ κ τ t x:ℝ)(f:GlideSchwartz):
    Integrable (fun ξ=>actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ*actualEndpointFourier f ξ):=by
  obtain ⟨C,hC,hCB⟩:=actualEndpointAmplitude_bound hs γ κ τ
  apply Integrable.bdd_mul (actualEndpointFourier_integrable f)
    (actualFractionalPhysicalRay_continuous hα 1 s γ κ τ t x).aestronglyMeasurable (c:=C)
  exact ae_of_all _ (fun ξ=>by
    unfold actualFractionalPhysicalRayIntegrand
    rw [norm_mul,actualPhaseExp_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (div_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _) (actualLogWeight_pos _ _ _ _).le)]
    exact hCB ξ)

theorem localMixed_endpoint_add {α s:ℝ}(hα:0<α)(hs:0<s)(γ κ τ t x:ℝ)(f g:GlideSchwartz):
    actualEndpointMultiplier α s γ κ τ t x (f+g)=
      actualEndpointMultiplier α s γ κ τ t x f+actualEndpointMultiplier α s γ κ τ t x g:=by
  unfold actualEndpointMultiplier
  have H(ξ:ℝ):actualEndpointFourier (f+g) ξ=actualEndpointFourier f ξ+actualEndpointFourier g ξ:=by
    unfold actualEndpointFourier
    rw [FourierTransform.fourier_add,add_apply]
  simp_rw [H,mul_add,integral_add (localMixed_endpoint_term_integrable hα hs γ κ τ t x f)
    (localMixed_endpoint_term_integrable hα hs γ κ τ t x g),add_div]

theorem localMixed_maximal_near_far {α s:ℝ}(hα:0<α)(hs:0<s)(γ κ τ:ℝ)
    {R:ℝ}(hR:0<R)(f:GlideSchwartz)(x:ℝ):
    actualEndpointMaximal α s γ κ τ f x≤
      actualEndpointMaximal α s γ κ τ (localMixedNear R hR f) x+
        actualEndpointMaximal α s γ κ τ (localMixedFar R hR f) x:=by
  unfold actualEndpointMaximal
  apply iSup_le
  intro t
  have H:=localMixed_endpoint_add hα hs γ κ τ (actualEndpointTime (t:ℝ)) x (localMixedNear R hR f) (localMixedFar R hR f)
  rw [localMixed_split] at H
  rw [H]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add
    (le_iSup (fun u:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (u:ℝ)) x (localMixedNear R hR f)‖) t)
    (le_iSup (fun u:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (u:ℝ)) x (localMixedFar R hR f)‖) t)

theorem localMixed_far_maximal {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (γ κ τ:ℝ){p:ℝ≥0∞}(hp:1<p):
    ∃C>0,∀{R:ℝ}(hR:0<R)(f:GlideSchwartz)(x:ℝ),|x|+1≤R→
      actualEndpointMaximal α s γ κ τ (localMixedFar R hR f) x≤ENNReal.ofReal C*eLpNorm f p volume:=by
  obtain ⟨C,hC,hFar⟩:=localMixed_far_multiplier hα hα1 hs γ κ τ hp
  refine ⟨C,hC,?_⟩
  intro R hR f x hx
  unfold actualEndpointMaximal
  apply iSup_le
  intro t
  rw [ofReal_norm]
  exact hFar hR f x hx _ (actualEndpointTime_abs _)

end
end R532
