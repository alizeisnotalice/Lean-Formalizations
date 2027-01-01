module
public import R587.ActualFreeMomentIntegral
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder Topology

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeResolventDeficit_continuousOn (τ:RealTracialState A){D:A}(hD:0≤D):
    ContinuousOn (freeResolventDeficit τ D) (Ioi 0):=
  fun t ht=>(freeResolventDeficit_hasDerivAt τ hD ht).continuousAt.continuousWithinAt

theorem freeResolventDeficit_deriv_bound (τ:RealTracialState A){D:A}(hD:0≤D){t:ℝ}(ht:0<t):
    0≤ -t*deriv (freeResolventDeficit τ D) t ∧
      -t*deriv (freeResolventDeficit τ D) t≤freeResolventDeficit τ D t:=by
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  have hx:∀x:spectrum ℝ D,0≤(x:ℝ):=fun x=>spectrum_nonneg_of_nonneg hD x.property
  have hC:Continuous (fun x:spectrum ℝ D=>(x:ℝ)/(t+x)^2):=
    continuous_subtypeVal.div ((continuous_const.add continuous_subtypeVal).pow 2)
       (fun x=>pow_ne_zero 2 (by linarith [hx x]))
  have hC':Continuous (fun x:spectrum ℝ D=>(x:ℝ)/(t+x)):=
    continuous_subtypeVal.div (continuous_const.add continuous_subtypeVal) (fun x=>by linarith [hx x])
  have hi:Integrable (fun x:spectrum ℝ D=>(x:ℝ)/(t+x)^2) μ:=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (fun x:spectrum ℝ D=>(x:ℝ)/(t+x)) μ:=
    hC'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he: -t*deriv (freeResolventDeficit τ D) t=
      t*∫ x:spectrum ℝ D,(x:ℝ)/(t+x)^2 ∂μ:=by
    rw [(freeResolventDeficit_hasDerivAt τ hD ht).deriv]
    ring
  rw [he,freeResolventDeficit_integral τ hD ht,←integral_const_mul]
  exact ⟨integral_nonneg (fun x=>mul_nonneg ht.le (div_nonneg (hx x) (sq_nonneg _))),
    integral_mono (hi.const_mul t) hj (fun x=>by
      have hd:0<t+(x:ℝ):=by linarith [hx x]
      apply (le_div_iff₀ hd).mpr
      field_simp [hd.ne']
      nlinarith [sq_nonneg (x:ℝ)])⟩

/-- Exact integration by parts on (0,+∞), with both genuine endpoint
limits justified from e(t)≤min(1,t⁻¹). -/
theorem freeMoment_ibp (τ:RealTracialState A){D:A}(hD:0≤D)(hm:τ D=1)
    {a:ℝ}(ha:a∈Ioo 0 1):
    IntegrableOn (fun t:ℝ=>t^(a-1)*(freeResolventDeficit τ D t)^2) (Ioi 0) ∧
    IntegrableOn (fun t:ℝ=>t^(a-1)*freeResolventDeficit τ D t*
        (-t*deriv (freeResolventDeficit τ D) t)) (Ioi 0) ∧
    (∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t*(-t*deriv (freeResolventDeficit τ D) t))=
      (a/2)*∫ t in Ioi 0,t^(a-1)*(freeResolventDeficit τ D t)^2:=by
  let e:=freeResolventDeficit τ D
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  let G:ℝ→ℝ:=fun t=>t^(a-1)*e t^2
  let H:ℝ→ℝ:=fun t=>t^(a-1)*e t*(-t*deriv e t)
  have hb:∀t:ℝ,0<t→0≤e t ∧ e t≤1 ∧ e t≤t⁻¹:=fun t ht=>freeResolventDeficit_bounds τ hD hm ht
  have hd:∀t:ℝ,0<t→0≤ -t*deriv e t ∧ -t*deriv e t≤e t:=fun t ht=>freeResolventDeficit_deriv_bound τ hD ht
  have hC:ContinuousOn e (Ioi 0):=freeResolventDeficit_continuousOn τ hD
  have heM:AEStronglyMeasurable e ν:=hC.aestronglyMeasurable measurableSet_Ioi
  have htM:AEStronglyMeasurable (fun t:ℝ=>t^(a-1)) ν:=by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))).continuousWithinAt
  have hBase:Integrable (fun t:ℝ=>t^(a-1)*e t) ν:=(freeMoment_integral τ hD ha).1
  have hG:Integrable G ν:=by
    apply hBase.mono (htM.mul (heM.pow 2))
    change ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioi 0),‖G t‖≤‖t^(a-1)*e t‖
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun t ht=>?_)
    obtain ⟨he₀,he₁,he₂⟩:=hb t ht
    dsimp [G]
    have hp:=Real.rpow_nonneg (le_of_lt ht) (a-1)
    rw [abs_of_nonneg (mul_nonneg hp (sq_nonneg _)),abs_of_nonneg (mul_nonneg hp he₀)]
    apply mul_le_mul_of_nonneg_left _ hp
    nlinarith [mul_nonneg he₀ (sub_nonneg.mpr he₁)]
  have hH:Integrable H ν:=by
    apply hG.mono (htM.mul heM |>.mul ((measurable_id.neg.mul (measurable_deriv e)).aestronglyMeasurable))
    change ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioi 0),‖H t‖≤‖G t‖
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun t ht=>?_)
    obtain ⟨he₀,he₁,he₂⟩:=hb t ht
    obtain ⟨hd₀,hd₁⟩:=hd t ht
    dsimp [H,G]
    have hp:=Real.rpow_nonneg (le_of_lt ht) (a-1)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp he₀) hd₀),abs_of_nonneg (mul_nonneg hp (sq_nonneg _)),pow_two,←mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hd₁ (mul_nonneg hp he₀)
  let F:ℝ→ℝ:=fun t=>t^a*e t^2
  let F':ℝ→ℝ:=fun t=>a*G t-2*H t
  have hF':IntegrableOn F' (Ioi 0):=(hG.const_mul a).sub (hH.const_mul 2)
  have hDeriv:∀t∈Ioi (0:ℝ),HasDerivAt F (F' t) t:=by
    intro t ht
    have hp:0<t:=ht
    have hh:=((Real.hasDerivAt_rpow_const (Or.inl hp.ne') (p:=a)).mul
      ((freeResolventDeficit_hasDerivAt τ hD hp).pow 2))
    rw [←(freeResolventDeficit_hasDerivAt τ hD hp).deriv] at hh
    convert hh using 1
    unfold F' G H
    simp only [Pi.pow_apply]
    change a*(t^(a-1)*e t^2)-2*(t^(a-1)*e t*(-t*deriv e t))=a*t^(a-1)*e t^2+t^a*((2:ℝ)*e t^(2-1)*deriv e t)
    rw [show t^a=t^(a-1)*t by rw [←Real.rpow_add_one hp.ne',sub_add_cancel]]
    ring
  have hF0:F 0=0:=by unfold F;rw [Real.zero_rpow ha.1.ne',zero_mul]
  have hFbound₀:∀t∈Ici (0:ℝ),0≤F t ∧ F t≤t^a:=by
    intro t ht
    rcases eq_or_lt_of_le ht with h|h
    · subst t;rw [hF0,Real.zero_rpow ha.1.ne'];exact ⟨le_rfl,le_rfl⟩
    · obtain ⟨he₀,he₁,he₂⟩:=hb t h
      unfold F
      exact ⟨by positivity,by
        have H₀:e t^2≤1:=by nlinarith [mul_nonneg he₀ (sub_nonneg.mpr he₁)]
        simpa using mul_le_mul_of_nonneg_left H₀ (Real.rpow_nonneg h.le a)⟩
  have hCont:ContinuousWithinAt F (Ici 0) 0:=by
    rw [ContinuousWithinAt,hF0]
    apply squeeze_zero' ((eventually_nhdsWithin_of_forall fun t ht=>(hFbound₀ t ht).1))
      (eventually_nhdsWithin_of_forall fun t ht=>(hFbound₀ t ht).2)
    have H₀:ContinuousAt (fun t:ℝ=>t^a) 0:=(Real.continuous_rpow_const ha.1.le).continuousAt
    have HH:=H₀.continuousWithinAt (s:=Ici 0)
    change Tendsto (fun t:ℝ=>t^a) (𝓝[≥] 0) (𝓝 ((0:ℝ)^a)) at HH
    rwa [Real.zero_rpow ha.1.ne'] at HH
  have hTop:Tendsto F atTop (𝓝 0):=by
    have hSmall:Tendsto (fun t:ℝ=>t^(a-2)) atTop (𝓝 0):=by
      have hpos:0<2-a:=by linarith [ha.2]
      simpa only [neg_sub] using tendsto_rpow_neg_atTop hpos
    apply squeeze_zero' _ _ hSmall
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (hFbound₀ t ht.le).1
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have h:=hb t ht
      unfold F
      have hs:(e t)^2≤(t⁻¹)^2:=pow_le_pow_left₀ h.1 h.2.2 2
      calc
        _≤t^a*(t⁻¹)^2:=mul_le_mul_of_nonneg_left hs (by positivity)
        _=t^(a-2):=by
          rw [pow_two,←Real.rpow_neg_one,←Real.rpow_add ht,←Real.rpow_add ht]
          congr 1
          ring
  have hIBP:=integral_Ioi_of_hasDerivAt_of_tendsto hCont hDeriv hF' hTop
  rw [hF0,sub_zero] at hIBP
  refine ⟨hG,hH,?_⟩
  change (∫ t,H t ∂ν)=(a/2)*∫ t,G t ∂ν
  change (∫ t,F' t ∂ν)=0 at hIBP
  unfold F' at hIBP
  rw [integral_sub (hG.const_mul a) (hH.const_mul 2),integral_const_mul,integral_const_mul] at hIBP
  linarith

end R587
