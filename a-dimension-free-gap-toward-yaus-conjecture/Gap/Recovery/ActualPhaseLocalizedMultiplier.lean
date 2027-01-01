module
public import Gap.Recovery.ActualPhaseLocalizedJet
public import Gap.Recovery.ActualPhaseLocalizedBounds
public import Gap.Recovery.ActualPhaseReciprocalIntegrable
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 4500000
open ActualPhaseP18Data

/-- Genuine uniform-in-δ (P:17) for the localized residual Ξ. Both
stationary derivative terms use the actual unscaled graph majorant
and its homogeneous normalization, with the same F and w. -/
theorem selected_phase_localized_Xi_multiplier
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ){N ℓ:ℝ}(hN:0≤N)(hℓ:0<ℓ)
    (hφB:∀ v,|φ v|≤1)(hφD:∀ v,|deriv φ v|≤N):
    ∃ D₀ C₀:ℝ,0≤D₀ ∧ 0≤C₀ ∧ ∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(hδ₁:δ≤1)(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t:ℝ}(ht:t∈Ioc 0 T),
      (∀ x,|S.localizedXi φ ℓ i t x|≤D₀) ∧
      (∀ (Y:Amb (I k).dim→ℝ),ContDiff ℝ ∞ Y→
        (∫x,‖S.localizedXiD φ ℓ i t x‖^2*Y x^2∂round (I k).dim)≤
          C₀*(∫x,t⁻¹*Y x^2+‖gradS Y x‖^2∂round (I k).dim)):=by
  obtain ⟨D,E,hD,hE,hDb,hEb,hS⟩:=phase_ramp_divided_bounds
  obtain ⟨Q,hQ,hQb,hQs⟩:=phaseUpperCutoff_deriv_bound hℓ
  obtain ⟨H,hH,hHeat⟩:=selected_phase_sum_cutoff_heat L j hj c hc hK
  obtain ⟨C₁,hC₁,hMaj⟩:=selected_phase_majorant_cutoff L j hj c hc hK
  let β:=1-Real.exp (-1)
  have hβ:0<β:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let C₀:=4*(E^2*(5*H/β)+((16*ℓ*D*Q)^2+(16*ℓ*D*N)^2)*C₁)
  refine ⟨D,C₀,hD,by dsimp [C₀];positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ hδ₁ S i hi t ht
  let n:=(I k).dim
  let U:=S.second.domain i t
  let w:=P.sec10w i t
  let dw:=S.wJets.d i t
  let F:=fun x=>S.second.F i (t,x)
  let dF:=fun x=>S.second.G i (t,x)
  let f:=P.list.f i
  let M:=recoverySelectedMajorant I r p k
  let a:=smoothGraphMap n ⟨r.a k,(r.smooth k).2.1⟩
  let m:=localizedMajorValue (r:=r) (p:=p) (k:=k) i
  let dm:=localizedMajorGradient (r:=r) (p:=p) (k:=k) i
  let ζ:=(1/2:ℝ) • (roundH2Value U+w)
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  have hwB:∀ x,w x∈Icc 0 1:=fun x=>activationWeight_le_one K (P.ctx i t x)
  have hFB:∀ x,F x∈Icc 0 1:=fun x=>(S.second.fields i hi).2.2.2.2.1 (t,x)
  refine ⟨fun x=>(phase_localized_Xi_coefficients hℓ hD hE hN hQ hDb hEb hS hφB hφD hQb hQs
    w F f m dw dF dm x (hwB x).1 (hFB x).1).1,?_⟩
  intro Y hY
  obtain ⟨hw,hζ,hζB,hF₀,hMass,hGrad,hDw,hDF⟩:=hHeat I r p Nmin hJ P IN hδ₁ S i hi ht
  have hF:VolumeHOne (roundH2Value U) (roundH2Gradient U):=roundDomain_volumeHOne U
  obtain ⟨hv,hg,_,_⟩:=(S.second.fields i hi).2.2.2.2.2.2.2 t
  have hM:=recovery_selected_majorant_one I r p k
  have hga:roundH2Gradient a=ᵐ[round n] gradS (r.a k):=
    (memLp_roundSupport (round_support n) (contDiff_gradS (r.smooth k).2.1).continuous).coeFn_toLp
  let E₀:=∫x,t⁻¹*Y x^2+‖gradS Y x‖^2∂round n
  let X x:=‖dw x‖^2*Y x^2
  let Z x:=‖roundH2Gradient U x‖^2*Y x^2
  let A x:=(ζ x)^2*‖roundH2Gradient M x‖^2/(roundH2Value M x)^2*Y x^2
  let B x:=(ζ x)^2*‖roundH2Gradient a x‖^2/(roundH2Value M x)^2*Y x^2
  let W x:=‖S.localizedXiD φ ℓ i t x‖^2*Y x^2
  have hX:=round_positive_trace_integrable hn (hw.2.1.integrable_norm_pow (p:=2) (by norm_num))
    (Eventually.of_forall fun _=>sq_nonneg _) hY ht.1 hH hDw
  have hZ:=round_positive_trace_integrable hn (hF.2.1.integrable_norm_pow (p:=2) (by norm_num))
    (Eventually.of_forall fun _=>sq_nonneg _) hY ht.1 (show 0≤4*H by positivity) hDF
  have hAB:=hMaj I r p Nmin hJ P IN hδ₁ S i hi ht Y hY
  have hζm:Measurable ζ:=measurable_const.smul ((Lp.stronglyMeasurable (roundH2Value U)).measurable.add
    ((activationWeight_smooth K).continuous.measurable.comp (Measurable.of_uncurry_left (P.ctx_measurable i))))
  have hAi:Integrable A (round n):=phase_reciprocal_integrable hζm (Lp.stronglyMeasurable _).measurable hY
    (Lp.memLp (roundH2Gradient M)) hζB hM
  have hBi:Integrable B (round n):=phase_reciprocal_integrable hζm (Lp.stronglyMeasurable _).measurable hY
    (Lp.memLp (roundH2Gradient a)) hζB hM
  obtain ⟨CY,hCY⟩:=norm_ae_bounded_round (round_support n) hY.continuous.continuousOn
  have hYB:∀ᵐ x∂round n,‖Y x^2‖≤(max CY 0)^2:=hCY.mono fun x hx=>by
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs,←Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_max_left _ _)) 2
  have hXi:Integrable X (round n):=(hw.2.1.integrable_norm_pow (p:=2) (by norm_num)).mul_bdd
    (hY.continuous.aestronglyMeasurable.pow 2) hYB
  have hZi:Integrable Z (round n):=(hF.2.1.integrable_norm_pow (p:=2) (by norm_num)).mul_bdd
    (hY.continuous.aestronglyMeasurable.pow 2) hYB
  have hWi:Integrable W (round n):=((S.localizedXi_jet hφ hℓ i hi ht).2.1.integrable_norm_pow (p:=2) (by norm_num)).mul_bdd
    (hY.continuous.aestronglyMeasurable.pow 2) hYB
  let C₂:=(16*ℓ*D*Q)^2
  let C₃:=(16*ℓ*D*N)^2
  let R x:=4*(E^2*(X x+Z x)+C₂*A x+C₃*B x)
  have hRi:Integrable R (round n):=((((hXi.add hZi).const_mul _).add (hAi.const_mul _)).add (hBi.const_mul _)).const_mul _
  have hDom:∀ᵐ x∂round n,W x≤R x:=by
    filter_upwards [hM,hga,hv,hg,hζB] with x hMx hax hFx hDx hζx
    change 1≤roundH2Value M x at hMx
    change roundH2Gradient a x=gradS (r.a k) x at hax
    change roundH2Value U x=F x at hFx
    change roundH2Gradient U x=dF x at hDx
    have hζe:(w x+F x)/2=ζ x:=by change _=(1/2:ℝ)*(roundH2Value U x+w x);rw [hFx];ring
    have hm₀:0<m x:=by
      change 0<(amplitudeLevel i)⁻¹*roundH2Value M x
      exact mul_pos (inv_pos.mpr (amplitudeLevel_pos i)) (lt_of_lt_of_le (by norm_num) hMx)
    obtain ⟨_,u,v,d,e,hu,hv',hd,he,hh,hE'⟩:=phase_localized_Xi_coefficients hℓ hD hE hN hQ hDb hEb hS hφB hφD hQb hQs
      w F f m dw dF dm x (hwB x).1 (hFB x).1
    rw [hζe] at hd he
    have hhB:=phase_localized_Xi_reciprocal_bound hE hD hN hQ hζx.1 hm₀ hℓ hu hv' hd he hh
      (dw x) (dF x) (dm x) (gradS f x)
    have hRatioM:‖dm x‖^2/(m x)^2=‖roundH2Gradient M x‖^2/(roundH2Value M x)^2:=by
      change ‖(amplitudeLevel i)⁻¹ • roundH2Gradient M x‖^2/((amplitudeLevel i)⁻¹*roundH2Value M x)^2=_
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le)]
      field_simp [(amplitudeLevel_pos i).ne', (show 0<roundH2Value M x by linarith only [hMx]).ne']
    have hRatioA:‖gradS f x‖^2/(m x)^2=‖roundH2Gradient a x‖^2/(roundH2Value M x)^2:=by
      change ‖gradS ((amplitudeLevel i)⁻¹ • r.a k) x‖^2/((amplitudeLevel i)⁻¹*roundH2Value M x)^2=_
      rw [gradS_smul _ (r.smooth k).2.1,Pi.smul_apply,←hax,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (amplitudeLevel_pos i).le)]
      field_simp [(amplitudeLevel_pos i).ne', (show 0<roundH2Value M x by linarith only [hMx]).ne']
    have hD':‖S.localizedXiD φ ℓ i t x‖^2≤4*(E^2*(‖dw x‖^2+‖roundH2Gradient U x‖^2)+
        C₂*ζ x^2*(‖roundH2Gradient M x‖^2/(roundH2Value M x)^2)+C₃*ζ x^2*(‖roundH2Gradient a x‖^2/(roundH2Value M x)^2)):=by
      change ‖phaseLocalizedXiD φ ℓ w F f m dw dF dm x‖^2≤_
      rw [hE',←hDx]
      change ‖(u • dw x+v • dF x)+(d • dm x+e • gradS f x)‖^2≤4*(E^2*(‖dw x‖^2+‖dF x‖^2)+C₂*ζ x^2*(‖dm x‖^2/(m x)^2)+C₃*ζ x^2*(‖gradS f x‖^2/(m x)^2)) at hhB
      rw [←hDx,hRatioM,hRatioA] at hhB
      exact hhB
    exact (mul_le_mul_of_nonneg_right hD' (sq_nonneg (Y x))).trans_eq (by unfold R X Z A B;ring)
  change (∫x,W x∂round n)≤C₀*E₀
  refine (integral_mono_ae hWi hRi hDom).trans ?_
  change (∫x,4*(E^2*(X x+Z x)+C₂*A x+C₃*B x)∂round n)≤_
  rw [integral_const_mul]
  have hI1:Integrable (fun x=>E^2*(X x+Z x)) (round n):=(hXi.add hZi).const_mul _
  have hI2:Integrable (fun x=>C₂*A x) (round n):=hAi.const_mul _
  have hI3:Integrable (fun x=>C₃*B x) (round n):=hBi.const_mul _
  have he₁:=integral_add (hI1.add hI2) hI3
  change (∫x,E^2*(X x+Z x)+C₂*A x+C₃*B x∂round n)=
    (∫x,E^2*(X x+Z x)+C₂*A x∂round n)+(∫x,C₃*B x∂round n) at he₁
  have he₂:=integral_add hI1 hI2
  change (∫x,E^2*(X x+Z x)+C₂*A x∂round n)=
    (∫x,E^2*(X x+Z x)∂round n)+(∫x,C₂*A x∂round n) at he₂
  have he₃:=integral_add hXi hZi
  change (∫x,X x+Z x∂round n)=(∫x,X x∂round n)+(∫x,Z x∂round n) at he₃
  rw [he₁,he₂,integral_const_mul,integral_const_mul,integral_const_mul,he₃]
  have h1:(∫ x,X x∂round n)+(∫x,Z x∂round n)≤(5*H/β)*E₀:=by
    exact (add_le_add hX hZ).trans_eq (by unfold β E₀;ring)
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg E))
    (mul_le_mul_of_nonneg_left hAB.1 (sq_nonneg _))) (mul_le_mul_of_nonneg_left hAB.2 (sq_nonneg _))) (by norm_num)).trans_eq
    (by simp only [C₀,C₂,C₃,E₀];ring)
end YauGap.Recovery
