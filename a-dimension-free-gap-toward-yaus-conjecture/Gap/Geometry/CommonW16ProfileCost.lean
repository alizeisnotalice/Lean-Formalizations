module

public import Gap.Geometry.CommonMixedW20
public import Gap.Geometry.CommonPrimitiveFiniteEnergy

@[expose] public noncomputable section

open MeasureTheory Filter Set Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Recovery YauGap.Comparison
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 2000000 in
/-- The central W16 profile derivative is paid by the positive
component of the same W19 energy. -/
theorem common_w16_profile_cost (X : CommonPhysicalSources hn p pair s ι)
    {a b T L₀ D : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Transport.Range X (a/4) (96*b) T)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b,h z = 0)
    (hL₀ : 0 ≤ L₀) (hDeriv : ∀ z, (deriv h z)^2 ≤ L₀*h z)
    (hD : 0 ≤ D) (hD' : ∀ z, |deriv h z| ≤ D)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] X.weight)
    {E : ℝ} (hE₀ : 0 ≤ E) :
    let μ := volume.restrict (Iic (Real.log T))
    let U w x := h (scalePrimitive X.scale (Real.exp w) x/s)*
      movingPrimitiveEnergy A X.scale (Real.exp w) x/X.scale (Real.exp w) x
    let M t := ∫ x in centralBand (a/4) (96*b) s X.scale t,
      commonCutoffRootCost X (commonProfileDerivative X h t) x ∂weighted ρ
    (∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂X.law ∂μ) ≤ ENNReal.ofReal E →
    Integrable M (logTime T) ∧ s*(∫ t,M t ∂logTime T) ≤ L₀*(96*b)*E := by
  intro μ U M hU
  let τ := weighted ρ
  let v := X.scale
  let F t := commonCutoffRootCost X (commonProfileDerivative X h t)
  let L := L₀*(96*b)
  have hb := ha.trans_le hab
  have hL : 0 ≤ L := mul_nonneg hL₀ (by positivity)
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have he (t : ℝ) :
      (fun x => deriv h (scalePrimitive v t x/s) • (s⁻¹ • scalePrimitiveGradient v t x)) =
          commonProfileDerivative X h t := by
    funext x
    change _ = (deriv h (scalePrimitive v t x/s)/s) • scalePrimitiveGradient v t x
    simp only [smul_smul,div_eq_mul_inv]
  have hi : Integrable M (logTime T) := by
    have hi₀ := actual_common_primitive_cutoff_root_integrable B ha hD hh hhC
      (fun r hr => hSupp r fun hc => hr.not_ge hc.1) hD'
    simpa only [M,v,he] using hi₀
  have hN (t : ℝ) : 0 ≤ M t := integral_nonneg_of_ae (ae_restrict_of_ae
    (pair.2.2.1.2.1.mono fun x hx =>
      mul_nonneg ((X.weight_bounded B.hs.le).1 x) ((pair.2.2.2 x hx).2.1.2.2.1 _)))
  have hLaw : X.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) :=
    (withDensity_congr_ae (hWL.mono fun x hx => congrArg ENNReal.ofReal hx)).symm
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hE₀)).mp
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (ae_of_all _ fun t => mul_nonneg B.hs.le (hN t)),
    Components.time_map B.hT,Real.isOpenEmbedding_exp.measurableEmbedding.lintegral_map]
  have hSet : {w : ℝ | Real.exp w ≤ T} = Iic (Real.log T) :=
    Set.ext fun _ => (Real.le_log_iff_exp_le B.hT).symm
  rw [hSet]
  rw [ENNReal.ofReal_mul hL]
  refine le_trans ?_ (mul_le_mul_right hU (ENNReal.ofReal L))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
  let t := Real.exp w
  let S := centralBand (a/4) (96*b) s v t
  have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hV := (B.time ht).1
  have hR : HasCompactSupport h := hhC
  have hVol : VolumeHOne (commonProfileMask X h t) (commonProfileDerivative X h t) := by
    have hH := volumeHOne_comp_smooth_compact (actual_common_normalized_primitive_HOne X B.hs ht.1 hV) hh hhC
    rw [← he]
    exact hH
  let Cw := ∑ i ∈ X.indices,X.c i*(X.component i).M^4
  have hCw : 0 ≤ Cw := Finset.sum_nonneg fun i hi =>
    mul_nonneg (X.positive i hi).le (pow_nonneg (X.component i).M_nonneg _)
  have hW₀ := (X.weight_bounded B.hs.le).1
  have hWb : ∀ᵐ x ∂τ, 0 ≤ X.weight x ∧ X.weight x ≤ Cw :=
    (X.weight_bounded B.hs.le).2.2.mono fun x hx => ⟨hW₀ x,hx⟩
  have hFi : Integrable (F t) (τ.restrict S) := (actual_central_cutoff_wedge_cost hn p pair hVol hCw
    (X.weight_bounded B.hs.le).2.1 hWb
    (show Continuous (fun _ : Amb n => (0 : RankThree n)) from continuous_const) S).1
  have hFN : 0 ≤ᵐ[τ.restrict S] F t := ae_restrict_of_ae
    (pair.2.2.1.2.1.mono fun x hx => mul_nonneg (hW₀ x) ((pair.2.2.2 x hx).2.1.2.2.1 _))
  have hUmeas : Measurable (U w) := by
    have htU' : t ≤ X.U := by linarith only [ht.1,hV]
    let G (q : ℝ × Amb n) := if q.1 ≤ X.U then s⁻¹ • scalePrimitiveGradient X.scale q.1 q.2 else 0
    have hG : Measurable G := (common_primitive_borel X B.hs).2
    have hAt : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
    have hGrad : Measurable (scalePrimitiveGradient X.scale t) := by
      have hE (x : Amb n) : s • G (t,x) = scalePrimitiveGradient X.scale t x := by
        dsimp only [G]
        rw [ite_eq_left htU',smul_smul,mul_inv_cancel₀ B.hs.ne',one_smul]
      have hm : Measurable (G ∘ fun x : Amb n => (t,x)) := hG.comp hAt
      exact (funext hE) ▸ hm.const_smul s
    have hAct : Continuous (fun q : End n × Amb n => q.1 q.2) := continuous_fst.clm_apply continuous_snd
    have hA := hAct.measurable.comp (pair.2.1.continuous.measurable.prodMk hGrad)
    have hm : Measurable (Function.uncurry (commonProfileMask X h)) :=
      hh.continuous.measurable.comp (common_primitive_borel X B.hs).1
    have hh₀ := slice_measurable hm t
    exact (hh₀.mul (hA.inner hGrad)).div (slice_measurable (X.scale_joint_measurable B.hs.le) t)
  change ENNReal.ofReal (s*(∫ x,F t x ∂τ.restrict S)) ≤ _
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hFi.const_mul _)
    (hFN.mono fun _ hx => mul_nonneg B.hs.le hx),
    hLaw,lintegral_withDensity_eq_lintegral_mul τ hW.meas.ennreal_ofReal hUmeas.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator (Transport.band_measurable X B.hs.le _ _ _)]
  apply lintegral_mono_ae
  filter_upwards [pair.2.2.1.2.1,hWL] with x hx hWx
  have hA := (pair.2.2.2 x hx).2.1.2.2.1
  have hv := (X.temporal B.hs hx ht.1 hV).1
  have hU₀ : 0 ≤ U w x := div_nonneg (mul_nonneg (hRange _).1 (hA _)) hv.le
  by_cases hS : x ∈ S
  · rw [indicator_of_mem hS]
    change ENNReal.ofReal (s*F t x) ≤ ENNReal.ofReal L*(ENNReal.ofReal (W x)*ENNReal.ofReal (U w x))
    rw [← ENNReal.ofReal_mul (hW.pos x hx),← ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    let z := scalePrimitive v t x/s
    let d := scalePrimitiveGradient v t x
    let Eₓ := ⟪A x d,d⟫_ℝ
    have hD₀ : 0 ≤ Eₓ := hA _
    have hN : s*(F t x) = X.weight x*((deriv h z)^2/s)*Eₓ := by
      unfold F commonCutoffRootCost commonProfileDerivative
      change s*(X.weight x*⟪A x ((deriv h z/s) • d),(deriv h z/s) • d⟫_ℝ) = _
      rw [map_smul,real_inner_smul_left,real_inner_smul_right]
      unfold Eₓ
      field_simp [B.hs.ne']
    rw [hN,hWx]
    have hDer := hDeriv z
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDer B.hs.le) (hW₀ x)) hD₀
    refine h'.trans ?_
    change X.weight x*(L₀*h z/s)*Eₓ ≤ L*(X.weight x*(h z*Eₓ/v t x))
    apply (mul_le_mul_iff_right₀ (mul_pos B.hs hv)).mp
    have hBv : v t x ≤ (96*b)*s := hS.2
    have hProduct := mul_le_mul_of_nonneg_left hBv
      (show 0 ≤ X.weight x*L₀*h z*Eₓ by positivity [hW₀ x,(hRange z).1])
    calc
      _ = X.weight x*L₀*h z*Eₓ*v t x := by unfold v; field_simp [B.hs.ne']
      _ ≤ X.weight x*L₀*h z*Eₓ*((96*b)*s) := hProduct
      _ = _ := by unfold L v; field_simp [hv.ne']
  · rw [indicator_of_notMem hS]
    exact bot_le

end YauGap.Geometry
