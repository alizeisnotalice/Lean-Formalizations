module
public import Gap.Recovery.ActualPhaseP31CommonTensor
public import Gap.Endpoint.FractionalBandPrimitive
public import Gap.Recovery.RoundPrimitiveRegularization
public import Gap.Geometry.RoundPrimitiveIntegratedEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {X : CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

set_option maxHeartbeats 1600000 in
theorem actual_P31_common_primitive_before (B : Transport.Range X c C T)
    {f:ℝ→ℝ}(hF:∀x,|f x|≤1) (W:ActualP31CommonJet B f)
    {t h:ℝ}(ht:t∈Ioc 0 T)(hh:h∈Ioc 0 1) :
    let U:=actualP31CommonPrimitive W h t hh.1 ht
    let M:=massConstant C*h^Comparison.gainExponent
    (∀ᵐx∂round n,roundH2Value U x∈Icc 0 M) ∧
      s*‖roundH2Gradient U‖^2≤M*(∫x,W.val t x∂weighted ρ) := by
  intro U M
  let μ:=round n
  let g x:=ρ x*W.val t x
  let l:=h*t
  let hG:=actualP31CommonSourceLp W t ht
  let z:=closedRecoveryPrimitive hn (mul_nonneg hh.1.le ht.1.le) hG
  have hρ:0<p.upper := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  have hBnd (x:Amb n)(hx:‖x‖=Real.sqrt n):g x∈Icc 0 (2*p.upper) := by
    have hρx:0≤ρ x:=(pair.2.2.2 x hx).1.le
    exact ⟨mul_nonneg hρx (W.bounded t x).1,(mul_le_mul (p.le_upper x hx) (W.bounded t x).2 (W.bounded t x).1 hρ.le).trans_eq (mul_comm _ _)⟩
  have hg:Measurable g:=pair.1.continuous.measurable.mul (Measurable.of_uncurry_left W.measurable_val)
  have hDom : g≤ᵐ[μ] (1:ℝ) • commonBandVolumeDensity X (centralBand c C s X.scale t):=by
    filter_upwards [round_support n,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (W.val_eq t ht)] with x hx he
    by_cases hb:x∈centralBand c C s X.scale t
    · have hW : W.val t x≤X.weight x:=by
        rw [he]
        refine mul_le_of_le_one_right ((X.weight_bounded B.hs.le).1 x) ?_
        simpa only [commonScaleFactor,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF (X.scale t x/s)) 2
      simpa only [g,commonBandVolumeDensity,indicator_of_mem hb,one_smul] using
        mul_le_mul_of_nonneg_left hW (pair.2.2.2 x hx).1.le
    · simp [g,(W.support t ht x hb).1,commonBandVolumeDensity,indicator_of_notMem hb]
  have hDom' : g≤ᵐ[μ] (s/s) • commonBandVolumeDensity X (centralBand c C s X.scale t):=by
    rw [div_self B.hs.ne']
    exact hDom
  have hJ (x:Amb n)(hx:‖x‖=Real.sqrt n):positiveHeatPrimitive n l g x≤ENNReal.ofReal (s*M):=
    (X.fractional_band_volume_primitive B ht hh B.hs.le (hG.integrable (by norm_num)) hDom' hx).trans_eq (by unfold M;congr 1;ring)
  have hl:0<l:=mul_pos hh.1 ht.1
  have hP (x:Amb n)(hx:‖x‖=Real.sqrt n):
      Endpoint.roundHeatPrimitive n l g x=(positiveHeatPrimitive n l g x).toReal :=by
    unfold Endpoint.roundHeatPrimitive positiveHeatPrimitive
    rw [intervalIntegral.integral_of_le hl.le]
    have hm:Measurable (fun v:ℝ=>heatApply (kernel n) v g x):=
      (round_heat_borel_trajectory (g:=fun _=>g) (hg.comp measurable_snd) (v:=id) measurable_id).comp
        (measurable_id.prodMk measurable_const)
    have hPos:0≤ᵐ[volume.restrict (Ioc 0 l)] fun v=>heatApply (kernel n) v g x:=
      (ae_restrict_mem measurableSet_Ioc).mono fun v hv=>(round_heat_borel_positive_bound hn hg hBnd hv.1 hx).1
    exact integral_eq_lintegral_of_nonneg_ae hPos hm.aestronglyMeasurable
  have hz:roundH2Value z=ᵐ[μ] Endpoint.roundHeatPrimitive n l g := by
    change roundH2Value (roundPrimitiveGraphMap hn hl.le (hG.toLp g))=ᵐ[μ] _
    rw [(roundPrimitiveGraphMap_spec hn hl.le (hG.toLp g)).1]
    exact round_primitive_bounded_rep hn (M:=2*p.upper) hl.le (by positivity) hG
      ((round_support n).mono fun x hx=>by rw [abs_of_nonneg (hBnd x hx).1];exact (hBnd x hx).2)
  have hM:0≤M:=by
    unfold M
    exact mul_nonneg (by unfold massConstant;have hC:0<C:=B.hc.trans_le B.hcc;positivity) (Real.rpow_nonneg hh.1.le _)
  have hZ:∀ᵐx∂μ,roundH2Value z x∈Icc 0 (s*M) :=by
    filter_upwards [round_support n,hz] with x hx he
    rw [he,hP x hx]
    exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top (hJ x hx)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg B.hs.le hM))⟩
  have hU:U=s⁻¹ • z:=rfl
  refine ⟨?_,?_⟩
  · rw [hU,map_smul]
    filter_upwards [Lp.coeFn_smul s⁻¹ (roundH2Value z),hZ] with x hx hz
    rw [hx,Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_nonneg (inv_nonneg.mpr B.hs.le) hz.1,
      (mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.mpr B.hs.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ B.hs.ne',one_mul])⟩
  · have hV:‖roundH2Gradient z‖^2≤(s*M)*(∫x,g x∂μ):=by
      let F:=hG.toLp g
      have hD:roundH2D n z=F-roundHeatL2At hn l F:=(roundPrimitiveGraphMap_spec hn hl.le F).2
      have hhP:roundHeatL2At hn l F=ᵐ[μ] heatApply (kernel n) l g := by
        change roundHeatOperator (actual_heat_kernel hn) l F=ᵐ[μ] _
        rw [roundHeatOperator,dite_eq_left hl]
        exact (roundHeatL2_ae (actual_heat_kernel hn) hl F).trans (ae_of_all _ fun x=>round_heat_borel_congr hG.coeFn_toLp hl x)
      rw [←real_inner_self_eq_norm_sq,←round_graph_green hn z z,hD,L2.inner_def]
      have hL:Integrable (fun x=>⟪roundH2Value z x,(F-roundHeatL2At hn l F) x⟫_ℝ) μ:=L2.integrable_inner _ _
      rw [←integral_const_mul]
      apply integral_mono_ae hL ((hG.integrable (by norm_num)).const_mul _)
      filter_upwards [hZ,hG.coeFn_toLp,hhP,Lp.coeFn_sub F (roundHeatL2At hn l F),round_support n] with x hZx hFx hPx hSub hx
      rw [hSub,Pi.sub_apply,hFx,hPx,real_inner_comm,RCLike.inner_apply,RCLike.conj_to_real]
      have hp:0≤heatApply (kernel n) l g x:=(round_heat_borel_positive_bound hn hg hBnd hl hx).1
      have hgf:0≤g x:=(hBnd x hx).1
      nlinarith only [mul_nonneg hp hZx.1,mul_nonneg hgf (sub_nonneg.mpr hZx.2)]
    rw [hU,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.hs.le)]
    have hEq:s*(s⁻¹*‖roundH2Gradient z‖)^2=s⁻¹*‖roundH2Gradient z‖^2:=by field_simp [B.hs.ne'] <;> ring
    rw [hEq]
    refine (mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr B.hs.le)).trans_eq ?_
    rw [weighted_integral_eq_mul pair]
    change s⁻¹*(s*M*(∫ x,g x∂μ))=M*(∫ x,g x∂μ)
    rw [←mul_assoc s⁻¹,←mul_assoc s⁻¹,inv_mul_cancel₀ B.hs.ne',one_mul]

end YauGap.Recovery
