module
public import R532.ActualCrossingFull

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualLorentzPower_mono_norm {X:Type*}[MeasurableSpace X](μ:Measure X)
    (f g:X→ℂ)(h:∀x,‖f x‖≤‖g x‖)(hv:ActualTailVanishing μ g){p:ℝ}(hp:0<p):
    actualLorentzPower μ f p≤actualLorentzPower μ g p:=by
  unfold actualLorentzPower
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (actualQuantile_mono_norm μ f g h hv ha) (Real.rpow_nonneg ha.le _))) hp.le) _

theorem actualLorentzStrong_of_bounded (f:ℝ→ℂ)(hf:Measurable f){B:ℝ}(hB:0≤B)(hfb:∀x,‖f x‖≤B)
    {p q:ℝ}(hp:1<p)(hq:0<q)(hqp:p≤q)(hRel:actualCrossingOutputInv p*q=1):
    (∫⁻x,‖f x‖ₑ^q)≤16*(2*actualLorentzPower volume f p)^(q/p):=by
  let I:ℕ→Set ℝ:=fun n=>Icc (-(n:ℝ)) (n:ℝ)
  let F:ℕ→ℝ→ℂ:=fun n=>(I n).indicator f
  have hfV:=actualLorentz_vanishing_bounded volume f hB hfb
  have hFb(n:ℕ)(x:ℝ):‖F n x‖≤‖f x‖:=by
    unfold F;by_cases hx:x∈I n
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,norm_zero];exact norm_nonneg _
  have hFm(n:ℕ):Measurable (F n):=hf.indicator measurableSet_Icc
  have hMem(n:ℕ):MemLp (F n) 2 volume:=by
    have hVol:volume (I n)<⊤:=by unfold I;rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
    letI:IsFiniteMeasure (volume.restrict (I n)):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact hVol⟩
    apply (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
    exact MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hfb)
  have hW(n:ℕ):(∫⁻x,‖F n x‖ₑ^q)≤16*(2*actualLorentzPower volume f p)^(q/p):=by
    have H:=actualLorentzStrong hp hq hqp hRel (hMem n) (hFm n)
    have hD:=actualLorentzDiscrete_from_continuous volume (F n)
      (actualLorentz_vanishing_bounded volume (F n) hB (fun x=>(hFb n x).trans (hfb x))) hp
    have hC:=actualLorentzPower_mono_norm volume (F n) f (hFb n) hfV (by linarith:0<p)
    exact H.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (hD.trans (mul_le_mul_right hC 2)) (by positivity)) 16)
  have he(x:ℝ):atTop.liminf (fun n=>‖F n x‖ₑ^q)=‖f x‖ₑ^q:=by
    have hE:∀ᶠ n:ℕ in atTop,x∈I n:=by
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |x|] with n hn
      exact ⟨(neg_le_neg hn).trans (neg_abs_le x),(le_abs_self x).trans hn⟩
    have HH: (fun n=>‖F n x‖ₑ^q)=ᶠ[atTop](fun _=>‖f x‖ₑ^q):=by
      filter_upwards [hE] with n hn;unfold F;rw [indicator_of_mem hn]
    exact (liminf_congr HH).trans (liminf_const _)
  have H:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(hFm n).enorm.pow_const q)
  simp_rw [he] at H
  exact H.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hW)))

theorem actualEndpoint_zeroLog_uniform_bound {α s:ℝ}(hα:0<α)(hs:0<s)(g:SchwartzMap ℝ ℂ):
    ∃B:ℝ,0≤B∧∀x,actualEndpointMaximal α s 0 0 0 g x≤ENNReal.ofReal B:=by
  let B:ℝ:=1*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi)
  refine ⟨B,div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _=>norm_nonneg _)) Real.two_pi_pos.le,?_⟩
  intro x
  unfold actualEndpointMaximal
  apply iSup_le
  intro q
  apply ENNReal.ofReal_le_ofReal
  have H:=actualCrossingCutoffMultiplier_bound hα hs (fun _=>1) continuous_const (B:=1) (by norm_num)
    (fun ξ=>by rw [norm_one]) (actualEndpointTime (q:ℝ)) x g
  have he:actualEndpointMultiplier α s 0 0 0 (actualEndpointTime (q:ℝ)) x g=
    actualCrossingCutoffMultiplier α s (fun _=>1) (actualEndpointTime (q:ℝ)) x g:=by
    unfold actualEndpointMultiplier actualCrossingCutoffMultiplier
    simp only [one_mul]
  rwa [←he] at H

theorem actualCrossing_full_strong {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):
    ∃C:ℝ,0<C∧∀g:SchwartzMap ℝ ℂ,
      eLpNorm (actualEndpointMaximal α (actualCrossingOrder α p) 0 0 0 g) (ENNReal.ofReal (2*p/(p-1))) volume
      ≤ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal p) volume:=by
  obtain ⟨K,hK,H⟩:=actualCrossing_full_lorentz hα hα1 hp hp3
  let s:=actualCrossingOrder α p
  let q:=2*p/(p-1)
  have hp0:0<p:=by linarith
  have hq:0<q:=div_pos (mul_pos (by norm_num) hp0) (by linarith)
  have hpq:p≤q:=by unfold q;rw [le_div_iff₀ (by linarith)];nlinarith
  have hRel:actualCrossingOutputInv p*q=1:=by unfold actualCrossingOutputInv q;field_simp [show p≠0 by linarith,show p-1≠0 by linarith]
  let L:ℝ≥0∞:=(16:ℝ≥0∞)^(1/q)*(2*K)^(1/p)
  have hL:L≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (by norm_num) hK))
  refine ⟨1+L.toReal,by have H:=ENNReal.toReal_nonneg (a:=L);linarith,?_⟩
  intro g
  have hs:0<s:=actualCrossingOrder_pos hα hα1 hp hp3
  let M:=actualEndpointMaximal α s 0 0 0 g
  let f:ℝ→ℂ:=fun x=>(M x).toReal
  have hM:Measurable M:=actualEndpointMaximal_measurable hα hs 0 0 0 g
  obtain ⟨B,hB,hBM⟩:=actualEndpoint_zeroLog_uniform_bound hα hs g
  have hF(x:ℝ):M x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBM x)
  have hf:Measurable f:=Complex.continuous_ofReal.measurable.comp hM.ennreal_toReal
  have hfb(x:ℝ):‖f x‖≤B:=by
    unfold f;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBM x)).trans_eq (ENNReal.toReal_ofReal hB)
  have he(x:ℝ):‖f x‖ₑ=M x:=by
    unfold f;rw [←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hF x)]
  have hS:=actualLorentzStrong_of_bounded f hf hB hfb (by linarith:1<p) hq hpq hRel
  have hG:actualLorentzPower volume f p≤K*(∫⁻x,‖g x‖ₑ^p):=H g
  have hS':(∫⁻x,(M x)^q)≤16*(2*(K*(∫⁻x,‖g x‖ₑ^p)))^(q/p):=by
    simp_rw [he] at hS
    exact hS.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul_right hG 2) (by positivity)) 16)
  have hN:=ENNReal.rpow_le_rpow hS' (by positivity:0≤1/q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/q),←ENNReal.rpow_mul,
    show q/p*(1/q)=1/p by field_simp [hq.ne',hp0.ne'],←mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),←mul_assoc] at hN
  change eLpNorm M (ENNReal.ofReal q) volume≤_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top hM.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top g.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le,ENNReal.toReal_ofReal hp0.le]
  change (∫⁻x,(M x)^q)^(1/q)≤_
  refine hN.trans ?_
  apply mul_le_mul_left
  change L≤ENNReal.ofReal (1+L.toReal)
  exact (le_of_eq (ENNReal.ofReal_toReal hL).symm).trans (ENNReal.ofReal_le_ofReal (by linarith))

end
end R532
