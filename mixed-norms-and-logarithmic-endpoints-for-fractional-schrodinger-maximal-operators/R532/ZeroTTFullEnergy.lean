module
public import R532.ZeroTTHLS

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem zeroTT_full_energy {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y z,|T y-T z|≤1)→
      ∀{g:ℝ→ℂ},Measurable g→Integrable g→∀B≥0,(∀y,‖g y‖≤B)→
      (∫⁻x,‖g x‖ₑ^(Real.conjExponent q))≠⊤→
      (∫⁻η,‖adjointFrequency α (zeroTTWeight q) T g η‖ₑ^(2:ℝ))≤
        ENNReal.ofReal C*((∫⁻x,‖g x‖ₑ^(Real.conjExponent q))^(1/Real.conjExponent q))^(2:ℝ):=by
  obtain ⟨C,hC,hCut⟩:=zeroTT_cut_energy hα hα1 hq
  refine ⟨C,hC,?_⟩
  intro T hT ht g hg hI B hB hb hLp
  let s:=zeroTTWeight q
  let Z:=adjointFrequency α s T g
  let N:=fun n:ℕ=>(2*Real.pi+1)*((n:ℝ)+1)
  have hN(n:ℕ):1≤N n:=by
    unfold N
    nlinarith [Real.pi_pos,show 0≤(n:ℝ) by positivity,mul_nonneg Real.pi_pos.le (show 0≤(n:ℝ) by positivity)]
  let F:=fun n:ℕ=>fun η:ℝ=>‖zeroTTFrequencyCut α s (N n) T g η‖ₑ^(2:ℝ)
  have hF:∀n,Measurable (F n):=fun n=>(zeroTT_frequencyCut_continuous hα s (N n) hT hg hI).measurable.eNorm.pow_const _
  have H(η:ℝ):atTop.liminf (fun n=>F n η)=‖Z η‖ₑ^(2:ℝ):=by
    obtain ⟨n₀,hn₀⟩:=exists_nat_gt |η|
    have hEvent:(fun n=>F n η)=ᶠ[atTop](fun _=>‖Z η‖ₑ^(2:ℝ)):=by
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hnn:(n₀:ℝ)≤n:=by exact_mod_cast hn
      have hL:|2*Real.pi*η|≤N n:=by
        rw [abs_mul,abs_of_pos (by positivity:0<2*Real.pi)]
        unfold N
        nlinarith [mul_le_mul_of_nonneg_left (show |η|≤(n:ℝ) by linarith) (show 0≤2*Real.pi by positivity),Real.pi_pos,show 0≤(n:ℝ) by positivity]
      have hCut:|2*Real.pi*η/N n|≤1:=by rw [abs_div,abs_of_pos (zero_lt_one.trans_le (hN n)),div_le_one (zero_lt_one.trans_le (hN n))];exact hL
      simp [F,zeroTTFrequencyCut,actualEndpointCutoff_one _ hCut,Z]
    exact (liminf_congr hEvent).trans (liminf_const _)
  have hLim:=lintegral_liminf_le (μ:=volume) (u:=atTop) hF
  simp_rw [H] at hLim
  refine hLim.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans ?_)
  exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (fun n=>hCut (N n) (hN n) hT ht hg hI B hB hb hLp))

theorem zeroTT_pair_bound {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y z,|T y-T z|≤1)→
      ∀{g:ℝ→ℂ},Measurable g→Integrable g→∀B≥0,(∀y,‖g y‖≤B)→
      MemLp g (ENNReal.ofReal (Real.conjExponent q)) volume→∀f:GlideSchwartz,
      ‖∫y,(starRingEnd ℂ (g y))*actualEndpointMultiplier α (zeroTTWeight q) 0 0 0 (T y) y f‖ₑ≤
        ENNReal.ofReal C*eLpNorm g (ENNReal.ofReal (Real.conjExponent q)) volume*eLpNorm f 2 volume:=by
  obtain ⟨C,hC,hEn⟩:=zeroTT_full_energy hα hα1 hq
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro T hT ht g hg hI B hB hb hLp f
  let s:=zeroTTWeight q
  let p:=Real.conjExponent q
  have hp:1<p:=(zeroTT_conj hq).1
  have hp0:0<p:=by linarith
  let Z:=adjointFrequency α s T g
  have hZ:Measurable Z:=(adjointFrequency_continuous hα s hT hg hI).measurable
  have hpN:eLpNorm g (ENNReal.ofReal p) volume=(∫⁻x,‖g x‖ₑ^p)^(1/p):=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,ENNReal.toReal_ofReal hp0.le]
  have hgfin:(∫⁻x,‖g x‖ₑ^p)≠⊤:=by
    intro h
    have hf:=hLp.eLpNorm_lt_top.ne
    rw [hpN,h,ENNReal.top_rpow_of_pos (by positivity)] at hf
    exact hf rfl
  have HE:=hEn hT ht hg hI B hB hb hgfin
  have heNorm:eLpNorm Z 2 volume=(∫⁻η,‖Z η‖ₑ^(2:ℝ))^(1/2:ℝ):=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hZ.aestronglyMeasurable,ENNReal.toReal_ofNat]
  have hS:=ENNReal.rpow_le_rpow HE (by norm_num:0≤(1/2:ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul,show (2:ℝ)*(1/2)=1 by norm_num,
    ENNReal.rpow_one,←hpN] at hS
  have hZZ:eLpNorm Z 2 volume≤ENNReal.ofReal (Real.sqrt C)*eLpNorm g (ENNReal.ofReal p) volume:=by
    rw [heNorm,Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num)]
    exact hS
  let v:GlideSchwartz:=𝓕 f
  have hPair:=adjointFrequency_bilinear hα (zeroTTWeight_pos hq).le hT hg hI v
  rw [fourierInv_fourier_eq] at hPair
  rw [←hPair]
  have hConj:Real.HolderConjugate 2 2:=by rw [Real.holderConjugate_iff];norm_num
  letI:ENNReal.HolderConjugate (2:ℝ≥0∞) 2:=by simpa only [ENNReal.ofReal_ofNat] using hConj.ennrealOfReal
  have hCnorm:eLpNorm (fun η=>starRingEnd ℂ (Z η)) 2 volume=eLpNorm Z 2 volume:=by
    exact eLpNorm_congr_norm_ae ((Complex.continuous_conj.measurable.comp hZ).aestronglyMeasurable) hZ.aestronglyMeasurable
      (ae_of_all _ (fun η=>Complex.norm_conj (Z η)))
  have hVnorm:eLpNorm v 2 volume=eLpNorm f 2 volume:=by
    have H:=SchwartzMap.norm_fourier_toL2_eq f
    rw [SchwartzMap.norm_toLp,SchwartzMap.norm_toLp] at H
    exact (ENNReal.toReal_eq_toReal_iff' (v.eLpNorm_lt_top 2 volume).ne (f.eLpNorm_lt_top 2 volume).ne).mp H
  have H:=shortDual_integral_bound (p:=2) (q:=2) ((Complex.continuous_conj.measurable.comp hZ).aestronglyMeasurable) v.continuous.aestronglyMeasurable
  change ‖∫η,(starRingEnd ℂ (Z η))*v η‖ₑ≤_
  change ‖∫η,(starRingEnd ℂ (Z η))*v η‖ₑ≤eLpNorm (fun η=>starRingEnd ℂ (Z η)) 2 volume*eLpNorm v 2 volume at H
  rw [hCnorm,hVnorm] at H
  exact H.trans (mul_le_mul_left hZZ _)

end
end R532
