module
public import R532.ShortInteriorLowEvolution

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorConvolution_ne_top {K:ℝ→ℝ≥0∞}(hK:Measurable K)(hInt:(∫⁻x,K x)≠⊤)(g:GlideSchwartz)(x:ℝ):
    shortInteriorConvolution K (fun y=>‖g y‖ₑ) x≠⊤:=by
  let B:ℝ:=(SchwartzMap.seminorm ℂ 0 0) g
  have hB:∀y,‖g y‖ₑ≤ENNReal.ofReal B:=fun y=>by rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℂ g y)
  have hM:Measurable (fun y=>K (x-y)):=hK.comp (by fun_prop)
  have hE:(∫⁻y,K (x-y))=∫⁻y,K y:=(volume.measurePreserving_sub_left x).lintegral_comp hK
  have H:shortInteriorConvolution K (fun y=>‖g y‖ₑ) x≤ENNReal.ofReal B*(∫⁻y,K y):=by
    unfold shortInteriorConvolution
    refine (lintegral_mono (fun y=>mul_le_mul_right (hB y) _)).trans_eq ?_
    rw [lintegral_mul_const _ hM,hE,mul_comm]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hInt) H

theorem shortInteriorLowMax_pointwise {α A:ℝ}(hα:0<α)(hA:0<A)(s γ:ℝ)
    {h:ℝ→ℝ}(hh:Measurable h)(hI:IntegrableOn h (Ioi 0))
    (hB:∀t,|t|≤A^(-α)→∀u>0,u*‖deriv (deriv (shortInteriorLowGeneratorSymbol α s γ A t)) u‖≤|h u|)
    (f:GlideSchwartz)(x:ℝ):
    shortDifferenceMaximal α (A^(-α)) (shortInteriorLowpass A hA f) x≤
      ENNReal.ofReal (2*A^(-α))*
      shortInteriorConvolution (shortInteriorDensityEnvelope h) (fun y=>‖shortInteriorDilation (2*Real.pi) (by positivity) (shortWeightedInput s γ f) y‖ₑ) (x/(2*Real.pi)):=by
  let B:=2*Real.pi
  have hB0:0<B:=by unfold B;positivity
  let g:=shortWeightedInput s γ f
  let G:=shortInteriorDilation B hB0 g
  let K:=shortInteriorDensityEnvelope h
  let Q:=shortInteriorConvolution K (fun y=>‖G y‖ₑ) (x/B)
  have hK:Measurable K:=shortInteriorDensityEnvelope_measurable h hh
  have hKI:(∫⁻y,K y)≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (shortInteriorDensityEnvelope_mass h hh hI)
  have hQ:Q≠⊤:=shortInteriorConvolution_ne_top hK hKI G (x/B)
  let T:=A^(-α)
  have hT:0<T:=Real.rpow_pos_of_pos hA _
  let F:=fun t=>shortDifferenceObserve α t (shortInteriorLowpass A hA f) x
  have hF0:F 0=0:=by
    unfold F;rw [shortDifferenceObserve_integral]
    simp [glidePhase]
  have hD:∀t,HasDerivAt F (Complex.I*shortInteriorComplexMultiplier (fun u=>shortInteriorLowGeneratorSymbol α s γ A t (B*u)) g x) t:=
    fun t=>shortInteriorLowEvolution_crosswalk hα hA s γ t f x
  have hE:∀t,|t|≤T→‖Complex.I*shortInteriorComplexMultiplier (fun u=>shortInteriorLowGeneratorSymbol α s γ A t (B*u)) g x‖≤2*Q.toReal:=by
    intro t ht
    rw [norm_mul,Complex.norm_I,one_mul,shortInteriorComplexMultiplier_scale hB0]
    have H:=shortInteriorComplexMultiplier_domination (shortInteriorLowGeneratorSymbol α s γ A t) h (shortInteriorLowGeneratorSymbol_smooth α s γ A t)
      ((eventually_ge_atTop (2*A)).mono (fun u hu=>shortInteriorLowGeneratorSymbol_zero hA hu _ _ _ _)) hh hI (hB t ht) G (x/B)
    change ‖shortInteriorComplexMultiplier _ G (x/B)‖ₑ≤2*Q at H
    rw [←ofReal_norm,show (2:ℝ≥0∞)*Q=ENNReal.ofReal (2*Q.toReal) by rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_toReal hQ];norm_num] at H
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num:0≤(2:ℝ)) (show 0≤Q.toReal from ENNReal.toReal_nonneg))).mp H
  have hLip:∀t,|t|≤T→‖F t‖≤2*Q.toReal*T:=by
    intro t ht
    have hx:t∈Icc (-T) T:=abs_le.mp ht
    have h0:(0:ℝ)∈Icc (-T) T:=⟨by linarith, hT.le⟩
    have H:‖F t-F 0‖≤(2*Q.toReal)*‖t-0‖:=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ=>(hD τ).hasDerivWithinAt) (fun τ hτ=>hE τ (abs_le.mpr hτ)) (convex_Icc (-T) T) h0 hx
    rw [hF0,sub_zero,sub_zero,Real.norm_eq_abs] at H
    exact H.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  unfold shortDifferenceMaximal
  apply iSup_le
  intro t
  change ENNReal.ofReal ‖F t.val‖≤ENNReal.ofReal (2*T)*Q
  refine (ENNReal.ofReal_le_ofReal (hLip t.val t.property)).trans_eq ?_
  rw [show 2*Q.toReal*T=(2*T)*Q.toReal by ring,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hQ]

theorem shortInteriorLow_upper {α p q s γ:ℝ}(hα:0<α)(hp:1<p)(hpq:p≤q):
    ∃C>0,∀ᶠ A:ℝ in atTop,∀hA:0<A,∀f:GlideSchwartz,
      shortInteriorMaxNorm α (A^(-α)) q (shortInteriorLowpass A hA f)≤
        ENNReal.ofReal (C*A^(-α)*shortInteriorLowBudget (α+1/p-1/q-s) γ A)*shortInteriorLpNorm p (shortWeightedInput s γ f):=by
  let D:=1/p-1/q
  have hq:1<q:=hp.trans_le hpq
  obtain ⟨C,hC,hB⟩:=shortInteriorLowGenerator_density hα (s-D) γ
  obtain ⟨B,hB',hSob⟩:=shortInteriorBessel_sobolev hp hpq
  let K:=2*4*shortInteriorKernelMass*C*B+1
  have hK:0<K:=by unfold K;positivity [shortInteriorKernelMass_nonneg]
  refine ⟨K,hK,?_⟩
  filter_upwards [hB] with A hA
  obtain ⟨hA1,h,hh,hn,hI,hInt,hDer⟩:=hA
  intro hA f
  let g:=shortWeightedInput (s-D) γ f
  let G:=shortInteriorDilation (2*Real.pi) (by positivity) g
  let E:=shortInteriorDensityEnvelope h
  let P:=shortInteriorLowBudget (α-(s-D)) γ A
  have hP:0<P:=zero_lt_one.trans_le (le_max_left _ _)
  have hE:Measurable E:=shortInteriorDensityEnvelope_measurable h hh
  have hConv:Measurable (shortInteriorConvolution E (fun y=>‖G y‖ₑ)):=shortInteriorConvolution_measurable hE G.continuous.measurable.eNorm
  have hPoint:=shortInteriorLowMax_pointwise hα hA (s-D) γ hh hI (fun t ht u hu=>(hDer t ht u hu).trans_eq (abs_of_nonneg (hn u)).symm) f
  have hYoung:=shortInteriorConvolution_young hE G.continuous.measurable.eNorm (p:=q) (q:=q) (r:=1) (by linarith) hq (by norm_num) le_rfl hq.le (by norm_num;ring)
  have hY:=ENNReal.rpow_le_rpow hYoung (by positivity:0≤1/q)
  simp only [ENNReal.rpow_one,div_one,div_self (by linarith:q≠0)] at hY
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one,mul_comm ((∫⁻x,‖G x‖ₑ^q)^(1/q))] at hY
  have hMass:(∫⁻y,E y)≤ENNReal.ofReal (4*shortInteriorKernelMass*C*P):=by
    refine (shortInteriorDensityEnvelope_mass h hh hI).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hEq:(∫u in Ioi 0,|h u|)=(∫u in Ioi 0,h u):=integral_congr_ae (ae_of_all _ fun u=>abs_of_nonneg (hn u))
    rw [hEq,mul_assoc (4*shortInteriorKernelMass)]
    exact mul_le_mul_of_nonneg_left hInt (by positivity [shortInteriorKernelMass_nonneg])
  have hSob':shortInteriorLpNorm q g≤ENNReal.ofReal B*shortInteriorLpNorm p (shortWeightedInput s γ f):=by
    have he:g=shortWeightedInput (-D) 0 (shortWeightedInput s γ f):=by
      unfold g shortWeightedInput
      rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_temperate _ _ _ _)]
      have he:glidePaperSymbol (s-D) γ 0 0=glidePaperSymbol (-D) 0 0 0 * glidePaperSymbol s γ 0 0:=by
        funext η;change glidePaperSymbol (s-D) γ 0 0 η=glidePaperSymbol (-D) 0 0 0 η*glidePaperSymbol s γ 0 0 η
        unfold glidePaperSymbol actualLogWeight
        simp only [Real.rpow_zero,mul_one]
        rw [show s-D=s+(-D) by ring,Real.rpow_add (zero_lt_one.trans_le (actualJapanese_ge_one _))]
        push_cast;ring
      rw [he]
    rw [he];exact hSob _
  unfold shortInteriorMaxNorm
  refine (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPoint x) (by linarith))) (by positivity:0≤1/q)).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤q)]
  have hMeas:Measurable (fun x=> (shortInteriorConvolution E (fun y=>‖G y‖ₑ) (x/(2*Real.pi)))^q):=(hConv.comp (by fun_prop)).pow_const _
  rw [lintegral_const_mul _ hMeas,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one]
  have hScale:(∫⁻x,(shortInteriorConvolution E (fun y=>‖G y‖ₑ) (x/(2*Real.pi)))^q)=ENNReal.ofReal (2*Real.pi)*(∫⁻x,(shortInteriorConvolution E (fun y=>‖G y‖ₑ) x)^q):=by
    simp_rw [div_eq_inv_mul]
    rw [shortInteriorLIntegral_scale (by positivity) (hConv.pow_const _),inv_inv]
  rw [hScale,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine (mul_le_mul_right (mul_le_mul_right hY _) _).trans ?_
  change ENNReal.ofReal (2*A^(-α))*(ENNReal.ofReal ((2*Real.pi)^(1/q))*((∫⁻y,E y)*shortInteriorLpNorm q G))≤_
  rw [show G=shortInteriorDilation (2*Real.pi) (by positivity) g from rfl,shortInteriorLpNorm_dilation (by positivity) (by linarith)]
  have hS:ENNReal.ofReal ((2*Real.pi)^(1/q))*ENNReal.ofReal ((2*Real.pi)^(-1/q))=1:=by rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add (by positivity),show 1/q+ -1/q=0 by ring,Real.rpow_zero,ENNReal.ofReal_one]
  calc
    _=ENNReal.ofReal (2*A^(-α))*((∫⁻y,E y)*(ENNReal.ofReal ((2*Real.pi)^(1/q))*ENNReal.ofReal ((2*Real.pi)^(-1/q)))*shortInteriorLpNorm q g):=by ac_rfl
    _≤_:=by
      rw [hS,mul_one]
      refine (mul_le_mul_right (mul_le_mul' hMass hSob') _).trans ?_
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←mul_assoc,←ENNReal.ofReal_mul (by positivity [shortInteriorKernelMass_nonneg])]
      apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _)
      have hP':P=shortInteriorLowBudget (α+1/p-1/q-s) γ A:=by unfold P D;congr 1;ring
      rw [hP']
      unfold K
      nlinarith [show 0≤A^(-α)*shortInteriorLowBudget (α+1/p-1/q-s) γ A by rw [←hP'];positivity]

end
end R532
