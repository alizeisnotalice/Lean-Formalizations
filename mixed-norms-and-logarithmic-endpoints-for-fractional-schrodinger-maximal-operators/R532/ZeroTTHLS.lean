module
public import R532.ZeroTTGram

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem zeroTT_conj {q:ℝ}(hq:4≤ q):
    let p:=Real.conjExponent q
    1<p ∧ p<q ∧ 1/p-1/q=2*zeroTTWeight q:=by
  dsimp only
  let p:=Real.conjExponent q
  have hq1:1<q:=by linarith
  have hP:=Real.HolderConjugate.conjExponent hq1
  have hp:=hP.symm.lt
  have hinv:=hP.inv_add_inv_eq_one
  have hq0:0<q:=by linarith
  have hpq:p<q:=by
    change q/(q-1)<q
    apply (div_lt_iff₀ (by linarith :0<q-1)).mpr
    nlinarith [mul_pos hq0 (show 0<q-2 by linarith)]
  exact ⟨hp,hpq,by unfold zeroTTWeight; simp only [one_div];linarith⟩

theorem zeroTT_hls_pair {q:ℝ}(hq:4≤ q):
    ∃C>0,∀{g:ℝ→ℂ},Measurable g→Integrable g→∀B≥0,(∀x,‖g x‖≤B)→
      (∫⁻x,‖g x‖ₑ^(Real.conjExponent q))≠⊤→
      (∫⁻x,‖g x‖ₑ*shortInteriorConvolution (shortInteriorFractionalKernel (2*zeroTTWeight q))
        (fun y=>‖g y‖ₑ) x)≤
        ENNReal.ofReal C*((∫⁻x,‖g x‖ₑ^(Real.conjExponent q))^(1/Real.conjExponent q))^(2:ℝ):=by
  let p:=Real.conjExponent q
  obtain ⟨hp,hpq,hD⟩:=zeroTT_conj hq
  have hq0:0<q:=by linarith
  have hp0:0<p:=by linarith
  let D:=1/p-1/q
  have hD0:0<D:=sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  have hDp:D<1/p:=sub_lt_self _ (by positivity)
  let C:ℝ:=(shortInteriorNearConstant D+shortInteriorFarConstant D p)*(6*p*2^(p-1)/(p-1))^(1/q)
  have hC:0<C:=by
    dsimp[C]
    have hN:=shortInteriorNearConstant_pos hD0
    have hF:=shortInteriorFarConstant_pos hp hDp
    positivity
  refine ⟨C,hC,?_⟩
  intro g hg hI B hB hBg hLp
  let G:=fun y:ℝ=>‖g y‖
  let P:=fun x:ℝ=>shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>‖g y‖ₑ) x
  have hG:Measurable G:=hg.norm
  have hEquiv:(∫⁻x,ENNReal.ofReal (G x^p))=∫⁻x,‖g x‖ₑ^p:=by
    apply lintegral_congr
    intro x
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hHLS:=shortInteriorHLS hp hpq G hG (fun x=>norm_nonneg _) hI.norm hB hBg (hEquiv.trans_ne hLp)
  simp only [G,ofReal_norm] at hHLS
  simp only [G] at hEquiv
  rw [hEquiv] at hHLS
  have hP:Measurable P:=shortInteriorConvolution_measurable (shortInteriorFractionalKernel_measurable D) hg.eNorm
  have hConj:Real.HolderConjugate p q:=(Real.HolderConjugate.conjExponent (show 1<q by linarith)).symm
  rw [←hD]
  change (∫⁻x,‖g x‖ₑ*P x)≤_
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hConj hg.eNorm.aemeasurable hP.aemeasurable
  refine H.trans ?_
  have hN:((∫⁻x,‖g x‖ₑ^p)^(1/p))*((∫⁻x,(P x)^q)^(1/q))≤
      ((∫⁻x,‖g x‖ₑ^p)^(1/p))*(ENNReal.ofReal C*((∫⁻x,‖g x‖ₑ^p)^(1/p))):=
    mul_le_mul_right hHLS _
  refine hN.trans_eq ?_
  rw [←mul_assoc,mul_comm _ (ENNReal.ofReal C),mul_assoc,ENNReal.rpow_two,pow_two]

theorem zeroTT_cut_energy {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀N≥1,∀{T:ℝ→ℝ},Measurable T→(∀y z,|T y-T z|≤1)→
      ∀{g:ℝ→ℂ},Measurable g→Integrable g→∀B≥0,(∀y,‖g y‖≤B)→
      (∫⁻x,‖g x‖ₑ^(Real.conjExponent q))≠⊤→
      (∫⁻η,‖zeroTTFrequencyCut α (zeroTTWeight q) N T g η‖ₑ^(2:ℝ))≤
        ENNReal.ofReal C*((∫⁻x,‖g x‖ₑ^(Real.conjExponent q))^(1/Real.conjExponent q))^(2:ℝ):=by
  obtain ⟨A,hA,hK⟩:=zeroTT_kernel_bound hα hα1 hq
  obtain ⟨B,hB,hP⟩:=zeroTT_hls_pair hq
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro N hN T hT ht g hg hI b hb hBg hLp
  let s:=zeroTTWeight q
  let K:=zeroTTFrequencyCut α s N T g
  let P:=shortInteriorConvolution (shortInteriorFractionalKernel (2*s)) (fun y=>‖g y‖ₑ)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hKs:=zeroTT_frequencyCut_mem hα s hN0 hT hg hI
  have hKI:Integrable (fun η=>‖K η‖^2):=by
    have H:=hKs.integrable_norm_rpow (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using H
  have hEq:(∫⁻η,‖K η‖ₑ^(2:ℝ))=‖((∫η,‖K η‖^2):ℂ)‖ₑ:=by
    have hCast:(∫η,(‖K η‖:ℂ)^2)=(((∫η,(‖K η‖^2:ℝ)):ℝ):ℂ):=by
      simp_rw [←Complex.ofReal_pow]
      exact integral_ofReal
    rw [←ofReal_norm,hCast,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun η=>sq_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hKI (ae_of_all _ (fun η=>sq_nonneg _))]
    apply lintegral_congr
    intro η
    rw [←ofReal_norm,←Real.rpow_two,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have hRow(y:ℝ):‖∫z,actualSmoothTruncatedKernel zeroTTChi 4 N α (2*s) 0 0 0 (T y-T z) (y-z)*g z‖ₑ≤
      ENNReal.ofReal A*P y:=by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    unfold P shortInteriorConvolution
    have hM:Measurable (fun z:ℝ=>shortInteriorFractionalKernel (2*s) (y-z)*‖g z‖ₑ):=
      ((shortInteriorFractionalKernel_measurable (2*s)).comp (by fun_prop)).mul hg.eNorm
    dsimp only
    rw [←lintegral_const_mul _ hM]
    apply lintegral_mono_ae
    filter_upwards [(volume:Measure ℝ).ae_ne y] with z hz
    have H:=hK N hN (T y-T z) (ht y z) (y-z) (sub_ne_zero.mpr hz.symm)
    rw [eNorm_mul,←ofReal_norm,shortInteriorFractionalKernel,←mul_assoc,←ENNReal.ofReal_mul hA.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal H) _
  change (∫⁻η,‖K η‖ₑ^(2:ℝ))≤_
  rw [hEq,zeroTT_gram_identity hα (zeroTTWeight_pos hq).le hN0 hT hg hI]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _≤∫⁻y,ENNReal.ofReal A*(‖g y‖ₑ*P y):=by
      apply lintegral_mono
      intro y
      dsimp only
      rw [eNorm_mul,←ofReal_norm,Complex.norm_conj,ofReal_norm,mul_left_comm]
      exact mul_le_mul_right (hRow y) _
    _=ENNReal.ofReal A*(∫⁻y,‖g y‖ₑ*P y):=by
      have hMeas:Measurable P:=shortInteriorConvolution_measurable (shortInteriorFractionalKernel_measurable (2*s)) hg.eNorm
      exact lintegral_const_mul _ (hg.eNorm.mul hMeas)
    _≤ENNReal.ofReal A*(ENNReal.ofReal B*((∫⁻x,‖g x‖ₑ^(Real.conjExponent q))^(1/Real.conjExponent q))^(2:ℝ)):=
      mul_le_mul_right (hP hg hI b hb hBg hLp) _
    _=_:=by rw [ENNReal.ofReal_mul hA.le,mul_assoc]

end
end R532
