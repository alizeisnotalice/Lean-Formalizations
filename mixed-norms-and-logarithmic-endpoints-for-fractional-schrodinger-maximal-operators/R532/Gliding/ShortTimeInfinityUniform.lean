module
public import R532.Gliding.ShortTimeInfinityConstant

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section

theorem shortDifferenceObserve_uniform {α γ:ℝ}(hγ:1<γ):
    ∃C>0,∀t:ℝ,∀f:GlideSchwartz,∀x:ℝ,
      ‖shortDifferenceObserve α t f x‖≤C*‖(shortWeightedInput 1 γ f).toLp 1‖:=by
  let K:=∫x,shortInverseWeight γ x
  have hK:0≤K:=integral_nonneg (fun x=>(shortInverseWeight_pos γ x).le)
  have hπ:0<2*Real.pi:=by positivity
  refine ⟨2*(2*Real.pi)⁻¹*K+1,by positivity,?_⟩
  intro t f x
  let W:=shortWeightedInput 1 γ f
  let L:=‖W.toLp 1‖
  rw [shortDifferenceObserve_weighted]
  have hI:Integrable (fun η:ℝ=>2*shortInverseWeight γ (2*Real.pi*η)*L):=
    (((shortInverseWeight_integrable hγ).comp_mul_left' hπ.ne').const_mul 2).mul_const L
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫η,2*shortInverseWeight γ (2*Real.pi*η)*L:=by
      apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hI
      apply ae_of_all _
      intro η
      change ‖Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((glidePhase α t η-1)*((shortInverseWeight γ (2*Real.pi*η)):ℂ)*(𝓕 W) η)‖≤_
      rw [norm_mul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,zero_mul,sub_zero,Real.exp_zero,one_mul,norm_mul,Complex.norm_real]
      rw [Real.norm_of_nonneg (shortInverseWeight_pos γ _).le]
      have H:‖(𝓕 W) η‖≤L:=by
        unfold L;rw [SchwartzMap.norm_toLp_one,←congrFun (SchwartzMap.fourier_coe W) η]
        exact Real.norm_fourier_le_integral_norm W η
      have HP:‖glidePhase α t η-1‖≤2:=(norm_sub_le _ _).trans_eq (by rw [glidePhase_norm,norm_one];norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_right HP (shortInverseWeight_pos γ _).le) H (norm_nonneg _) (by positivity [shortInverseWeight_pos γ (2*Real.pi*η)])
    _=2*(2*Real.pi)⁻¹*K*L:=by
      rw [integral_mul_const,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hπ),smul_eq_mul]
      unfold K;ring
    _≤_:=by
      change _≤(2*(2*Real.pi)⁻¹*K+1)*L
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

theorem shortTimeInfinityConstant_uniform {α γ:ℝ}(hγ:1<γ):
    ∃C>0,∀T:ℝ,shortTimeInfinityConstant α γ T≤ENNReal.ofReal C:=by
  obtain ⟨C,hC,hU⟩:=shortDifferenceObserve_uniform (α:=α) hγ
  refine ⟨C,hC,?_⟩
  intro T
  unfold shortTimeInfinityConstant
  apply iSup_le
  intro f
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (shortWeightedInput_nonzero (s:=1) (γ:=γ) f.property))) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [←ENNReal.ofReal_mul hC.le]
  unfold shortDifferenceInfinityNorm
  refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le))
  apply ae_of_all _
  intro x
  unfold shortDifferenceMaximal
  exact iSup_le (fun t=>ENNReal.ofReal_le_ofReal (hU t.val f.val x))

theorem shortTimeInfinityConstant_monotone (α γ:ℝ):Monotone (shortTimeInfinityConstant α γ):=by
  intro T U hTU
  let G:=fun f:{f:GlideSchwartz // f≠0}=>shortDifferenceInfinityNorm α U f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖
  let H:=fun f:{f:GlideSchwartz // f≠0}=>shortDifferenceInfinityNorm α T f.val / ENNReal.ofReal ‖(shortWeightedInput 1 γ f.val).toLp 1‖
  change (⨆f,H f)≤⨆f,G f
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup G f)
  unfold H G
  apply ENNReal.div_le_div_right
  unfold shortDifferenceInfinityNorm
  refine essSup_mono_ae ?_ (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le)) ⟨⊤,Eventually.of_forall (fun _=>le_top)⟩
  apply ae_of_all _
  intro x
  unfold shortDifferenceMaximal
  exact iSup_le (fun t=>le_iSup (fun t:{t:ℝ // |t|≤U}=>ENNReal.ofReal ‖shortDifferenceObserve α t.val f.val x‖) ⟨t.val,t.property.trans hTU⟩)

theorem shortTimeLogLevel_mono_nonneg {A B:ℝ}(hA:0≤A)(hAB:A≤B):
    actualLogLevel 1 A≤actualLogLevel 1 B:=by
  have H:actualJapanese A≤actualJapanese B:=by
    unfold actualJapanese;apply Real.sqrt_le_sqrt;nlinarith only [mul_le_mul hAB hAB hA (hA.trans hAB)]
  change Real.log (Real.exp 1+actualJapanese A)≤Real.log (Real.exp 1+actualJapanese B)
  exact Real.log_le_log (by positivity [Real.exp_pos 1,actualJapanese_ge_one A]) (by linarith)

theorem actual_shortTime_infinity_rate {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃c>0,∃C>0,∀T:ℝ,0<T→T≤1/2→
      ENNReal.ofReal (c*(actualLogLevel 1 (T^(-1/α)))^(1-γ))≤shortTimeInfinityConstant α γ T ∧
      shortTimeInfinityConstant α γ T≤ENNReal.ofReal (C*(actualLogLevel 1 (T^(-1/α)))^(1-γ)):=by
  obtain ⟨c,hc,C,hC,h⟩:=shortTimeInfinityConstant_asymptotic hα hγ
  obtain ⟨U,hU,hUni⟩:=shortTimeInfinityConstant_uniform (α:=α) hγ
  obtain ⟨A₀,hA₀⟩:=eventually_atTop.mp h
  let R:=max 1 A₀
  have hR:1≤R:=le_max_left _ _
  have hR₀:0<R:=zero_lt_one.trans_le hR
  let w:= (actualLogLevel 1 R)^(1-γ)
  have hw:0<w:=Real.rpow_pos_of_pos (actualLogLevel_pos 1 R) _
  refine ⟨c*min 1 w,by positivity,max C (U/w),lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  intro T hT hT₁
  let A:=T^(-1/α)
  have hA₀':0<A:=Real.rpow_pos_of_pos hT _
  have hEq:A^(-α)=T:=by
    unfold A
    rw [← Real.rpow_mul hT.le,show (-1/α)*(-α)=1 by field_simp,Real.rpow_one]
  have hRate:0<(actualLogLevel 1 A)^(1-γ):=Real.rpow_pos_of_pos (actualLogLevel_pos 1 A) _
  change ENNReal.ofReal (c*min 1 w*(actualLogLevel 1 A)^(1-γ))≤shortTimeInfinityConstant α γ T ∧ _
  by_cases hAR:R≤A
  · have H:=hA₀ A ((le_max_right _ _).trans hAR)
    rw [hEq] at H
    refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans H.1,H.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le).trans_eq (mul_one _)) hRate.le
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hRate.le
  · have hAR':A≤R:=(lt_of_not_ge hAR).le
    have hMono:R^(-α)≤A^(-α):=Real.rpow_le_rpow_of_nonpos hA₀' hAR' (by linarith)
    rw [hEq] at hMono
    have H:=hA₀ R (le_max_right _ _)
    have hW:w≤(actualLogLevel 1 A)^(1-γ):=
      Real.rpow_le_rpow_of_nonpos (actualLogLevel_pos 1 A) (shortTimeLogLevel_mono_nonneg hA₀'.le hAR') (by linarith)
    have hQ:(actualLogLevel 1 A)^(1-γ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (actualLogLevel_ge_one 1 A) (by linarith)
    refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans (H.1.trans (shortTimeInfinityConstant_monotone α γ hMono)),
      (hUni T).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · calc
        _≤c*min 1 w*1:=mul_le_mul_of_nonneg_left hQ (by positivity)
        _≤c*w:=by rw [mul_one];exact mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    · calc
        _=(U/w)*w:=by field_simp [hw.ne']
        _≤(U/w)*(actualLogLevel 1 A)^(1-γ):=mul_le_mul_of_nonneg_left hW (by positivity)
        _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) hRate.le

end
end R532
