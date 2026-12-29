module
public import R532.Gliding.ShortTimeEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section

def shortWeightedInput (s γ:ℝ)(f:GlideSchwartz):GlideSchwartz:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s γ 0 0) f

theorem shortWeightedInverse (s γ:ℝ)(f:GlideSchwartz):
    shortWeightedInput (-s) (-γ) (shortWeightedInput s γ f)=f:=by
  unfold shortWeightedInput
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_temperate _ _ _ _)]
  have H:glidePaperSymbol (-s) (-γ) 0 0 * glidePaperSymbol s γ 0 0 =fun _=>1:=by
    funext η
    change glidePaperSymbol (-s) (-γ) 0 0 η*glidePaperSymbol s γ 0 0 η=1
    rw [mul_comm]
    simpa only [neg_zero] using glidePaperSymbol_neg_inverse s γ 0 0 η
  rw [H];simp

theorem shortInverseWeight_symbol (γ η:ℝ):glidePaperSymbol (-1) (-γ) 0 0 η=((shortInverseWeight γ (2*Real.pi*η)):ℂ):=by
  unfold glidePaperSymbol shortInverseWeight actualLogWeight
  rw [Real.rpow_zero,Real.rpow_zero,mul_one,mul_one,Real.rpow_neg_one]

def shortDifferenceObserve (α t:ℝ)(f:GlideSchwartz)(x:ℝ):ℂ:=glideObserve α t f x-f x

theorem shortDifferenceObserve_integral (α t:ℝ)(f:GlideSchwartz)(x:ℝ):
    shortDifferenceObserve α t f x=∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      ((glidePhase α t η-1)*(𝓕 f) η):=by
  unfold shortDifferenceObserve glideObserve
  rw [Real.fourierInv_eq']
  have hF:(f:GlideSchwartz)=𝓕⁻ (𝓕 f):=by rw [fourierInv_fourier_eq]
  conv_lhs=>rhs;rw [hF]
  rw [glideInverse_integral]
  simp only [Real.inner_apply,smul_eq_mul,glideWaveFourier]
  let P:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)
  let A:=fun η=>P η*(glidePhase α t η*(𝓕 f) η)
  let B:=fun η=>P η*(𝓕 f) η
  have hA:Integrable A:=by
    apply Integrable.bdd_mul (c:=1) (glideWaveFourier_integrable α t f)
    · exact (by unfold P;fun_prop : AEStronglyMeasurable P volume)
    · exact ae_of_all _ (fun η=>by unfold P;rw [Complex.norm_exp];simp)
  have hB:Integrable B:=by
    apply Integrable.bdd_mul (c:=1) (𝓕 f).integrable
    · exact (by unfold P;fun_prop : AEStronglyMeasurable P volume)
    · exact ae_of_all _ (fun η=>by unfold P;rw [Complex.norm_exp];simp)
  have HE:(fun y:ℝ=>Complex.exp ((2*Real.pi*(y*x):ℝ)*Complex.I)*(glidePhase α t y*(𝓕 f) y))=A:=by
    funext y;unfold A P;rw [show 2*Real.pi*(y*x)=2*Real.pi*y*x by ring]
  rw [HE]
  change (∫η,A η)-(∫η,B η)=_
  rw [←integral_sub hA hB]
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by unfold A B P;ring)

theorem shortDifferenceObserve_weighted (α γ t:ℝ)(f:GlideSchwartz)(x:ℝ):
    shortDifferenceObserve α t f x=∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      ((glidePhase α t η-1)*((shortInverseWeight γ (2*Real.pi*η)):ℂ)*(𝓕 (shortWeightedInput 1 γ f)) η):=by
  have H:∀η,(𝓕 f) η=((shortInverseWeight γ (2*Real.pi*η)):ℂ)*(𝓕 (shortWeightedInput 1 γ f)) η:=by
    intro η
    have H':𝓕 f=𝓕 (shortWeightedInput (-1) (-γ) (shortWeightedInput 1 γ f)):=by rw [shortWeightedInverse]
    rw [H']
    conv_lhs=>unfold shortWeightedInput
    rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul,shortInverseWeight_symbol]
    rfl
  rw [shortDifferenceObserve_integral]
  apply integral_congr_ae
  exact ae_of_all _ (fun η=>by dsimp only;rw [H η];ring)

theorem shortDifferenceObserve_upper {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    ∃C>0,∀ᶠ A:ℝ in atTop,∀t:ℝ, |t|≤A^(-α)→∀f:GlideSchwartz,∀x:ℝ,
      ‖shortDifferenceObserve α t f x‖≤C*(actualLogLevel 1 A)^(1-γ)*‖(shortWeightedInput 1 γ f).toLp 1‖:=by
  obtain ⟨C,hC,hBound⟩:=shortDifferenceEnvelope_bound hα hγ
  have hπ:0<2*Real.pi:=by positivity
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hBound] with A hA hBound
  intro t ht f x
  let W:=shortWeightedInput 1 γ f
  let L:=‖W.toLp 1‖
  let T:=A^(-α)
  have hT:0<T:=Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _
  rw [shortDifferenceObserve_weighted]
  have hEnv:=shortDifferenceEnvelope_integrable hα hγ hT.le
  have hI:Integrable (fun η:ℝ=>shortDifferenceEnvelope α γ T (2*Real.pi*η)*L):=
    ((integrable_comp_mul_left_iff _ hπ.ne').mpr hEnv).mul_const L
  have hP:∀η:ℝ,‖glidePhase α t η-1‖≤min 2 (T*|2*Real.pi*η|^α):=by
    intro η
    apply le_min
    · exact (norm_sub_le _ _).trans_eq (by rw [glidePhase_norm,norm_one];norm_num)
    · unfold glidePhase
      rw [mul_comm]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (abs_nonneg _) _)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫η,shortDifferenceEnvelope α γ T (2*Real.pi*η)*L:=by
      apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hI
      apply ae_of_all _
      intro η
      change ‖Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*((glidePhase α t η-1)*((shortInverseWeight γ (2*Real.pi*η)):ℂ)*(𝓕 W) η)‖≤_
      rw [norm_mul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,zero_mul,sub_zero,Real.exp_zero,one_mul,norm_mul,Complex.norm_real]
      rw [Real.norm_of_nonneg (shortInverseWeight_pos γ _).le]
      have H:‖(𝓕 W) η‖≤L:=by
        unfold L
        rw [SchwartzMap.norm_toLp_one]
        rw [←congrFun (SchwartzMap.fourier_coe W) η]
        exact Real.norm_fourier_le_integral_norm W η
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hP η) (shortInverseWeight_pos γ _).le) H (norm_nonneg _) (mul_nonneg (le_min (by norm_num) (by positivity)) (shortInverseWeight_pos γ _).le)
    _=(2*Real.pi)⁻¹*(∫η,shortDifferenceEnvelope α γ T η)*L:=by rw [integral_mul_const,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hπ),smul_eq_mul]
    _≤_:=by
      change (2*Real.pi)⁻¹*(∫η,shortDifferenceEnvelope α γ T η)*L≤(2*Real.pi)⁻¹*C*(actualLogLevel 1 A)^(1-γ)*L
      have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hπ.le)) (show 0≤L from norm_nonneg _)
      exact H.trans_eq (by ring)

end
end R532
