module
public import R532.ActualFocusingStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualFocusingNormalizedSymbol (α t:ℝ)(ξ:ℝ):ℂ:=
  actualFocusingSymbol α 1 t (ξ/(2*Real.pi))

theorem actualFocusingNormalizedSymbol_smooth (α t:ℝ):
    ContDiff ℝ ∞ (actualFocusingNormalizedSymbol α t):=
  (actualFocusingSymbol_smooth α 1 t).comp (contDiff_id.div_const _)

theorem actualFocusingNormalizedSymbol_eq (α t ξ:ℝ):
    actualFocusingNormalizedSymbol α t ξ=actualFocusingCutoff ξ*Complex.exp (Complex.I*((t*|ξ|^α:ℝ):ℂ)):=by
  unfold actualFocusingNormalizedSymbol actualFocusingSymbol actualPhaseExp
  simp only [show 2*Real.pi*(ξ/(2*Real.pi))=ξ by field_simp [Real.pi_ne_zero],div_one]
  rw [mul_comm ((t*|ξ|^α:ℝ):ℂ) Complex.I]

theorem actualFocusingNormalizedSymbol_compact (α t:ℝ):
    HasCompactSupport (actualFocusingNormalizedSymbol α t):=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  intro ξ hξ
  by_contra H
  exact hξ (by rw [actualFocusingNormalizedSymbol_eq,fractionalAnnular_band _ actualFocusingCutoff_band ξ H,zero_mul])

theorem actualFocusingNormalizedFourierInv (α t z:ℝ):
    (𝓕⁻ (actualFocusingNormalizedSymbol α t)) z=(2*Real.pi:ℝ) • actualFocusingKernel zero_lt_one α t (2*Real.pi*z):=by
  rw [lineFourierInv_function,actualFocusingKernel_integral]
  simp only [one_mul,Real.one_rpow]
  have hEq:(fun ξ=>linePhase ξ z*actualFocusingNormalizedSymbol α t ξ)=
      actualFractionalIntegrand α actualCrossingOuterCutoff (2*Real.pi*z) t:=by
    funext ξ;rw [actualFocusingNormalizedSymbol_eq]
    unfold linePhase actualFocusingCutoff actualFractionalIntegrand actualPhaseExp
    dsimp only
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    rw [show 2*Real.pi*ξ*z=2*Real.pi*z*ξ by ring,mul_comm Complex.I ((t*|ξ|^α:ℝ):ℂ)]
    ring
  rw [hEq,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,show 2*Real.pi*(1/(2*Real.pi))=1 by field_simp [Real.pi_ne_zero]]
  simp

theorem actualFocusing_normalized_convolution (α:ℝ)(T:ℝ→ℝ)(f:LineL2)(x:ℝ):
    fractionalAnnularEvolution α T actualFocusingCutoff f x=
      ∫y,actualFocusingKernel zero_lt_one α (T x) (x-2*Real.pi*y)*f y:=by
  let Q:=actualFocusingNormalizedSymbol α (T x)
  have hI:=lineSmooth_convolution Q (actualFocusingNormalizedSymbol_compact _ _) (actualFocusingNormalizedSymbol_smooth _ _) f (x/(2*Real.pi))
  have he:fractionalAnnularEvolution α T actualFocusingCutoff f x=
      ((2*Real.pi:ℝ)⁻¹:ℝ) • (𝓕⁻ (fun ξ=>Q ξ*(𝓕 f:LineL2) ξ)) (x/(2*Real.pi)):=by
    rw [lineFourierInv_function,←integral_smul]
    unfold fractionalAnnularEvolution actualPhaseEvolution physicalPhaseDensity physicalFrequencyCutoff fractionalPhase
    simp only [one_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by
      dsimp [Q];rw [actualFocusingNormalizedSymbol_eq]
      unfold linePhase
      rw [show 2*Real.pi*ξ*(x/(2*Real.pi))=x*ξ by field_simp [Real.pi_ne_zero] <;> ring]
      rw [Complex.ofReal_add,mul_add,Complex.exp_add,Complex.ofReal_inv,Complex.ofReal_mul,show Complex.I*((x:ℂ)*(ξ:ℂ))=(x:ℂ)*(ξ:ℂ)*Complex.I by ring]
      push_cast
      ring
  rw [he,hI,←integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    change ((2*Real.pi:ℝ)⁻¹:ℝ) • ((𝓕⁻ (actualFocusingNormalizedSymbol α (T x))) (x/(2*Real.pi)-y)*f y)=_
    rw [actualFocusingNormalizedFourierInv,show 2*Real.pi*(x/(2*Real.pi)-y)=x-2*Real.pi*y by field_simp [Real.pi_ne_zero] <;> ring]
    rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_inv]
    have H:((2*Real.pi:ℝ):ℂ)≠0:=by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [H]

theorem actualFocusing_normalized_add (α:ℝ)(T:ℝ→ℝ)(f g:LineL2)(x:ℝ):
    fractionalAnnularEvolution α T actualFocusingCutoff (f+g) x=
      fractionalAnnularEvolution α T actualFocusingCutoff f x+fractionalAnnularEvolution α T actualFocusingCutoff g x:=by
  simp_rw [actualFocusing_normalized_convolution]
  let K:=actualFocusingKernel zero_lt_one α (T x)
  have hI:MemLp (fun y:ℝ=>K (x-2*Real.pi*y)) 2 volume:=by
    have h:=K.memLp 2 (by norm_num) volume
    let G:=fun y:ℝ=>K (x-y)
    have hG:MemLp G 2 volume:=h.comp_measurePreserving ((volume:Measure ℝ).measurePreserving_sub_left x)
    have hMap:Measure.map (fun y:ℝ=>2*Real.pi*y) volume=ENNReal.ofReal ((2*Real.pi)⁻¹) • volume:=by
      rw [Real.map_volume_mul_left Real.two_pi_pos.ne',abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hG':MemLp G 2 (Measure.map (fun y:ℝ=>2*Real.pi*y) volume):=by
      rw [hMap];exact hG.smul_measure ENNReal.ofReal_ne_top
    exact hG'.comp_of_map (measurable_const.mul measurable_id).aemeasurable
  have hf:=hI.integrable_mul (Lp.memLp f)
  have hg:=hI.integrable_mul (Lp.memLp g)
  change (∫y,K (x-2*Real.pi*y)*(f+g) y)=(∫y,K (x-2*Real.pi*y)*f y)+(∫y,K (x-2*Real.pi*y)*g y)
  refine Eq.trans ?_ (integral_add (show Integrable (fun y=>K (x-2*Real.pi*y)*f y) from hf) (show Integrable (fun y=>K (x-2*Real.pi*y)*g y) from hg))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with y hy
  change K (x-2*Real.pi*y)*(f+g) y=K (x-2*Real.pi*y)*f y+K (x-2*Real.pi*y)*g y
  rw [hy,Pi.add_apply,mul_add]

theorem actualFocusing_normalized_inf {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃C>0,∀R≥1,∀T:ℝ→ℝ,∀f:LineL2,∀a≥0,(∀ᵐy∂volume,‖f y‖≤a)→∀x,|T x|≤R→
      ‖fractionalAnnularEvolution α T actualFocusingCutoff f x‖≤C*R^(1/2:ℝ)*a:=by
  obtain ⟨J,hJ,H⟩:=actualFocusingKernel_unit_power hα hα1 (r:=1) (by norm_num) (by norm_num)
  let C:=1+J.toReal/(2*Real.pi)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro R hR T f a ha hf x ht
  let K:=actualFocusingKernel zero_lt_one α (T x)
  have hP:Measurable (fun y:ℝ=>‖K y‖ₑ):=K.continuous.measurable.eNorm
  have hEq:(∫⁻y,‖K (x-2*Real.pi*y)‖ₑ)=ENNReal.ofReal ((2*Real.pi)⁻¹)*(∫⁻y,‖K y‖ₑ):=by
    let G:=fun y:ℝ=>‖K (x-y)‖ₑ
    have hG:Measurable G:=hP.comp (measurable_const.sub measurable_id)
    change (∫⁻y,G (2*Real.pi*y))=_
    rw [←lintegral_map (g:=fun y:ℝ=>2*Real.pi*y) hG (measurable_const.mul measurable_id),Real.map_volume_mul_left Real.two_pi_pos.ne',abs_of_pos (inv_pos.mpr Real.two_pi_pos),
      lintegral_smul_measure,smul_eq_mul]
    rw [((volume:Measure ℝ).measurePreserving_sub_left x).lintegral_comp hP]
  have HB:(∫⁻y,‖K y‖ₑ)≤J*ENNReal.ofReal (R^(1/2:ℝ)):=by
    have HH:=H R hR (T x) ht
    rw [show (1:ℝ)-1/2=1/2 by ring] at HH
    simp only [ENNReal.rpow_one] at HH
    exact HH
  have H':‖fractionalAnnularEvolution α T actualFocusingCutoff f x‖ₑ≤ENNReal.ofReal (C*R^(1/2:ℝ)*a):=by
    rw [actualFocusing_normalized_convolution]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp only [eNorm_mul]
    refine (lintegral_mono_ae (g:=fun y=>‖K (x-2*Real.pi*y)‖ₑ*ENNReal.ofReal a) ?_).trans ?_
    · filter_upwards [hf] with y hy
      exact mul_le_mul_right (by rw [←ofReal_norm];exact ENNReal.ofReal_le_ofReal hy) _
    · simp_rw [mul_comm _ (ENNReal.ofReal a)]
      have hP':Measurable (fun y:ℝ=>‖K (x-2*Real.pi*y)‖ₑ):=hP.comp (measurable_const.sub (measurable_const.mul measurable_id))
      rw [lintegral_const_mul _ hP']
      rw [hEq]
      refine (mul_le_mul_right (mul_le_mul_right HB _) _).trans ?_
      rw [←ENNReal.ofReal_toReal hJ,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul ha]
      apply ENNReal.ofReal_le_ofReal
      unfold C
      have Hpos:0≤R^(1/2:ℝ)*a:=by positivity
      calc
        _=(J.toReal/(2*Real.pi))*(R^(1/2:ℝ)*a):=by ring
        _≤_:=by rw [mul_assoc];exact (mul_le_mul_of_nonneg_right (by linarith: J.toReal/(2*Real.pi)≤1+J.toReal/(2*Real.pi)) Hpos) |> fun h=>by simpa [mul_assoc] using h
  rw [←ofReal_norm] at H'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H'
end
end R532
