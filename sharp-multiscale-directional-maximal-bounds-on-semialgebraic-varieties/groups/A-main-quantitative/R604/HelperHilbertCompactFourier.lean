module
public import R604.HelperHilbertCompactEnvelope
public import R604.HelperSignSymbol
public import R604.ActualHilbertL2Pair
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric FourierTransform
open scoped ENNReal ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def compactHilbertSymbol (ξ:ℝ):ℂ:=(-Complex.I)*actualComplexSign ξ*smoothExtraCutoff ξ

theorem compactHilbertSymbol_measurable:Measurable compactHilbertSymbol:=by
  unfold compactHilbertSymbol
  exact (measurable_const.mul actualComplexSign_measurable).mul smoothExtraCutoff.continuous.measurable

theorem compactHilbertSymbol_norm_le (ξ:ℝ):‖compactHilbertSymbol ξ‖≤‖smoothExtraCutoff ξ‖:=by
  unfold compactHilbertSymbol
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (actualComplexSign_norm ξ)

theorem compactHilbertSymbol_integrable:Integrable compactHilbertSymbol:=
  smoothExtraCutoff.integrable.norm.mono' compactHilbertSymbol_measurable.aestronglyMeasurable
    (ae_of_all _ compactHilbertSymbol_norm_le)

theorem compactHilbertSymbol_zero {ξ:ℝ}(hξ:2≤|ξ|):compactHilbertSymbol ξ=0:=by
  simp [compactHilbertSymbol,smoothExtraCutoff_zero hξ]

theorem smoothExtraCutoff_even (t:ℝ):smoothExtraCutoff (-t)=smoothExtraCutoff t:=by
  simp only [smoothExtraCutoff_value,wideCutoffBump.neg]

theorem compactHilbert_inverse_sine (x:ℝ):
    (𝓕⁻ compactHilbertSymbol) x=(compactHilbertSine x:ℂ):=by
  let F:=fun ξ:ℝ=>Complex.exp (2*Real.pi*Complex.I*(ξ:ℂ)*x)*compactHilbertSymbol ξ
  have hInv:(𝓕⁻ compactHilbertSymbol) x=∫ξ,F ξ:=by
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [F,smul_eq_mul]
    congr 2
    push_cast;ring
  have hF:Integrable F:=by
    apply compactHilbertSymbol_integrable.norm.mono'
      ((by fun_prop : Measurable (fun ξ:ℝ=>Complex.exp (2*Real.pi*Complex.I*(ξ:ℂ)*x))).mul compactHilbertSymbol_measurable).aestronglyMeasurable
    filter_upwards [] with ξ
    change ‖Complex.exp (2*Real.pi*Complex.I*(ξ:ℂ)*x)*compactHilbertSymbol ξ‖≤_
    rw [norm_mul,Complex.norm_exp]
    have hE:(2*Real.pi*Complex.I*(ξ:ℂ)*(x:ℂ)).re=0:=by push_cast;simp [Complex.mul_re,Complex.mul_im] <;> ring
    rw [hE,Real.exp_zero,one_mul]
  have hZero:∀ξ:ℝ,3≤|ξ|→F ξ=0:=fun ξ h=>by simp [F,compactHilbertSymbol_zero (by linarith)]
  have hNeg:(∫ξ in Iic (0:ℝ),F ξ)=∫ξ in (0:ℝ)..3,F (-ξ):=by
    have hEq:(∫ξ in Iic (0:ℝ),F ξ)=∫ξ in Ioc (-3:ℝ) 0,F ξ:=by
      apply setIntegral_eq_of_subset_of_ae_diff_eq_zero
      · exact measurableSet_Iic.nullMeasurableSet
      · intro y hy;exact hy.2
      · filter_upwards [] with t
        intro ht
        have ht':t∈Iic (0:ℝ) \ Ioc (-3:ℝ) 0:=ht
        have hle:t≤ -3:=by have h:=ht'.1;exact le_of_not_gt (fun hh=>ht'.2 ⟨hh,h⟩)
        exact hZero t (by rw [abs_of_nonpos (by linarith)];linarith)
    rw [hEq,←intervalIntegral.integral_of_le (by norm_num:(-3:ℝ)≤0)]
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (f:=F) (a:=0) (b:=3)).symm
  have hPos:(∫ξ in Ioi (0:ℝ),F ξ)=∫ξ in (0:ℝ)..3,F ξ:=by
    rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤3)]
    apply setIntegral_eq_of_subset_of_ae_diff_eq_zero
    · exact measurableSet_Ioi.nullMeasurableSet
    · intro y hy;exact hy.1
    · filter_upwards [] with t
      intro ht
      have ht':t∈Ioi (0:ℝ) \ Ioc 0 3:=ht
      have hle:3<t:=lt_of_not_ge (fun hh=>ht'.2 ⟨ht'.1,hh⟩)
      exact hZero t (by rw [abs_of_pos (by linarith)];linarith)
  have hFN:Integrable (fun ξ:ℝ=>F (-ξ)):= (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hF
  rw [hInv,←intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn,hNeg,hPos,
    ←intervalIntegral.integral_add hFN.intervalIntegrable hF.intervalIntegrable]
  unfold compactHilbertSine
  rw [Complex.ofReal_mul,←intervalIntegral.integral_ofReal,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(volume:Measure ℝ).ae_ne 0] with ξ hξ hmem
  have hξpos:0<ξ:=by
    have h:0≤ξ:=by have h':min (0:ℝ) 3 < ξ:=hmem.1;norm_num at h';exact h'.le
    exact lt_of_le_of_ne h hξ.symm
  have hz:¬0 < -ξ:=by linarith
  have hzn:-ξ<0:=by linarith
  unfold F compactHilbertSymbol actualComplexSign
  rw [if_neg hz,if_pos hzn,if_pos hξpos,smoothExtraCutoff_even,smoothExtraCutoff_value]
  have hE:(2*Real.pi*Complex.I*((-ξ:ℝ):ℂ)*(x:ℂ))=-(2*Real.pi*x*ξ:ℝ)*Complex.I:=by push_cast;ring
  have hE':(2*Real.pi*Complex.I*(ξ:ℂ)*(x:ℂ))=(2*Real.pi*x*ξ:ℝ)*Complex.I:=by push_cast;ring
  rw [hE,hE',Complex.exp_mul_I,Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg,Complex.sin_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

end
end R604
