module
public import R604.HelperHilbertActualSignedPhysical
public import R604.ActualLineFiniteBounds
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal SchwartzMap Topology FourierTransform InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

theorem compactHilbert_radial_line_majorant {n:ℕ}(v:Ambient n)(hv:v≠0)(f:AmbientPacket n)(x:Ambient n):
    (∫⁻t:ℝ,ENNReal.ofReal (radialEnvelope 1 t)*ENNReal.ofReal ‖f (x-t • v)‖)≤16*lineMaximal {v} f x:=by
  let g:=fun t:ℝ=>‖f (x-t • v)‖
  have hg:Measurable g:=(f.continuous.comp (by fun_prop)).measurable.norm
  have hG:Integrable g:=(actual_schwartz_line_integrable v hv f x).norm
  have hB:=radialEnvelope_integral_le (a:=1) (by norm_num) 0 (fun t=>ENNReal.ofReal (g t)) hg.ennreal_ofReal
  have hEq:∀t:ℝ,radialEnvelope 1 (0-t)=radialEnvelope 1 t:=by intro t;unfold radialEnvelope;rw [zero_sub,neg_sq]
  simp_rw [hEq] at hB
  apply hB.trans
  apply mul_le_mul' le_rfl
  rw [realCenteredHL_allRadii _ hg.ennreal_ofReal]
  unfold lineMaximal
  simp only [Finset.mem_singleton,iSup_iSup_eq_left]
  refine iSup_le fun r=>iSup_le fun hr=>?_
  have H:=realHardAverage_eq_realBallAvg g (fun _=>norm_nonneg _) 0 hr (hG.mono_measure Measure.restrict_le_self)
  rw [←H]
  have hE:(2*r)⁻¹*(∫t in -r..r,g (0-t))=lineAverage (-v) r f x:=by
    unfold lineAverage g
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [zero_sub,neg_smul,smul_neg]
  rw [hE,show -v=(-1:ℝ) • v by simp,lineAverage_smul v (-1) r (by norm_num) hr]
  norm_num only [abs_neg,abs_one,one_mul]
  simpa using le_iSup_of_le r (le_iSup_of_le hr (le_refl (ENNReal.ofReal (lineAverage v r f x))))

theorem sharpHilbert_line_rep_at_one {n:ℕ}(v:Ambient n)(f:Ambient n→ℂ)(x:Ambient n):
    lineHilbertTruncation v 1 f x=∫t:ℝ,sharpHilbertKernel 1 t*f (x-t • v):=by
  unfold lineHilbertTruncation sharpHilbertKernel
  rw [←integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht:1 < |t|
  · rw [indicator_of_mem ht,if_pos ht,Complex.real_smul]
  · rw [indicator_of_notMem ht,if_neg ht,zero_mul]

theorem compactHilbert_physical_error_bound {n:ℕ}:
    ∃C:ℝ,0≤C∧∀(v:Ambient n),v≠0→∀(f:AmbientPacket n)(x:Ambient n),
    ENNReal.ofReal ‖lineHilbertTruncation v 1 f x-(∫t:ℝ,(compactHilbertSine t:ℂ)*f (x-t • v))‖≤
      (ENNReal.ofReal C)*lineMaximal {v} f x:=by
  obtain ⟨C,hC,H⟩:=compactHilbertSine_error_radial
  refine ⟨16*C,by positivity,?_⟩
  intro v hv f x
  let g:=fun t:ℝ=>f (x-t • v)
  have hg:Integrable g:=actual_schwartz_line_integrable v hv f x
  have hSharp:∀t:ℝ,‖sharpHilbertKernel 1 t‖≤1:=by
    intro t;unfold sharpHilbertKernel
    split_ifs with ht
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_mul,abs_of_pos Real.pi_pos]
      apply inv_le_one_of_one_le₀
      nlinarith [Real.pi_gt_three]
    · simp
  have hSharpI:Integrable (fun t=>sharpHilbertKernel 1 t*g t):=
    hg.bdd_mul ((sharpHilbertKernel_measurable _).aestronglyMeasurable) (ae_of_all _ hSharp)
  have hSineM:Measurable (fun t:ℝ=>(compactHilbertSine t:ℂ)) :=by
    rw [show (fun t:ℝ=>(compactHilbertSine t:ℂ))=𝓕⁻ compactHilbertSymbol from funext (fun t=>(compactHilbert_inverse_sine t).symm)]
    have hF:Continuous (𝓕 compactHilbertSymbol):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ compactHilbertSymbol_integrable
    have hInv:(𝓕⁻ compactHilbertSymbol)=fun t=> (𝓕 compactHilbertSymbol) (-t):=by funext t;exact Real.fourierInv_eq_fourier_neg _ _
    rw [hInv]
    exact (hF.comp continuous_neg).measurable
  have hSineI:Integrable (fun t=>(compactHilbertSine t:ℂ)*g t):=
    hg.bdd_mul hSineM.aestronglyMeasurable (ae_of_all _ fun t=>by rw [Complex.norm_real,Real.norm_eq_abs];exact compactHilbertSine_bound _)
  rw [sharpHilbert_line_rep_at_one,←integral_sub hSharpI hSineI]
  let K:=fun t:ℝ=>(sharpHilbertKernel 1 t-(compactHilbertSine t:ℂ))*g t
  have hK:Integrable K:=by
    convert hSharpI.sub hSineI using 1;funext t;unfold K;rw [sub_mul];rfl
  have hEq:(fun t:ℝ=>sharpHilbertKernel 1 t*g t-(compactHilbertSine t:ℂ)*g t)=K:=by funext t;unfold K;rw [sub_mul]
  rw [hEq]
  apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm K)).trans
  rw [ofReal_integral_eq_lintegral_ofReal hK.norm (ae_of_all _ fun _=>norm_nonneg _)]
  have hPt:∀t:ℝ,ENNReal.ofReal ‖K t‖≤ENNReal.ofReal C*(ENNReal.ofReal (radialEnvelope 1 t)*ENNReal.ofReal ‖g t‖):=by
    intro t
    unfold K
    rw [norm_mul,ENNReal.ofReal_mul (norm_nonneg _),←mul_assoc,←ENNReal.ofReal_mul hC]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (H t)) le_rfl
  apply (lintegral_mono hPt).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul' le_rfl (compactHilbert_radial_line_majorant v hv f x)).trans_eq
  rw [ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ)),ENNReal.ofReal_ofNat]
  ring

end
end R604
