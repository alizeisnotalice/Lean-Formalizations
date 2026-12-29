module
public import R532.OtherEdge.ShiftKernel
public import R532.CFJLZ36AdjointOverlap

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36 FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def lpConvolution (s:ℝ)(j:ℕ)(f:ℝ→ℂ)(x:ℝ):ℂ:=∫y,lpKernel s j (x-y)*f y

theorem lpConvolution_eq (s:ℝ)(j:ℕ)(f:ℝ→ℂ)(x:ℝ):
    lpConvolution s j f x=annulusAdj (1/2) s 0 ((2:ℝ)^j) (fun _=>0) f x:=by
  unfold lpConvolution annulusAdj
  rw [←integral_const_mul]
  simp only [lpKernel,sub_zero,neg_zero,mul_assoc]

theorem lpKernel_continuous {s:ℝ}(hs:0<s)(j:ℕ):Continuous (lpKernel s j):=by
  obtain ⟨C,hC,hB⟩:=lpKernel_bounds hs
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let N:ℝ:=(2:ℝ)^j
  have hN:0<N:=by dsimp [N];positivity
  refine ⟨min (1/N) (ε/(C*N^2)),lt_min (by positivity) (by positivity),?_⟩
  intro y hy
  rw [Real.dist_eq] at hy
  have h1:N*|y-x|≤1:=by have H:|y-x|<1/N:=hy.trans_le (min_le_left _ _);nlinarith [(lt_div_iff₀ hN).mp H]
  have H:‖lpKernel s j y-lpKernel s j x‖≤C*N^2*|y-x|/(1+N*|x|)^2:=by
    simpa [N,show x+(y-x)=y by ring] using (hB j x).2 (y-x) h1
  have hden:1≤(1+N*|x|)^2:=by nlinarith [mul_nonneg hN.le (abs_nonneg x),sq_nonneg (N*|x|)]
  have H':‖lpKernel s j y-lpKernel s j x‖≤C*N^2*|y-x|:=H.trans (div_le_self (by positivity) hden)
  rw [dist_eq_norm]
  have H'':|y-x|<ε/(C*N^2):=hy.trans_le (min_le_right _ _)
  exact H'.trans_lt (by nlinarith [(lt_div_iff₀ (show 0<C*N^2 by positivity)).mp H''])

theorem lpKernel_bounded {s:ℝ}(hs:0<s)(j:ℕ):∃B>0,∀x,‖lpKernel s j x‖≤B:=by
  obtain ⟨C,hC,hB⟩:=lpKernel_bounds hs
  refine ⟨C*(2:ℝ)^j,by positivity,?_⟩
  intro x
  refine (hB j x).1.trans (div_le_self (by positivity) ?_)
  nlinarith [mul_nonneg (show 0≤(2:ℝ)^j by positivity) (abs_nonneg x),sq_nonneg ((2:ℝ)^j*|x|)]

theorem lpConvolution_integrand {s:ℝ}(hs:0<s)(j:ℕ){f:ℝ→ℂ}(hI:Integrable f)(x:ℝ):
    Integrable (fun y=>lpKernel s j (x-y)*f y):=by
  obtain ⟨B,hB,hBK⟩:=lpKernel_bounded hs j
  exact hI.bdd_mul ((lpKernel_continuous hs j).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (ae_of_all _ (fun y=>hBK (x-y)))

theorem lpConvolution_measurable {s:ℝ}(hs:0<s)(j:ℕ){f:ℝ→ℂ}(hf:Measurable f):
    Measurable (lpConvolution s j f):=
  ( ((lpKernel_continuous hs j).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem zeroAdjoint_fourier (g:ℝ→ℂ)(η:ℝ):
    adjointFrequency (1/2) 0 (fun _=>0) g η=𝓕 g η:=by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold adjointFrequency adjointRaw adjointPhase
  simp only [neg_zero,Real.rpow_zero,Complex.ofReal_one,one_mul,zero_mul,add_zero,smul_eq_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  congr 2
  push_cast
  ring

theorem lpConvolution_L2 {s:ℝ}(hs:0<s) (I:Finset ℕ){f:ℝ→ℂ}(hf:Measurable f)(hI:Integrable f)(h2:MemLp f 2):
    (∫⁻x,∑j∈I,‖lpConvolution s j f x‖ₑ^(2:ℝ))≤ENNReal.ofReal (4*((2:ℝ)^s)^2)*(∫⁻x,‖f x‖ₑ^(2:ℝ)):=by
  have hm:Measurable (𝓕 f):=by
    have H:Measurable (adjointFrequency (1/2) 0 (fun _=>0) f):=(adjointFrequency_continuous (by norm_num:0<(1/2:ℝ)) 0 measurable_const hf hI).measurable
    simpa only [show adjointFrequency (1/2) 0 (fun _=>0) f=𝓕 f from funext (zeroAdjoint_fourier f)] using H
  have H:(∫⁻x,‖(𝓕 f) x‖ₑ^(2:ℝ))=∫⁻x,‖f x‖ₑ^(2:ℝ):=by
    rw [←adjointInverse_square h2 hI]
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact ((Measure.measurePreserving_neg (volume:Measure ℝ)).lintegral_comp (hm.enorm.pow_const (2:ℝ))).symm
  rw [lintegral_finsetSum I (fun j hj=>(lpConvolution_measurable hs j hf).enorm.pow_const _)]
  have hEq(j:ℕ):(∫⁻x,‖lpConvolution s j f x‖ₑ^(2:ℝ))=∫⁻η,‖adjointAnnulusSpectrum (1/2) s 0 ((2:ℝ)^j) (fun _=>0) f η‖ₑ^(2:ℝ):=by
    simp_rw [lpConvolution_eq]
    exact annulusAdj_square (by norm_num) s 0 (by positivity) measurable_const hf hI
  simp_rw [hEq]
  have hMeas:∀j:ℕ,Measurable (fun η=>‖adjointAnnulusSpectrum (1/2) s 0 ((2:ℝ)^j) (fun _=>0) f η‖ₑ^(2:ℝ)):=fun j=>(truncatedAdjointSpectrum_continuous dyadicCutoff_smooth.continuous (by norm_num:0<(1/2:ℝ)) s 0 ((2:ℝ)^j) measurable_const hf hI).measurable.enorm.pow_const _
  rw [←lintegral_finsetSum I (fun j _=>hMeas j)]
  calc
    _≤∫⁻η,ENNReal.ofReal (4*((2:ℝ)^s)^2)*‖adjointFrequency (1/2) 0 (fun _=>0) f η‖ₑ^(2:ℝ):=by
      apply lintegral_mono;intro η;simpa only [sub_zero] using adjointAnnulus_pointwise_square hs.le (1/2) (fun _=>0) f I η
    _=_:=by simp_rw [zeroAdjoint_fourier];rw [lintegral_const_mul _ (hm.enorm.pow_const _),H]

end
end R532.OtherEdge
