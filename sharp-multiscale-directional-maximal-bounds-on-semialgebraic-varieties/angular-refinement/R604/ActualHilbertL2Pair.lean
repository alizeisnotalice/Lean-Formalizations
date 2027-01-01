module
public import R604.ActualRealFourierL1L2
public import R604.ActualHilbertKernel

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform ComplexConjugate InnerProductSpace
noncomputable section

theorem hilbertMul_memLp (f:LineL2):MemLp (fun ξ:ℝ=>hilbertSymbol ξ*f ξ) 2 := by
  apply (Lp.memLp f).norm.mono' (hilbertSymbol_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact ae_of_all _ fun ξ=>by
    change ‖hilbertSymbol ξ*f ξ‖≤‖f ξ‖
    rw [norm_mul,hilbertSymbol_norm,one_mul]

def hilbertL2 (f:LineL2):LineL2:=
  𝓕⁻ ((hilbertMul_memLp (𝓕 f)).toLp (fun ξ=>hilbertSymbol ξ*(𝓕 f:LineL2) ξ))

theorem hilbertL2_fourier (f:LineL2):
    (𝓕 (hilbertL2 f):LineL2) =ᵐ[volume] fun ξ=>hilbertSymbol ξ*(𝓕 f:LineL2) ξ := by
  unfold hilbertL2
  rw [FourierTransform.fourier_fourierInv_eq]
  exact (hilbertMul_memLp (𝓕 f)).coeFn_toLp

theorem hilbertL2_norm (f:LineL2):‖hilbertL2 f‖=‖f‖:=by
  rw [←Lp.norm_fourier_eq (hilbertL2 f),←Lp.norm_fourier_eq f]
  have H:=hilbertL2_fourier f
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [H] with ξ hξ
  rw [hξ,norm_mul,hilbertSymbol_norm,one_mul]

def poissonTestFreq (a x ξ:ℝ):ℂ:=linePhase ξ (-x)*poissonSymbol a ξ

def conjugateTestFreq (a x ξ:ℝ):ℂ:=conj (hilbertSymbol ξ)*poissonTestFreq a x ξ

theorem poissonTestFreq_measurable (a x:ℝ):Measurable (poissonTestFreq a x):=by
  unfold poissonTestFreq
  refine (show Measurable (fun ξ:ℝ=>linePhase ξ (-x)) by unfold linePhase;fun_prop).mul (poissonSymbol_measurable a)

theorem conjugateTestFreq_measurable (a x:ℝ):Measurable (conjugateTestFreq a x):=
  (Complex.continuous_conj.measurable.comp hilbertSymbol_measurable).mul (poissonTestFreq_measurable a x)

theorem poissonTestFreq_norm (a x ξ:ℝ):‖poissonTestFreq a x ξ‖=‖poissonSymbol a ξ‖:=by
  rw [poissonTestFreq,norm_mul,linePhase_norm,one_mul]

theorem conjugateTestFreq_norm (a x ξ:ℝ):‖conjugateTestFreq a x ξ‖=‖poissonSymbol a ξ‖:=by
  rw [conjugateTestFreq,norm_mul,Complex.norm_conj,hilbertSymbol_norm,one_mul,poissonTestFreq_norm]

theorem poissonTestFreq_integrable {a:ℝ} (ha:0<a) (x:ℝ):
    Integrable (poissonTestFreq a x):=
  (poissonSymbol_integrable ha).mono (poissonTestFreq_measurable a x).aestronglyMeasurable
    (ae_of_all _ fun ξ=>(poissonTestFreq_norm a x ξ).le)

theorem conjugateTestFreq_integrable {a:ℝ} (ha:0<a) (x:ℝ):
    Integrable (conjugateTestFreq a x):=
  (poissonSymbol_integrable ha).mono (conjugateTestFreq_measurable a x).aestronglyMeasurable
    (ae_of_all _ fun ξ=>(conjugateTestFreq_norm a x ξ).le)

theorem poissonTestFreq_memLp {a:ℝ} (ha:0<a) (x:ℝ):MemLp (poissonTestFreq a x) 2:=by
  rw [memLp_two_iff_integrable_sq_norm (poissonTestFreq_measurable a x).aestronglyMeasurable]
  apply (poissonSymbol_integrable ha).norm.mono ((poissonTestFreq_measurable a x).norm.pow_const 2).aestronglyMeasurable
  filter_upwards [] with ξ
  rw [poissonTestFreq_norm,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (norm_nonneg _)]
  nlinarith [mul_nonneg (norm_nonneg (poissonSymbol a ξ)) (sub_nonneg.mpr (poissonSymbol_norm ha ξ))]

theorem conjugateTestFreq_memLp {a:ℝ} (ha:0<a) (x:ℝ):MemLp (conjugateTestFreq a x) 2:=by
  apply (poissonTestFreq_memLp ha x).mono (conjugateTestFreq_measurable a x).aestronglyMeasurable
  exact ae_of_all _ fun ξ=>by rw [conjugateTestFreq_norm,poissonTestFreq_norm]

theorem hilbertSymbol_conj (ξ:ℝ):conj (hilbertSymbol ξ)=-hilbertSymbol ξ:=by
  unfold hilbertSymbol
  split <;> simp

theorem linePhase_add (s x y:ℝ):linePhase s (x+y)=linePhase s x*linePhase s y:=by
  unfold linePhase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem poissonTestFreq_inverse {a:ℝ} (ha:0<a) (x y:ℝ):
    (𝓕⁻ (poissonTestFreq a x)) y=poissonKernel a (x-y):=by
  have h:poissonKernel a (y-x)=poissonKernel a (x-y):=by
    unfold poissonKernel
    rw [show (y-x)^2=(x-y)^2 by ring]
  rw [←h,←poissonFourier_actual ha (y-x)]
  simp_rw [lineFourierInv_function,poissonTestFreq]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [←mul_assoc,←linePhase_add,sub_eq_add_neg]

theorem conjugateTestFreq_inverse {a:ℝ} (ha:0<a) (x y:ℝ):
    (𝓕⁻ (conjugateTestFreq a x)) y=conjugateKernel a (x-y):=by
  have h:conjugateKernel a (x-y)=-conjugateKernel a (y-x):=by
    unfold conjugateKernel
    rw [show (x-y)^2=(y-x)^2 by ring,show x-y=-(y-x) by ring,neg_div,Complex.ofReal_neg]
  rw [h,←conjugateFourier_actual ha, lineFourierInv_function, lineFourierInv_function,
    ←integral_neg]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [conjugateTestFreq,hilbertSymbol_conj,poissonTestFreq,conjugateSymbol,sub_eq_add_neg,linePhase_add]
  ring

theorem hilbertL2_pair_identity {a:ℝ} (ha:0<a) (x:ℝ) (f:LineL2):
    (∫y,conjugateKernel a (x-y)*f y) =
      ∫y,poissonKernel a (x-y)*hilbertL2 f y := by
  let P:LineL2:=(poissonTestFreq_memLp ha x).toLp (poissonTestFreq a x)
  let Q:LineL2:=(conjugateTestFreq_memLp ha x).toLp (conjugateTestFreq a x)
  have hp:(𝓕⁻ P:LineL2) =ᵐ[volume] fun y=>poissonKernel a (x-y):=
    (lineFourierInv_toLp _ (poissonTestFreq_memLp ha x) (poissonTestFreq_integrable ha x)).trans
      (Filter.Eventually.of_forall (poissonTestFreq_inverse ha x))
  have hq:(𝓕⁻ Q:LineL2) =ᵐ[volume] fun y=>conjugateKernel a (x-y):=
    (lineFourierInv_toLp _ (conjugateTestFreq_memLp ha x) (conjugateTestFreq_integrable ha x)).trans
      (Filter.Eventually.of_forall (conjugateTestFreq_inverse ha x))
  have hI:inner ℂ (𝓕⁻ Q:LineL2) f=inner ℂ (𝓕⁻ P:LineL2) (hilbertL2 f):=by
    rw [←Lp.inner_fourier_eq (𝓕⁻ Q:LineL2) f,←Lp.inner_fourier_eq (𝓕⁻ P:LineL2) (hilbertL2 f),
      FourierTransform.fourier_fourierInv_eq,FourierTransform.fourier_fourierInv_eq]
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(poissonTestFreq_memLp ha x).coeFn_toLp,(conjugateTestFreq_memLp ha x).coeFn_toLp,
      hilbertL2_fourier f] with ξ hP hQ hH
    change P ξ=poissonTestFreq a x ξ at hP
    change Q ξ=conjugateTestFreq a x ξ at hQ
    rw [hP,hQ,hH]
    simp only [RCLike.inner_apply',conjugateTestFreq,map_mul,starRingEnd_apply,star_star]
    ring
  calc
    _=inner ℂ (𝓕⁻ Q:LineL2) f:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hq] with y hy
      rw [hy]
      simp [RCLike.inner_apply',conjugateKernel,mul_comm]
    _=inner ℂ (𝓕⁻ P:LineL2) (hilbertL2 f):=hI
    _=_:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hp] with y hy
      rw [hy]
      simp [RCLike.inner_apply',poissonKernel,mul_comm]

end
end R604
