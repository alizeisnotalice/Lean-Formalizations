module

public import R493.FourierInverse

/-! ## R248.ActualRieszCore -/

@[expose] public section

/-! The genuine Euclidean Riesz transforms on complex Lebesgue L²,
built from the actual Fourier isometry (2π convention) and actual
bounded coordinate multipliers. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000
abbrev Space (d:ℕ):=R493.DVec d
abbrev L2Space (d:ℕ):=R493.ActualL2 d

def multiplier {d:ℕ} (j:Fin d) (ξ:Space d):ℂ:=
  -(Complex.I)*((ξ j/‖ξ‖:ℝ):ℂ)

theorem multiplier_measurable {d:ℕ} (j:Fin d):Measurable (multiplier j):=by
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    ((EuclideanSpace.proj j).measurable.div continuous_norm.measurable))

theorem multiplier_norm {d:ℕ} (j:Fin d) (ξ:Space d):
    ‖multiplier j ξ‖=‖ξ j‖/‖ξ‖:=by
  simp [multiplier,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (norm_nonneg ξ)]

theorem multiplier_norm_le_one {d:ℕ} (j:Fin d) (ξ:Space d):‖multiplier j ξ‖≤1:=by
  rw [multiplier_norm]
  by_cases h:‖ξ‖=0
  · simp [h]
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm h))).mpr (by simpa using PiLp.norm_apply_le ξ j)

theorem multiplier_conj {d:ℕ} (j:Fin d) (ξ:Space d):
    star (multiplier j ξ)= -multiplier j ξ:=by
  simp [multiplier]

theorem multiplier_vector_sq_le {d:ℕ} (ξ:Space d):∑ j:Fin d,‖multiplier j ξ‖^2≤1:=by
  simp only [multiplier_norm,div_pow,←Finset.sum_div]
  rw [←PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) ξ]
  by_cases h:‖ξ‖=0
  · simp [h]
  · rw [div_self (pow_ne_zero _ h)]

def multiplyMemLp {d:ℕ} {m:Space d→ℂ} (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):MemLp (fun ξ=>m ξ*f ξ) 2 volume :=
  (Lp.memLp f).mono (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ξ=>by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hbd ξ))

def frequencyMultiply {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):L2Space d :=
  (multiplyMemLp hm hbd f).toLp (fun ξ=>m ξ*f ξ)

theorem frequencyMultiply_ae {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):frequencyMultiply m hm hbd f=ᵐ[volume] fun ξ=>m ξ*f ξ:=
  (multiplyMemLp hm hbd f).coeFn_toLp

theorem frequencyMultiply_norm_le {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):‖frequencyMultiply m hm hbd f‖≤‖f‖:=by
  rw [←one_mul ‖f‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [frequencyMultiply_ae m hm hbd f] with ξ hx
  rw [hx,norm_mul,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbd ξ)

def frequencyMultiplyLinear {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1):
    L2Space d →ₗ[ℂ] L2Space d where
  toFun:=frequencyMultiply m hm hbd
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [frequencyMultiply_ae m hm hbd (f+g),Lp.coeFn_add f g,
      frequencyMultiply_ae m hm hbd f,frequencyMultiply_ae m hm hbd g,
      Lp.coeFn_add (frequencyMultiply m hm hbd f) (frequencyMultiply m hm hbd g)] with x h1 h2 h3 h4 h5
    rw [h1,h5,h2,Pi.add_apply,Pi.add_apply,h3,h4,mul_add]
  map_smul' c f:=by
    apply Lp.ext
    filter_upwards [frequencyMultiply_ae m hm hbd (c • f),Lp.coeFn_smul c f,
      frequencyMultiply_ae m hm hbd f,Lp.coeFn_smul c (frequencyMultiply m hm hbd f)] with x h1 h2 h3 h4
    change frequencyMultiply m hm hbd (c • f) x=(c • frequencyMultiply m hm hbd f) x
    rw [h1,h4,h2,Pi.smul_apply,Pi.smul_apply,h3,smul_eq_mul,smul_eq_mul]
    ring

def frequencyMultiplyCLM {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1):
    L2Space d →L[ℂ] L2Space d:=
  (frequencyMultiplyLinear m hm hbd).mkContinuous 1 (fun f => by
    rw [one_mul]
    change ‖frequencyMultiply m hm hbd f‖≤‖f‖
    exact frequencyMultiply_norm_le m hm hbd f)

def rieszCLM {d:ℕ} (j:Fin d):L2Space d →L[ℂ] L2Space d:=
  ((R493.actualFourierL2 d).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((frequencyMultiplyCLM (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)).comp
      (R493.actualFourierL2 d).toLinearIsometry.toContinuousLinearMap)

def riesz {d:ℕ} (j:Fin d) (f:L2Space d):L2Space d:=rieszCLM j f

theorem riesz_fourier {d:ℕ} (j:Fin d) (f:L2Space d):
    R493.actualFourierL2 d (riesz j f)=frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)
      (R493.actualFourierL2 d f):=by
  change R493.actualFourierL2 d ((R493.actualFourierL2 d).symm
    (frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)
      (R493.actualFourierL2 d f))) = _
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem riesz_norm_le {d:ℕ} (j:Fin d) (f:L2Space d):‖riesz j f‖≤‖f‖:=by
  rw [←(R493.actualFourierL2 d).norm_map (riesz j f),riesz_fourier,←(R493.actualFourierL2 d).norm_map f]
  exact frequencyMultiply_norm_le _ _ _ _

theorem riesz_skew_adjoint {d:ℕ} (j:Fin d) (f g:L2Space d):
    inner ℂ (riesz j f) g= -inner ℂ f (riesz j g):=by
  rw [←(R493.actualFourierL2 d).inner_map_map (riesz j f) g,
    ←(R493.actualFourierL2 d).inner_map_map f (riesz j g),riesz_fourier,riesz_fourier,
    L2.inner_def,L2.inner_def,←integral_neg]
  apply integral_congr_ae
  filter_upwards [frequencyMultiply_ae (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)
      (R493.actualFourierL2 d f),
    frequencyMultiply_ae (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)
      (R493.actualFourierL2 d g)] with x h1 h2
  rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  have H:starRingEnd ℂ (multiplier j x)= -multiplier j x:=multiplier_conj j x
  rw [H]
  ring

theorem l2_norm_sq_integral {d:ℕ} (f:L2Space d):‖f‖^2=∫ x,‖f x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem l2_norm_sq_integrable {d:ℕ} (f:L2Space d):Integrable (fun x=>‖f x‖^2):=by
  apply ((L2.integrable_inner (𝕜:=ℂ) f f).re).congr
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem finite_l2_vector_energy {d:ℕ} {ι:Type*} [Fintype ι] (f:ι→L2Space d):
    ∑ i,‖f i‖^2=∫ x,∑ i,‖f i x‖^2:=by
  classical
  rw [integral_finsetSum _ (fun i _=>l2_norm_sq_integrable (f i))]
  exact Finset.sum_congr rfl (fun i _=>l2_norm_sq_integral (f i))

theorem riesz_vector_energy_le {d:ℕ} (f:L2Space d):∑ j:Fin d,‖riesz j f‖^2≤‖f‖^2:=by
  classical
  let F:=R493.actualFourierL2 d f
  let u:Fin d→L2Space d:=fun j=>frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) F
  have he:∀ j,‖riesz j f‖=‖u j‖:=by
    intro j
    rw [←(R493.actualFourierL2 d).norm_map (riesz j f),riesz_fourier]
  have hF:‖f‖=‖F‖:=(R493.actualFourierL2 d).norm_map f |>.symm
  simp only [he,hF]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  apply integral_mono_ae (integrable_finsetSum _ (fun _ _=>l2_norm_sq_integrable _)) (l2_norm_sq_integrable F)
  have hAE:∀ᵐ x ∂(volume:Measure (Space d)),∀ j,u j x=multiplier j x*F x:=by
    rw [ae_all_iff]
    exact fun j=>frequencyMultiply_ae _ _ _ _
  filter_upwards [hAE] with x hx
  simp only [hx,norm_mul,mul_pow,←Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (multiplier_vector_sq_le x)

end
end R248.Actual

end

/-! ## R248.ActualFourierCompat -/

@[expose] public section

/-! Forward Fourier compatibility for all genuinely integrable L² inputs,
using real smooth compactly supported distribution tests. No prior
assumption that the pointwise Fourier integral lies in L². -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFourier_forward_ae {d:ℕ} {f:Space d→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume):
    (𝓕 f)=ᵐ[volume] R493.actualFourierL2 d (hf2.toLp f):=by
  let U:=R493.actualFourierL2 d (hf2.toLp f)
  have hF:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous (L:=innerₗ (Space d))
    Real.continuous_fourierChar continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq hF.locallyIntegrable ((Lp.memLp U).locallyIntegrable (by norm_num))
  intro g hg hs
  let gc:Space d→ℂ:=fun x=>(g x:ℂ)
  have hgc:ContDiff ℝ (↑(⊤:ℕ∞)) gc:=Complex.ofRealCLM.contDiff.comp hg
  have hgs:HasCompactSupport gc:=HasCompactSupport.of_support_subset_isCompact hs.isCompact
    (fun x hx=>subset_closure (show x∈Function.support g from by intro h0;exact hx (by simp [gc,h0])))
  let G:=R493.fupCompactSchwartz gc hgc hgs
  let W:𝓢(Space d,ℂ):=𝓕⁻ G
  have hG:∀ x,star (G x)=(g x:ℂ):=fun x=>by change star ((g x:ℂ))=_;simp
  have hG':(fun x=>star (G x))=(G:Space d→ℂ):=by funext x;exact hG x
  have hW:∀ x,star (W x)=𝓕 (G:Space d→ℂ) x:=by
    intro x
    have H:(W:Space d→ℂ)=(𝓕⁻ (G:Space d→ℂ)):=(SchwartzMap.fourierInv_coe G).symm
    change star ((W:Space d→ℂ) x)=_
    rw [H,←R493.actual_fourier_conj_inverse,hG']
  have H:inner ℂ (R493.schwartzEmbed d G) U=inner ℂ (R493.schwartzEmbed d W) (hf2.toLp f):=by
    rw [←(R493.actualFourierL2 d).inner_map_map (R493.schwartzEmbed d W) (hf2.toLp f),
      R493.actualFourierL2_on_schwartz]
    have hw : SchwartzMap.fourierTransformCLM ℂ W = G := by
      unfold W
      rw [SchwartzMap.fourierTransformCLM_apply, FourierTransform.fourier_fourierInv_eq]
    rw [hw]
  simp only [L2.inner_def,RCLike.inner_apply] at H
  have Hfrequency:(∫ x,U x*star (R493.schwartzEmbed d G x))=∫ x,g x • U x:=by
    apply integral_congr_ae
    filter_upwards [G.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
    change U x*star (G.toLp 2 volume x)=_
    rw [hx,hG,Complex.real_smul,mul_comm]
  have Hphysical:(∫ x,hf2.toLp f x*star (R493.schwartzEmbed d W x))=∫ x,f x*𝓕 (G:Space d→ℂ) x:=by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp,W.coeFn_toLp (p := 2) (by norm_num) volume] with x hx hx'
    change hf2.toLp f x*star (W.toLp 2 volume x)=_
    rw [hx,hx',hW]
  change (∫ x,U x*star (R493.schwartzEmbed d G x))=
    (∫ x,hf2.toLp f x*star (R493.schwartzEmbed d W x)) at H
  rw [Hfrequency,Hphysical] at H
  rw [H,←R493.actual_fourier_bilinear hf G.integrable]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change g x • (𝓕 f) x=(𝓕 f) x*G x
    rw [Complex.real_smul,mul_comm]
    rfl

theorem actualFourier_L1L2_memLp {d:ℕ} {f:Space d→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume):
    MemLp (𝓕 f) 2 volume:=
  (Lp.memLp (R493.actualFourierL2 d (hf2.toLp f))).ae_eq (actualFourier_forward_ae hf hf2).symm

end
end R248.Actual

end

/-! ## R248.ActualConvolution -/

@[expose] public section

/-! Actual Euclidean convolution for integrable physical inputs and
bounded integrable kernels: genuine Fubini Fourier multiplication, followed
by the verified L¹/L² compatibility without an external transform premise. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def convolution {d:ℕ} (k f:Space d → ℂ) (x:Space d):ℂ:=
  ∫ t,k t*f (x-t)

theorem convolution_prod_integrable {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f):
    Integrable (fun z:Space d×Space d=>k z.1*f (z.2-z.1)) ((volume:Measure (Space d)).prod volume):=by
  apply (integrable_prod_iff (by exact (show Measurable (fun z:Space d×Space d=>k z.1*f (z.2-z.1)) by
    exact (hkM.comp measurable_fst).mul (hfM.comp (by fun_prop))).aestronglyMeasurable)).2
  constructor
  · exact Eventually.of_forall (fun t=>(hf.comp_sub_right t).const_mul (k t))
  · have H:(fun t:Space d=>∫ x:Space d,‖k t*f (x-t)‖)=fun t=>‖k t‖*(∫ x:Space d,‖f x‖):=by
      funext t
      simp_rw [norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x:Space d=>‖f x‖) t]
    rw [H]
    exact hk.norm.mul_const _

theorem convolution_integrable {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f):
    Integrable (convolution k f):=(convolution_prod_integrable hk hkM hf hfM).integral_prod_right

theorem convolution_bound_of_kernel {d:ℕ} {k f:Space d → ℂ} {C:ℝ}
    (hC:∀ t,‖k t‖ ≤ C) (hf:Integrable f) (x:Space d):
    ‖convolution k f x‖ ≤ C*∫ y,‖f y‖:=by
  unfold convolution
  calc
    _ ≤ ∫ t,C*‖f (x-t)‖:=by
      apply norm_integral_le_of_norm_le ((hf.norm.comp_sub_left x).const_mul _)
      filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
    _=_:=by rw [integral_const_mul];congr 1;exact integral_sub_left_eq_self (fun y:Space d=>‖f y‖) volume x

theorem convolution_memLp_two {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f)
    {C:ℝ} (hC:∀ t,‖k t‖ ≤ C):
    MemLp (convolution k f) 2 volume :=by
  have hi:=convolution_integrable hk hkM hf hfM
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (C*∫ y,‖f y‖)).mono' (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (convolution_bound_of_kernel hC hf x) (norm_nonneg _)

theorem fourier_translate_integral {d:ℕ} (f:Space d → ℂ) (a ξ:Space d):
    𝓕 (fun x=>f (x-a)) ξ=Complex.exp ((-2*Real.pi*inner ℝ a ξ:ℝ)*Complex.I)*𝓕 f ξ:=by
  have H:=congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume:Measure (Space d)) (innerₗ (Space d)) f (-a)) ξ
  simp only [Real.fourierChar_apply,Circle.smul_def,smul_eq_mul,FourierTransform.fourier, Real.instFourierTransform,
    innerₗ_apply_apply,inner_neg_left,Function.comp_apply,sub_eq_add_neg] at H ⊢
  convert! H using 2
  push_cast
  ring

theorem convolution_fourier {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f) (ξ:Space d):
    𝓕 (convolution k f) ξ=𝓕 k ξ*𝓕 f ξ:=by
  let w:Space d → ℂ:=fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hw:Continuous w:=by unfold w;fun_prop
  have hnorm:∀ x,‖w x‖=1:=by intro x;unfold w;rw [Complex.norm_exp];simp
  have hi:=convolution_prod_integrable hk hkM hf hfM
  have hip:Integrable (fun z:Space d×Space d=>w z.2*(k z.1*f (z.2-z.1))) (volume.prod volume):=
    hi.bdd_mul (c := 1) (hw.measurable.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun z => (hnorm z.2).le)
  rw [Real.fourier_eq']
  simp only [smul_eq_mul,convolution]
  change (∫ x,w x*(∫ t,k t*f (x-t)))=_
  simp_rw [←integral_const_mul]
  rw [←integral_integral_swap hip]
  have H:(fun t:Space d=>∫ x,w x*(k t*f (x-t)))=
      fun t=>k t*(w t*𝓕 f ξ):=by
    funext t
    have H1:(fun x:Space d=>w x*(k t*f (x-t)))=fun x=>k t*(w x*f (x-t)):=by
      funext x;ring
    rw [H1,integral_const_mul]
    congr 1
    rw [←fourier_translate_integral f t ξ,Real.fourier_eq']
    rfl
  rw [H]
  simp_rw [←mul_assoc,integral_mul_const]
  congr 1
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Eventually.of_forall fun t=>by change k t*w t=w t*k t;ring

theorem actual_convolution_eq_multiplier {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f)
    (hf2:MemLp f 2 volume) {C:ℝ} (hC:∀ t,‖k t‖ ≤ C)
    (hbd:∀ ξ,‖𝓕 k ξ‖ ≤ 1):
    ∃ hconv:MemLp (convolution k f) 2 volume,
      hconv.toLp (convolution k f)=(R493.actualFourierL2 d).symm
        (frequencyMultiply (𝓕 k)
          ((show Continuous (𝓕 k) from VectorFourier.fourierIntegral_continuous (L:=innerₗ (Space d)) Real.continuous_fourierChar continuous_inner hk).measurable)
          hbd (R493.actualFourierL2 d (hf2.toLp f))) :=by
  let hconv:=convolution_memLp_two hk hkM hf hfM hC
  refine ⟨hconv,?_⟩
  apply (R493.actualFourierL2 d).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [actualFourier_forward_ae (convolution_integrable hk hkM hf hfM) hconv,
    actualFourier_forward_ae hf hf2,frequencyMultiply_ae (𝓕 k) _ hbd (R493.actualFourierL2 d (hf2.toLp f))] with ξ h1 h2 h3
  rw [←h1,h3,←h2,convolution_fourier hk hkM hf hfM]

end
end R248.Actual

end
