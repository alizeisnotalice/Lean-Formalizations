module

public import R411.FourierIntegralBridge

/-! ## R411.LineConvolution -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def actualLineConv {n : ℕ} (v : DVec n) (k : ℝ→ℂ) (f : DInput n) (x : DVec n) : ℂ :=
  ∫ t, k t * f (x-t•v)

lemma actualLineConv_prod_integrable {n : ℕ} (v : DVec n)
    {k : ℝ→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (fun z : ℝ×DVec n=>k z.1*f (z.2-z.1•v))
      ((volume:Measure ℝ).prod volume) := by
  apply (integrable_prod_iff (by exact (show Measurable (fun z : ℝ×DVec n=>k z.1*f (z.2-z.1•v)) by
    exact (hkM.comp measurable_fst).mul (f.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable)).2
  constructor
  · filter_upwards with t
    have H0 : Integrable (translateSchwartz (-(t•v)) f : DVec n→ℂ) volume := (translateSchwartz (-(t•v)) f).integrable
    have H := H0.const_mul (k t)
    simpa only [translateSchwartz_apply,sub_eq_add_neg] using! H
  · have H : (fun t : ℝ=>∫ x : DVec n, ‖k t*f (x-t•v)‖) =
      fun t=>‖k t‖*(∫ x : DVec n, ‖f x‖) := by
      funext t
      simp_rw [norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x : DVec n=>‖f x‖) (t•v)]
    rw [H]
    exact hk.norm.mul_const _

lemma actualLineConv_integrable {n : ℕ} (v : DVec n)
    {k : ℝ→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (actualLineConv v k f) :=
  (actualLineConv_prod_integrable v hk hkM f).integral_prod_right

lemma actualLineConv_bound {n : ℕ} (v : DVec n) {k : ℝ→ℂ}
    (hk : Integrable k) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    ‖actualLineConv v k f x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖ := by
  unfold actualLineConv
  calc
    _ ≤ ∫ t, SchwartzMap.seminorm ℝ 0 0 f * ‖k t‖ := by
      apply norm_integral_le_of_norm_le (hk.norm.const_mul _)
      filter_upwards with t
      rw [norm_mul,mul_comm (SchwartzMap.seminorm ℝ 0 0 f)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

lemma actualLineConv_memLp {n : ℕ} (v : DVec n)
    {k : ℝ→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    MemLp (actualLineConv v k f) 2 volume := by
  have hi := actualLineConv_integrable v hk hkM f
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖)).mono'
    (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (actualLineConv_bound v hk f x) (norm_nonneg _)

def lineConvSymbol {n : ℕ} (v : DVec n) (k : ℝ→ℂ) (hk : Integrable k) : ActualSymbol n where
  m ξ := 𝓕 k (inner ℝ v ξ)
  C := ∫ t, ‖k t‖
  measurable := (VectorFourier.fourierIntegral_continuous
    (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hk).measurable.comp
      (continuous_const.inner continuous_id).measurable
  bound ξ := by
    rw [Real.fourier_eq']
    apply norm_integral_le_of_norm_le hk.norm
    filter_upwards with t
    rw [norm_smul,Complex.norm_exp]
    simp

lemma actualLineConv_fourier {n : ℕ} (v : DVec n) {k : ℝ→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) (ξ : DVec n) :
    𝓕 (actualLineConv v k f) ξ=(lineConvSymbol v k hk).m ξ * 𝓕 (⇑f) ξ := by
  let w : DVec n→ℂ := fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hw : Continuous w := by unfold w; fun_prop
  have hnorm : ∀ x, ‖w x‖=1 := by intro x; unfold w; rw [Complex.norm_exp]; simp
  have hi := actualLineConv_prod_integrable v hk hkM f
  have hip : Integrable (fun z : ℝ×DVec n=>w z.2*(k z.1*f (z.2-z.1•v))) (volume.prod volume) :=
    hi.bdd_mul (hw.measurable.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun z=>le_of_eq (hnorm _))
  rw [Real.fourier_eq']
  simp only [smul_eq_mul, actualLineConv]
  change (∫ x, w x * (∫ t, k t * f (x-t•v)))=_
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap hip]
  have H : (fun t : ℝ=>∫ x, w x * (k t*f (x-t•v))) =
      fun t=> k t * ((translationPhase (-(t•v))).m ξ * 𝓕 (⇑f) ξ) := by
    funext t
    have H1 : (fun x : DVec n=>w x*(k t*f (x-t•v))) =
        fun x=>k t*(w x*f (x-t•v)) := by funext x; ring
    rw [H1,integral_const_mul]
    congr 1
    rw [← translateFourier_integral (-(t•v)) f ξ,Real.fourier_eq']
    simp [w,sub_eq_add_neg,smul_eq_mul]
  rw [H]
  simp_rw [← mul_assoc,integral_mul_const]
  congr 1
  change (∫ t, k t*(translationPhase (-(t•v))).m ξ)=𝓕 k (inner ℝ v ξ)
  rw [Real.fourier_eq']
  congr 1
  funext t
  simp only [translationPhase,inner_neg_left,real_inner_smul_left,RCLike.inner_apply,smul_eq_mul]
  rw [mul_comm (k t)]
  congr 2
  push_cast
  simp only [starRingEnd_apply,star_trivial]
  ring

/-- Genuine physical Schwartz-line convolution equals the actual L² multiplier
for every measurable integrable kernel (not only finite formal sums). -/
theorem actualLineConv_eq_multiplier {n : ℕ} (v : DVec n) {k : ℝ→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    (actualLineConv_memLp v hk hkM f).toLp (actualLineConv v k f)=
      actualFourierMultiplier (lineConvSymbol v k hk) (schwartzEmbed n f) := by
  let F := SchwartzMap.fourierTransformCLM ℂ f
  have hF : MemLp (𝓕 (⇑f)) 2 volume := F.memLp 2 (by norm_num) volume
  have hT : MemLp (𝓕 (actualLineConv v k f)) 2 volume := by
    apply (hF.norm.const_mul (lineConvSymbol v k hk).C).of_le
    · rw [show 𝓕 (actualLineConv v k f) =
        fun ξ=>(lineConvSymbol v k hk).m ξ*𝓕 (⇑f) ξ from funext (actualLineConv_fourier v hk hkM f)]
      exact ((lineConvSymbol v k hk).measurable.mul F.continuous.measurable).aestronglyMeasurable
    · filter_upwards with ξ
      rw [actualLineConv_fourier v hk hkM f ξ,norm_mul]
      refine (mul_le_mul_of_nonneg_right ((lineConvSymbol v k hk).bound ξ) (norm_nonneg _)).trans ?_
      exact le_abs_self _
  apply (actualFourierL2 n).injective
  rw [actualFourierL2_eq_integral (actualLineConv_integrable v hk hkM f)
    (actualLineConv_memLp v hk hkM f) hT]
  apply Lp.ext
  filter_upwards [hT.coeFn_toLp, actualFourierMultiplier_freq_ae (lineConvSymbol v k hk)
    (schwartzEmbed n f), show (actualFourierL2 n (schwartzEmbed n f) : DVec n→ℂ)=ᵐ[volume] F by
      rw [actualFourierL2_on_schwartz]; exact F.coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3
  rw [h1,h2,h3]
  exact actualLineConv_fourier v hk hkM f ξ

end
end R411

end

/-! ## R411.AbelIntegral -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma cosine_laplace (ε b : ℝ) (he : 0<ε) :
    (∫ t in Ioi (0:ℝ), Real.exp (-ε*t)*Real.cos (b*t)) = ε/(ε^2+b^2) := by
  let a : ℂ := -ε+Complex.I*b
  have ha : a.re<0 := by simp [a]; linarith
  have H := integral_re (integrableOn_exp_mul_complex_Ioi ha 0)
  have HF := integral_exp_mul_complex_Ioi ha 0
  rw [HF] at H
  have h1 : (fun t : ℝ => RCLike.re (Complex.exp (a*t))) =
      fun t=>Real.exp (-ε*t)*Real.cos (b*t) := by
    funext t
    change (Complex.exp (a*t)).re=_
    simp [Complex.exp_re,a,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]
  rw [h1] at H
  rw [H]
  change (-Complex.exp (a*(0:ℝ))/a).re=_
  simp [a,Complex.div_re,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

lemma integral_cos_frequency (b t : ℝ) (hb : 0≤b) (ht : t≠0) :
    (∫ s in Icc (0:ℝ) b, Real.cos (s*t))=Real.sin (b*t)/t := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb]
  simp_rw [mul_comm _ t]
  rw [intervalIntegral.integral_comp_mul_left Real.cos ht,integral_cos]
  simp [div_eq_mul_inv,mul_comm]

lemma integral_arctan_scaled (ε b : ℝ) (he : 0<ε) (hb : 0≤b) :
    (∫ s in Icc (0:ℝ) b, ε/(ε^2+s^2))=Real.arctan (b/ε) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb]
  have H : (fun s : ℝ=> deriv (fun y : ℝ=>Real.arctan (y/ε)) s)=
      fun s=> ε/(ε^2+s^2) := by
    funext s
    have hd := (Real.hasDerivAt_arctan (s/ε)).comp s
      ((hasDerivAt_id s).div_const ε)
    change HasDerivAt (fun y : ℝ=>Real.arctan (y/ε)) _ s at hd
    rw [hd.deriv]
    field_simp [he.ne', show ε^2+s^2≠0 by positivity] <;> ring
  rw [← H]
  rw [intervalIntegral.integral_deriv_eq_sub' (fun y : ℝ=>Real.arctan (y/ε)) rfl]
  · simp
  · intro s _
    exact ((Real.hasDerivAt_arctan (s/ε)).comp s ((hasDerivAt_id s).div_const ε)).differentiableAt
  · change ContinuousOn (fun s => deriv (fun y : ℝ=>Real.arctan (y/ε)) s) _
    rw [H]
    apply Continuous.continuousOn
    exact continuous_const.div (by fun_prop) (fun x=>by positivity)

def abelSin (ε b : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), Real.exp (-ε*t)*Real.sin (b*t)/t

lemma abelSin_integrable (ε b : ℝ) (he : 0<ε) :
    IntegrableOn (fun t=>Real.exp (-ε*t)*Real.sin (b*t)/t) (Ioi (0:ℝ)) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).mul_const |b|).mono'
    (by exact ((by fun_prop : Measurable (fun t : ℝ=>Real.exp (-ε*t)*Real.sin (b*t))).div measurable_id).aestronglyMeasurable)
  have H : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0<t :=
    ae_restrict_mem measurableSet_Ioi
  filter_upwards [H] with t ht
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos ht]
  apply (div_le_iff₀ ht).2
  calc
    Real.exp (-ε*t)*|Real.sin (b*t)| ≤ Real.exp (-ε*t)*|b*t| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_pos _).le
    _ = _ := by rw [abs_mul,abs_of_pos ht]; ring

lemma abelSin_nonneg (ε b : ℝ) (he : 0<ε) (hb : 0≤b) : abelSin ε b=Real.arctan (b/ε) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let ν := (volume:Measure ℝ).restrict (Icc 0 b)
  have hi : Integrable (fun z : ℝ×ℝ=>Real.exp (-ε*z.1)*Real.cos (z.2*z.1)) (μ.prod ν) := by
    have H : Integrable (fun z : ℝ×ℝ=>Real.exp (-ε*z.1)*(1:ℝ)) (μ.prod ν) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).mul_prod (integrable_const 1)
    apply H.mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_one]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have h1 : abelSin ε b = ∫ t, ∫ s, Real.exp (-ε*t)*Real.cos (s*t) ∂ν ∂μ := by
    unfold abelSin
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [integral_const_mul]
    change Real.exp (-ε*t)*Real.sin (b*t)/t=Real.exp (-ε*t)*(∫ s in Icc (0:ℝ) b, Real.cos (s*t))
    rw [integral_cos_frequency b t hb (ne_of_gt ht)]
    ring
  rw [h1,integral_integral_swap hi]
  have H : (fun s : ℝ=> ∫ t, Real.exp (-ε*t)*Real.cos (s*t) ∂μ) =
      fun s => ε/(ε^2+s^2) := by
    funext s
    exact cosine_laplace ε s he
  rw [H]
  exact integral_arctan_scaled ε b he hb

/-- Elementary Abel sine evaluation proved by true Laplace Fubini. -/
theorem abelSin_eq_arctan (ε b : ℝ) (he : 0<ε) : abelSin ε b=Real.arctan (b/ε) := by
  by_cases hb : 0≤b
  · exact abelSin_nonneg ε b he hb
  · have H : abelSin ε (-b)= -abelSin ε b := by
      unfold abelSin
      rw [← integral_neg]
      congr 1
      funext t
      rw [show (-b)*t=-(b*t) by ring,Real.sin_neg,mul_neg,neg_div]
    rw [abelSin_nonneg ε (-b) he (by linarith),neg_div,Real.arctan_neg] at H
    linarith

end
end R411

end

/-! ## R411.HilbertSchwartzPV -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def affineLine {n : ℕ} (x v : DVec n) (t : ℝ) := x+t•v

lemma affineLine_temperate {n : ℕ} (x v : DVec n) :
    Function.HasTemperateGrowth (affineLine x v) := by
  let L : ℝ→L[ℝ] DVec n := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : ∀ t : ℝ, HasFDerivAt (affineLine x v) L t := by
    intro t
    exact (L.hasFDerivAt (x:=t)).const_add x
  refine Function.HasTemperateGrowth.of_fderiv (C:=1+‖x‖+‖v‖) (k:=1) ?_ (fun t=>(hL t).differentiableAt) ?_
  · rw [show fderiv ℝ (affineLine x v)=fun _=>L from funext (fun t=>(hL t).fderiv)]
    exact Function.HasTemperateGrowth.const _
  · intro t
    rw [pow_one]
    apply (norm_add_le x _).trans
    rw [norm_smul]
    nlinarith [norm_nonneg t,norm_nonneg x,norm_nonneg v,mul_nonneg (norm_nonneg t) (norm_nonneg x)]

lemma affineLine_anti {n : ℕ} (x v : DVec n) (hv : v≠0) :
    AntilipschitzWith (‖v‖₊⁻¹) (affineLine x v) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  rw [dist_eq_norm,dist_eq_norm]
  rw [show affineLine x v s-affineLine x v t=(s-t)•v by
    unfold affineLine; rw [sub_smul]; abel, norm_smul]
  change ‖s-t‖ ≤ ‖v‖⁻¹*(‖s-t‖*‖v‖)
  rw [← mul_assoc,mul_comm (‖v‖⁻¹) ‖s-t‖,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),mul_one]

def lineSchwartz {n : ℕ} (x v : DVec n) (hv : v≠0) (f : 𝓢(DVec n,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (affineLine_temperate x v) (affineLine_anti x v hv) f

@[simp] lemma lineSchwartz_apply {n : ℕ} (x v : DVec n) (hv : v≠0) (f : 𝓢(DVec n,ℂ)) (t : ℝ) :
    lineSchwartz x v hv f t=f (x+t•v) := rfl

lemma line_schwartz_integrable {n : ℕ} (x v : DVec n) (hv : v≠0) (f : 𝓢(DVec n,ℂ)) :
    Integrable (fun t : ℝ=>f (x+t•v)) := (lineSchwartz x v hv f).integrable

lemma schwartz_lipschitz {n : ℕ} (f : 𝓢(DVec n,ℂ)) :
    LipschitzWith ⟨SchwartzMap.seminorm ℝ 0 1 f,apply_nonneg _ _⟩ f := by
  apply lipschitzWith_of_nnnorm_fderiv_le f.differentiable
  intro x
  have H := f.le_seminorm ℝ 0 1 x
  simp only [pow_zero,one_mul] at H
  rw [show (1:ℕ)=0+1 by rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at H
  exact H

def oddLineQuotient {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) (t : ℝ) : ℂ :=
  (t:ℂ)⁻¹*(f (x-t•v)-f (x+t•v))

lemma oddLineQuotient_measurable {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Measurable (oddLineQuotient v f x) := by
  unfold oddLineQuotient
  exact (Complex.continuous_ofReal.measurable.inv).mul
    ((f.continuous.measurable.comp (by fun_prop)).sub (f.continuous.measurable.comp (by fun_prop)))

lemma oddLineQuotient_bound {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (x : DVec n) (t : ℝ) (ht : 0<t) :
    ‖oddLineQuotient v f x t‖≤ 2*‖v‖*SchwartzMap.seminorm ℝ 0 1 f := by
  have H := (schwartz_lipschitz f).norm_sub_le (x-t•v) (x+t•v)
  rw [show x-t•v-(x+t•v)=(-2*t)•v by
    calc _ = -(t•v)-t•v := by abel
         _ = ((-t)-t)•v := by rw [sub_smul,neg_smul]
         _ = _ := by congr 1; ring, norm_smul] at H
  simp only [Real.norm_eq_abs,abs_mul,abs_neg,show |(2:ℝ)|=2 by norm_num,abs_of_pos ht] at H
  unfold oddLineQuotient
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ht.le)).trans
  change t⁻¹*(SchwartzMap.seminorm ℝ 0 1 f*(2*t*‖v‖)) ≤ _
  apply le_of_eq
  field_simp [ht.ne'] <;> ring
lemma lineTail_integrable {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) {r : ℝ} (hr : 0<r) :
    IntegrableOn (fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•v)) (Ioi r) := by
  have H : Integrable (fun t : ℝ=>f (x-t•v)) := by
    simpa [sub_eq_add_neg,smul_neg] using! line_schwartz_integrable x (-v) (neg_ne_zero.mpr hv) f
  apply (H.norm.const_mul r⁻¹).integrableOn.mono'
    (by exact (Complex.continuous_ofReal.measurable.inv.mul (f.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have ht' : r<t := ht
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.trans ht')]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr ht'.le) (norm_nonneg _)

lemma oddLineQuotient_integrable {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    IntegrableOn (oddLineQuotient v f x) (Ioi 0) := by
  rw [show Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 by ext t; simp,integrableOn_union]
  constructor
  · have H : Integrable (fun _ : ℝ=>2*‖v‖*SchwartzMap.seminorm ℝ 0 1 f)
      (volume.restrict (Ioc 0 1)) := integrable_const _
    apply H.mono' (oddLineQuotient_measurable v f x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact oddLineQuotient_bound v f x t ht.1
  · have h1 := lineTail_integrable v hv f x (show 0<(1:ℝ) by norm_num)
    have h2 := lineTail_integrable (-v) (neg_ne_zero.mpr hv) f x (show 0<(1:ℝ) by norm_num)
    have H := h1.sub h2
    have he : oddLineQuotient v f x =
      (fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•v))-(fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•(-v))) := by
      funext t; simp [oddLineQuotient,smul_neg,mul_sub]
    rw [he]
    exact H

lemma lineHilbertTrunc_sym {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) {r : ℝ} (hr : 0<r) :
    actualHilbertTrunc v r f x = ((Real.pi:ℂ)⁻¹)*∫ t in Ioi r, oddLineQuotient v f x t := by
  have hp := lineTail_integrable v hv f x hr
  have hq := lineTail_integrable (-v) (neg_ne_zero.mpr hv) f x hr
  let g : ℝ→ℂ := fun t=>(t:ℂ)⁻¹*f (x-t•v)
  have hn : IntegrableOn (fun t=>g (-t)) (Ioi r) := by
    have he : (fun t : ℝ=>g (-t)) = -(fun t : ℝ=>(t:ℂ)⁻¹*f (x-t•(-v))) := by
      funext t; simp [g,smul_neg,neg_smul]
    rw [he]
    exact hq.neg
  have hneg : IntegrableOn g (Iio (-r)) := by
    have hn' : IntegrableOn (fun t : ℝ=>g (-t)) (Ioi (-(-r))) := by simpa using! hn
    have H := hn'.comp_neg_Iio (c := -r)
    simpa only [neg_neg] using! H
  have hset : {t : ℝ | r < |t|}=Ioi r∪Iio (-r) := by
    ext t; simp only [mem_setOf_eq,mem_union,mem_Ioi,mem_Iio,lt_abs]
    constructor <;> intro h <;> rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  unfold actualHilbertTrunc
  change ((Real.pi:ℂ)⁻¹)*(∫ t in {t : ℝ | r < |t|},g t)=_
  rw [hset,setIntegral_union (by
    refine disjoint_left.2 ?_; intro t h1 h2
    exact not_lt_of_ge (by linarith [show r<t from h1]) (show t< -r from h2)) measurableSet_Iio hp hneg,
    ← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi,← integral_add hp hn]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp [g,oddLineQuotient,neg_smul,mul_sub]
  ring

def schwartzHilbertValue {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : ℂ :=
  ((Real.pi:ℂ)⁻¹)*∫ t in Ioi (0:ℝ), oddLineQuotient v f x t

/-- At every point, every nonzero direction and every genuine Schwartz input,
the original sharp principal value exists, using all positive real truncations. -/
theorem schwartz_actualHilbertPV_exists {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    HasActualHilbertPV v f x (schwartzHilbertValue v f x) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let g := oddLineQuotient v f x
  have hg : Integrable g μ := oddLineQuotient_integrable v hv f x
  have H : Tendsto (fun r : ℝ=> ∫ t, (Ioi r).indicator g t ∂μ)
      (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (∫ t, g t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖g t‖)
    · filter_upwards with r
      exact hg.aestronglyMeasurable.indicator measurableSet_Ioi
    · filter_upwards with r
      filter_upwards with t
      by_cases ht : t∈Ioi r <;> simp [Set.indicator,ht]
    · exact hg.norm
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have ht' : 0<t := ht
      have hT : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r<t :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds ht')
      exact tendsto_const_nhds.congr' (by filter_upwards [hT] with r hr; simp [Set.indicator,hr])
  have H' := H.const_mul ((Real.pi:ℂ)⁻¹)
  apply H'.congr'
  filter_upwards [eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with r hr
  rw [lineHilbertTrunc_sym v hv f x hr,integral_indicator measurableSet_Ioi]
  change ((Real.pi:ℂ)⁻¹)*(∫ t in Ioi r, g t ∂volume.restrict (Ioi 0))=_
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]

theorem schwartz_actualHilbertPV_eq {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    actualHilbertPV v f x=schwartzHilbertValue v f x := by
  unfold actualHilbertPV
  have H := schwartz_actualHilbertPV_exists v hv f x
  have Hex : ∃ z, HasActualHilbertPV v f x z := ⟨_,H⟩
  rw [dif_pos Hex]
  exact tendsto_nhds_unique (Classical.choose_spec Hex) H

end
end R411

end

/-! ## R411.HilbertAbelKernel -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def abelKernelCore (ε : ℝ) (t : ℝ) : ℂ :=
  ((Real.pi:ℂ)⁻¹)*(Real.exp (-ε*|t|):ℂ)*(t:ℂ)⁻¹

def symmetricTail (r : ℝ) : Set ℝ := {t : ℝ | r < |t|}

def abelKernel (ε r : ℝ) : ℝ→ℂ :=
  (symmetricTail r).indicator (abelKernelCore ε)

lemma measurable_symmetricTail (r : ℝ) : MeasurableSet (symmetricTail r) := by
  unfold symmetricTail
  exact measurableSet_lt measurable_const continuous_abs.measurable

lemma abelKernel_measurable (ε r : ℝ) : Measurable (abelKernel ε r) := by
  unfold abelKernel abelKernelCore
  refine Measurable.indicator ?_ (measurable_symmetricTail _)
  exact (measurable_const.mul (by fun_prop)).mul Complex.continuous_ofReal.measurable.inv

lemma abelExpAbs_integrable (ε : ℝ) (he : 0<ε) :
    Integrable (fun t : ℝ=>Real.exp (-ε*|t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic he 0).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Iic] with t ht
    rw [abs_of_nonpos ht]
    congr 1
    ring
  · apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [abs_of_pos ht]

lemma abelKernel_integrable (ε r : ℝ) (he : 0<ε) (hr : 0<r) :
    Integrable (abelKernel ε r) := by
  apply ((abelExpAbs_integrable ε he).const_mul (Real.pi⁻¹*r⁻¹)).mono'
    (abelKernel_measurable ε r).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : t∈symmetricTail r
  · have ht' : r < |t| := ht
    rw [abelKernel,indicator_of_mem ht,abelKernelCore,norm_mul,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      norm_inv,Complex.norm_real,Real.norm_eq_abs]
    have H := mul_le_mul_of_nonneg_left (inv_anti₀ hr ht'.le)
      (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.exp_pos (-ε*|t|)).le)
    exact H.trans_eq (by ring)
  · rw [abelKernel,indicator_of_notMem ht,norm_zero]
    positivity

lemma abelKernelCore_odd (ε t : ℝ) :
    abelKernelCore ε (-t)= -abelKernelCore ε t := by
  simp [abelKernelCore]

lemma symmetricTail_eq (r : ℝ) :
    symmetricTail r=Ioi r∪Iio (-r) := by
  ext t
  simp only [symmetricTail,mem_setOf_eq,mem_union,mem_Ioi,mem_Iio,lt_abs]
  constructor <;> intro h <;> rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (by linarith)
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- Pair actual positive and negative halves for any bounded measurable test. -/
lemma abelKernel_pair (ε r : ℝ) (he : 0<ε) (hr : 0<r)
    (h : ℝ→ℂ) (hh : Measurable h) (hb : ∃ C,∀ t,‖h t‖≤C) :
    (∫ t, abelKernel ε r t*h t) =
      ∫ t in Ioi r, abelKernelCore ε t*(h t-h (-t)) := by
  have H : Integrable (fun t=>abelKernel ε r t*h t) := by
    obtain ⟨C,hC⟩ := hb
    simpa only [mul_comm] using! (abelKernel_integrable ε r he hr).bdd_mul hh.aestronglyMeasurable (ae_of_all _ hC)
  have Hfun : (fun t=>abelKernel ε r t*h t) =
      (symmetricTail r).indicator (fun t=>abelKernelCore ε t*h t) := by
    funext t
    by_cases ht : t∈symmetricTail r <;> simp [abelKernel,Set.indicator,ht]
  rw [Hfun] at H
  have Ht : IntegrableOn (fun t=>abelKernelCore ε t*h t) (symmetricTail r) :=
    (integrable_indicator_iff (measurable_symmetricTail r)).mp H
  rw [symmetricTail_eq, integrableOn_union] at Ht
  have hneg : IntegrableOn (fun t=>abelKernelCore ε (-t)*h (-t)) (Ioi r) := Ht.2.comp_neg_Ioi
  rw [Hfun,integral_indicator (measurable_symmetricTail r),symmetricTail_eq,
    setIntegral_union (by
      refine disjoint_left.2 ?_; intro t h1 h2
      exact not_lt_of_ge (by linarith [show r<t from h1]) (show t< -r from h2))
      measurableSet_Iio Ht.1 Ht.2, ← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi,
    ← integral_add Ht.1 hneg]
  apply integral_congr_ae
  filter_upwards with t
  rw [abelKernelCore_odd]
  ring

lemma actualLineConv_abel_pair {n : ℕ} (v : DVec n) (ε r : ℝ) (he : 0<ε) (hr : 0<r)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    actualLineConv v (abelKernel ε r) f x =
      ((Real.pi:ℂ)⁻¹)*∫ t in Ioi r, (Real.exp (-ε*t):ℂ)*oddLineQuotient v f x t := by
  unfold actualLineConv
  rw [abelKernel_pair ε r he hr (fun t=>f (x-t•v)) (f.continuous.measurable.comp (by fun_prop))
    ⟨_,fun t=>SchwartzMap.norm_le_seminorm ℝ f _⟩,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  unfold abelKernelCore oddLineQuotient
  rw [abs_of_pos (hr.trans ht),neg_smul,sub_neg_eq_add]
  ring

lemma exp_phase_difference (b t : ℝ) :
    Complex.exp (↑(-b*t)*Complex.I)-Complex.exp (↑(-b*(-t))*Complex.I) =
      -2*Complex.I*(Real.sin (b*t):ℂ) := by
  have H1 : (-(b)*t:ℝ)=-(b*t) := by ring
  have H2 : (-b*(-t):ℝ)=b*t := by ring
  rw [H1,H2,Complex.exp_mul_I,Complex.exp_mul_I]
  simp [Real.sin_neg,Real.cos_neg]
  ring

lemma abelKernel_fourier (ε r s : ℝ) (he : 0<ε) (hr : 0<r) :
    𝓕 (abelKernel ε r) s =
      (-2*Complex.I/(Real.pi:ℂ)) *
      ((∫ t in Ioi r, Real.exp (-ε*t)*Real.sin (2*Real.pi*s*t)/t : ℝ):ℂ) := by
  rw [Real.fourier_eq']
  simp only [smul_eq_mul,RCLike.inner_apply,starRingEnd_apply,star_trivial]
  let h : ℝ→ℂ := fun t=>Complex.exp (↑(-(2*Real.pi*s)*t)*Complex.I)
  have hh : Continuous h := by unfold h; fun_prop
  have hnorm : ∀ t, ‖h t‖≤1 := by intro t; unfold h; rw [Complex.norm_exp]; simp
  have Hfun : (fun t : ℝ=> Complex.exp (↑(-2*Real.pi*(s*t))*Complex.I)*abelKernel ε r t)=
      fun t=>abelKernel ε r t*h t := by
    funext t
    rw [mul_comm]
    congr 3
    ring
  rw [Hfun,abelKernel_pair ε r he hr h hh.measurable ⟨1,hnorm⟩,← integral_complex_ofReal,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have ht' : 0<t := hr.trans ht
  rw [show h t-h (-t)= -2*Complex.I*(Real.sin (2*Real.pi*s*t):ℂ) from
    exp_phase_difference (2*Real.pi*s) t,abelKernelCore,abs_of_pos ht']
  push_cast
  ring

end
end R411

end

/-! ## R411.HilbertAbelLimit -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def abelDelta (j : ℕ) : ℝ := 1/((j:ℝ)+1)
lemma abelDelta_pos (j : ℕ) : 0<abelDelta j := by unfold abelDelta; positivity
lemma abelDelta_le_one (j : ℕ) : abelDelta j≤1 := by
  unfold abelDelta
  apply (div_le_iff₀ (by positivity)).2
  linarith [show 0≤(j:ℝ) by positivity]
lemma abelDelta_tendsto : Tendsto abelDelta atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma abelSin_tail_error (ε b r : ℝ) (he : 0<ε) (hr : 0<r) :
    |(∫ t in Ioi r, Real.exp (-ε*t)*Real.sin (b*t)/t)-abelSin ε b|≤ |b| *r := by
  let g : ℝ→ℝ := fun t=>Real.exp (-ε*t)*Real.sin (b*t)/t
  have hg : IntegrableOn g (Ioi 0) := abelSin_integrable ε b he
  have hset : Ioi (0:ℝ)=Ioc 0 r ∪ Ioi r := by
    ext t
    simp
    constructor
    · intro ht; by_cases H : t≤r
      · exact Or.inl ⟨ht,H⟩
      · exact Or.inr (lt_of_not_ge H)
    · intro ht; rcases ht with h|h; exact h.1; exact hr.trans h
  have h0 := hg.mono_set (show Ioc 0 r⊆Ioi 0 from fun t ht=>ht.1)
  have h1 := hg.mono_set (Ioi_subset_Ioi hr.le)
  have H : abelSin ε b = (∫ t in Ioc 0 r,g t)+(∫ t in Ioi r,g t) := by
    change (∫ t in Ioi 0,g t)=_
    rw [hset,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h0 h1]
  rw [H]
  change |(∫ t in Ioi r,g t)-((∫ t in Ioc 0 r,g t)+(∫ t in Ioi r,g t))|≤_
  rw [show (∫ t in Ioi r,g t)-((∫ t in Ioc 0 r,g t)+(∫ t in Ioi r,g t))=-(∫ t in Ioc 0 r,g t) by ring,abs_neg,← Real.norm_eq_abs]
  have HM : (volume:Measure ℝ) (Ioc 0 r) < ⊤ := measure_Ioc_lt_top
  have Hbound : ∀ t ∈ Ioc (0:ℝ) r, ‖g t‖≤|b| := by
    intro t ht
    have ht' : 0<t := ht.1
    unfold g
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos ht']
    apply (div_le_iff₀ ht').2
    calc
      _ ≤ Real.exp (-ε*t)*|b*t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_pos _).le
      _ ≤ 1*|b*t| := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (abs_nonneg _)
      _ = _ := by rw [one_mul,abs_mul,abs_of_pos ht']
  have H' := norm_setIntegral_le_of_norm_le_const HM Hbound
  simpa [Measure.real,Real.volume_Ioc,sub_zero,hr.le] using! H'

def abelExact (ε s : ℝ) : ℂ :=
  (-2*Complex.I/(Real.pi:ℂ))*(Real.arctan (2*Real.pi*s/ε):ℂ)

lemma abelExact_norm (ε s : ℝ) : ‖abelExact ε s‖≤1 := by
  unfold abelExact
  rw [norm_mul,norm_div,norm_mul,norm_neg,Complex.norm_two,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs]
  have H : |Real.arctan (2*Real.pi*s/ε)|≤Real.pi/2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  calc _ ≤ 2/Real.pi*(Real.pi/2) := mul_le_mul_of_nonneg_left H (by positivity)
       _ = 1 := by field_simp [Real.pi_ne_zero]

lemma abelKernel_fourier_error (ε r s : ℝ) (he : 0<ε) (hr : 0<r) :
    ‖𝓕 (abelKernel ε r) s-abelExact ε s‖≤4*|s| *r := by
  rw [abelKernel_fourier ε r s he hr,abelExact,← mul_sub,← Complex.ofReal_sub,norm_mul,norm_div,norm_mul,
    norm_neg,Complex.norm_two,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs]
  rw [← abelSin_eq_arctan ε (2*Real.pi*s) he]
  have H := abelSin_tail_error ε (2*Real.pi*s) r he hr
  refine (mul_le_mul_of_nonneg_left H (show 0≤2/Real.pi by positivity)).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_pos Real.pi_pos,show |(2:ℝ)|=2 by norm_num]
  field_simp [Real.pi_ne_zero] <;> ring
lemma abelExact_tendsto (s : ℝ) :
    Tendsto (fun j=>abelExact (abelDelta j) s) atTop
      (nhds (-Complex.I*(if s<0 then -1 else if 0< s then 1 else 0))) := by
  have harg : ∀ j, 2*Real.pi*s/abelDelta j= (2*Real.pi*s)*((j:ℝ)+1) := by
    intro j
    unfold abelDelta
    field_simp [show (j:ℝ)+1≠0 by positivity]
  have hc : Tendsto (fun j : ℕ=>(j:ℝ)+1) atTop atTop := by
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
    exact H.congr (fun j=>by simp [Function.comp_def])
  by_cases hs : s<0
  · have H := Real.tendsto_arctan_atBot.comp (hc.atTop_mul_neg (show 2*Real.pi*s<0 by nlinarith [Real.pi_pos]) tendsto_const_nhds)
    have H' : Tendsto (fun j : ℕ=>Real.arctan (2*Real.pi*s/abelDelta j)) atTop (nhds (-(Real.pi/2))) := by
      apply (H.mono_right nhdsWithin_le_nhds).congr
      intro j
      simp only [Function.comp_apply,harg]
      congr 1
      ring
    have HT := H'.ofReal.const_mul (-2*Complex.I/(Real.pi:ℂ))
    simp only [if_pos hs]
    convert HT using 1 <;> simp [abelExact]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
  · by_cases hs' : 0<s
    · have H := Real.tendsto_arctan_atTop.comp (Filter.Tendsto.const_mul_atTop (show 0<2*Real.pi*s by positivity) hc)
      have H' : Tendsto (fun j : ℕ=>Real.arctan (2*Real.pi*s/abelDelta j)) atTop (nhds (Real.pi/2)) := by
        apply (H.mono_right nhdsWithin_le_nhds).congr
        intro j
        simp only [Function.comp_apply,harg]
      have HT := H'.ofReal.const_mul (-2*Complex.I/(Real.pi:ℂ))
      simp only [if_neg hs,if_pos hs']
      convert HT using 1 <;> simp [abelExact]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
    · have H : s=0 := by linarith
      subst s
      simp [abelExact,tendsto_const_nhds]

lemma abelKernel_fourier_tendsto (s : ℝ) :
    Tendsto (fun j=>𝓕 (abelKernel (abelDelta j) (abelDelta j)) s) atTop
      (nhds (-Complex.I*(if s<0 then -1 else if 0< s then 1 else 0))) := by
  have H : Tendsto (fun j=>𝓕 (abelKernel (abelDelta j) (abelDelta j)) s-abelExact (abelDelta j) s)
      atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>abelKernel_fourier_error _ _ _ (abelDelta_pos j) (abelDelta_pos j))
    simpa using! abelDelta_tendsto.const_mul (4*|s|)
  have H' := H.add (abelExact_tendsto s)
  simpa using! H'

lemma abelKernel_fourier_bound (s : ℝ) (j : ℕ) :
    ‖𝓕 (abelKernel (abelDelta j) (abelDelta j)) s‖≤1+4*|s| := by
  let z := abelExact (abelDelta j) s
  calc
    _ = ‖(𝓕 (abelKernel (abelDelta j) (abelDelta j)) s-z)+z‖ := by rw [sub_add_cancel]
    _ ≤ ‖𝓕 (abelKernel (abelDelta j) (abelDelta j)) s-z‖+‖z‖ := norm_add_le _ _
    _ ≤ 4*|s| *abelDelta j+1 := add_le_add (abelKernel_fourier_error _ _ _ (abelDelta_pos j) (abelDelta_pos j)) (abelExact_norm _ _)
    _ ≤ _ := by nlinarith [abelDelta_le_one j,mul_le_mul_of_nonneg_left (abelDelta_le_one j) (show 0≤4*|s| by positivity)]

/-- Simultaneous damping and sharp truncation converge to the true physical
PV on every Schwartz input, pointwise at every x. -/
lemma actualLineConv_abel_tendsto {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Tendsto (fun j=>actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f x) atTop
      (nhds (schwartzHilbertValue v f x)) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let g := oddLineQuotient v f x
  have hg : Integrable g μ := oddLineQuotient_integrable v hv f x
  have H : Tendsto (fun j : ℕ=>∫ t, (Ioi (abelDelta j)).indicator
      (fun t=>(Real.exp (-abelDelta j*t):ℂ)*g t) t ∂μ)
      atTop (nhds (∫ t,g t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun t=>‖g t‖)
    · intro j
      exact ((by fun_prop : Measurable (fun t : ℝ=>(Real.exp (-abelDelta j*t):ℂ))).mul
        (oddLineQuotient_measurable v f x)).aestronglyMeasurable.indicator measurableSet_Ioi
    · exact hg.norm
    · intro j
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      by_cases Ht : t∈Ioi (abelDelta j)
      · rw [indicator_of_mem Ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by
          have ht' : 0<t := ht
          nlinarith [abelDelta_pos j])) (norm_nonneg _)).trans_eq (one_mul _)
      · rw [indicator_of_notMem Ht,norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have ht' : 0<t := ht
      have HA := abelDelta_tendsto.neg.mul_const t
      have HB := ((Real.continuous_exp.tendsto _).comp HA).ofReal.mul (tendsto_const_nhds (x:=g t))
      have HC : Tendsto (fun j=> (Real.exp (-abelDelta j*t):ℂ)*g t) atTop (nhds (g t)) := by simpa using! HB
      apply HC.congr'
      filter_upwards [abelDelta_tendsto.eventually (Iio_mem_nhds ht')] with j hj
      rw [indicator_of_mem (show t∈Ioi (abelDelta j) from hj)]
  have H' := H.const_mul ((Real.pi:ℂ)⁻¹)
  apply H'.congr
  intro j
  rw [actualLineConv_abel_pair v _ _ (abelDelta_pos j) (abelDelta_pos j) f x,
    integral_indicator measurableSet_Ioi]
  change ((Real.pi:ℂ)⁻¹)*(∫ t in Ioi (abelDelta j), (Real.exp (-abelDelta j*t):ℂ)*g t ∂volume.restrict (Ioi 0))=_
  rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (abelDelta_pos j).le)]

end
end R411

end

/-! ## R411.HilbertMultiplierConsistency -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def abelApproxSymbol {n : ℕ} (v : DVec n) (j : ℕ) : ActualSymbol n :=
  lineConvSymbol v (abelKernel (abelDelta j) (abelDelta j))
    (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j))

lemma abelApproxSymbol_limit {n : ℕ} (v ξ : DVec n) :
    Tendsto (fun j => (abelApproxSymbol v j).m ξ) atTop
      (nhds ((actualHilbertSymbol v).m ξ)) := by
  change Tendsto (fun j=>𝓕 (abelKernel (abelDelta j) (abelDelta j)) (inner ℝ v ξ)) atTop
    (nhds (-Complex.I*(if inner ℝ ξ v < 0 then -1 else if 0 < inner ℝ ξ v then 1 else 0)))
  rw [real_inner_comm v ξ]
  exact abelKernel_fourier_tendsto (inner ℝ v ξ)

lemma abelApproxSymbol_bound {n : ℕ} (v ξ : DVec n) (j : ℕ) :
    ‖(abelApproxSymbol v j).m ξ‖≤1+4*‖v‖*‖ξ‖ := by
  have H := abelKernel_fourier_bound (inner ℝ v ξ) j
  exact H.trans (by nlinarith [abs_real_inner_le_norm v ξ])

def actualAbelLp {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) : ActualL2 n :=
  (actualLineConv_memLp v
    (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j))
    (abelKernel_measurable _ _) f).toLp
    (actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f)

lemma actualAbelLp_eq_multiplier {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) :
    actualAbelLp v f j=actualFourierMultiplier (abelApproxSymbol v j) (schwartzEmbed n f) :=
  actualLineConv_eq_multiplier v (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j)) (abelKernel_measurable _ _) f

lemma actualAbelLp_ae {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) :
    (actualAbelLp v f j : DVec n→ℂ)=ᵐ[volume] actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f :=
  (actualLineConv_memLp v (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j))
    (abelKernel_measurable _ _) f).coeFn_toLp

lemma actualL2_norm_sq_integral {n : ℕ} (u : ActualL2 n) :
    ‖u‖^2=∫ x, ‖u x‖^2 := by
  have H := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) u
  rw [L2.inner_def] at H
  simp only [inner_self_eq_norm_sq_to_K] at H
  change (∫ x, ((‖u x‖:ℝ):ℂ)^2) = ((‖u‖:ℝ):ℂ)^2 at H
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at H
  exact_mod_cast H.symm

lemma abel_symbol_difference_limit {n : ℕ} (v : DVec n) (F : 𝓢(DVec n,ℂ)) :
    Tendsto (fun j : ℕ=> ∫ ξ, ‖((abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ)*F ξ‖^2)
      atTop (nhds 0) := by
  let S := SchwartzMap.seminorm ℝ 0 0 F
  let g : DVec n→ℝ := fun ξ=>(8+32*‖v‖^2*‖ξ‖^2)*S*‖F ξ‖
  have hg : Integrable g := by
    have H := (F.integrable.norm.const_mul (8*S)).add
      ((F.integrable_pow_mul volume 2).const_mul (32*‖v‖^2*S))
    convert H using 1
    funext ξ
    simp [g]
    ring
  have hD : Tendsto (fun j : ℕ=> ∫ ξ, ‖((abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ)*F ξ‖^2)
      atTop (nhds (∫ _ : DVec n, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro j
      exact (((abelApproxSymbol v j).measurable.sub (actualHilbertSymbol v).measurable).mul
        F.continuous.measurable).norm.pow_const 2 |>.aestronglyMeasurable
    · exact hg
    · intro j
      filter_upwards with ξ
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      have H : ‖(abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ‖≤2+4*‖v‖*‖ξ‖ := by
        exact (norm_sub_le _ _).trans (by
          have h1 := abelApproxSymbol_bound v ξ j
          have h2 := (actualHilbertSymbol v).bound ξ
          change ‖(actualHilbertSymbol v).m ξ‖≤1 at h2
          linarith)
      have H2 : ‖(abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ‖^2≤
          8+32*‖v‖^2*‖ξ‖^2 := by
        calc _ ≤ (2+4*‖v‖*‖ξ‖)^2 := by gcongr
             _ ≤ _ := by nlinarith [sq_nonneg (2-4*‖v‖*‖ξ‖)]
      have HF := SchwartzMap.norm_le_seminorm ℝ F ξ
      change ‖F ξ‖≤S at HF
      have HF2 : ‖F ξ‖^2≤S*‖F ξ‖ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right HF (norm_nonneg _)
      calc
        _ ≤ (8+32*‖v‖^2*‖ξ‖^2)*(S*‖F ξ‖) := mul_le_mul H2 HF2 (sq_nonneg _) (by positivity)
        _ = g ξ := by unfold g; ring
    · filter_upwards with ξ
      have H := (((abelApproxSymbol_limit v ξ).sub (tendsto_const_nhds (x:=(actualHilbertSymbol v).m ξ))).mul (tendsto_const_nhds (x:=F ξ))).norm.pow 2
      simpa using! H
  simpa using! hD

lemma actualAbelLp_norm_sq_error {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) :
    ‖actualAbelLp v f j-actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f)‖^2 =
      ∫ ξ, ‖((abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ)*
        (SchwartzMap.fourierTransformCLM ℂ f) ξ‖^2 := by
  rw [actualAbelLp_eq_multiplier,← (actualFourierL2 n).norm_map, map_sub,actualL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
    (actualFourierL2 n (actualFourierMultiplier (abelApproxSymbol v j) (schwartzEmbed n f)))
    (actualFourierL2 n (actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f))),
    actualFourierMultiplier_freq_ae (abelApproxSymbol v j) (schwartzEmbed n f),
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) (schwartzEmbed n f),
    show (actualFourierL2 n (schwartzEmbed n f) : DVec n→ℂ)=ᵐ[volume]
      (SchwartzMap.fourierTransformCLM ℂ f) by
        rw [actualFourierL2_on_schwartz]; exact (SchwartzMap.fourierTransformCLM ℂ f).coeFn_toLp (p := 2) (by norm_num) volume]
    with ξ h1 h2 h3 h4
  rw [h1,Pi.sub_apply,h2,h3,h4,sub_mul]

lemma actualAbelLp_tendsto {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) :
    Tendsto (actualAbelLp v f) atTop
      (nhds (actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H := abel_symbol_difference_limit v (SchwartzMap.fourierTransformCLM ℂ f)
  simp_rw [← actualAbelLp_norm_sq_error v f] at H
  have HS := (Real.continuous_sqrt.tendsto (0:ℝ)).comp H
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using! HS

/-- The actual all-positive-radius principal-value line Hilbert transform on
Schwartz functions agrees a.e. with the genuine L² sign Fourier multiplier. -/
theorem actualHilbertPV_eq_sign_multiplier_schwartz {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) :
    actualHilbertPV v f =ᵐ[volume]
      (actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f) : DVec n→ℂ) := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f)
  obtain ⟨ns,hns,hconv⟩ := (tendstoInMeasure_of_tendsto_Lp (actualAbelLp_tendsto v f)).exists_seq_tendsto_ae
  have he : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, actualAbelLp v f j x=
      actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f x :=
    ae_all_iff.mpr (actualAbelLp_ae v f)
  filter_upwards [hconv,he] with x hx ha
  have HT := (actualLineConv_abel_tendsto v hv f x).comp hns.tendsto_atTop
  have hx' : Tendsto (fun j=>actualLineConv v (abelKernel (abelDelta (ns j)) (abelDelta (ns j))) f x)
      atTop (nhds (H x)) := hx.congr (fun j=>ha (ns j))
  rw [schwartz_actualHilbertPV_eq v hv f x]
  exact tendsto_nhds_unique HT hx'

/-- Genuine one-direction L² bound, now transferred to the physical PV on
the Schwartz core, rather than just a stipulated sign multiplier. -/
theorem actualHilbertPV_schwartz_L2_bound {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) :
    ∃ hf : MemLp (actualHilbertPV v f) 2 volume,
      ‖hf.toLp (actualHilbertPV v f)‖≤ ‖schwartzEmbed n f‖ := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f)
  have he := actualHilbertPV_eq_sign_multiplier_schwartz v hv f
  let hf : MemLp (actualHilbertPV v f) 2 volume := (Lp.memLp H).ae_eq he.symm
  refine ⟨hf,?_⟩
  have HE : hf.toLp (actualHilbertPV v f)=H := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans he
  rw [HE]
  exact (actualFourierMultiplier_norm_le (actualHilbertSymbol v) (schwartzEmbed n f)).trans_eq (one_mul _)

end
end R411

end

/-! ## R411.PositiveWeakVitali -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option diagnostics false

/-- True Lebesgue 1D Vitali mass bound, no measurability hypothesis on the
covered set. Witness balls are genuine intervals, radii uniformly bounded. -/
theorem realVitali_mass (g : ℝ→ℝ≥0∞) (E : Set ℝ) (a0 : ℝ≥0∞) (R : ℝ)
    (h : ∀ t∈E, ∃ r : ℝ, 0<r ∧ r≤R ∧
       a0*volume (closedBall t r)≤∫⁻ s in closedBall t r,g s) :
    a0*volume E≤5*∫⁻ t,g t := by
  classical
  let r : E→ℝ := fun t=>Classical.choose (h t.val t.property)
  have hr (t : E) : 0<r t ∧ r t≤R ∧
      a0*volume (closedBall (t:ℝ) (r t))≤∫⁻ s in closedBall (t:ℝ) (r t),g s :=
    Classical.choose_spec (h t.val t.property)
  obtain ⟨u,_,hd,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (univ:Set E) (fun t=> (t:ℝ)) r R (fun t _=>(hr t).2.1) 5 (by norm_num)
  have hcount : u.Countable := hd.countable_of_nonempty_interior (by
    intro t ht
    refine ⟨(t:ℝ),?_⟩
    exact interior_mono ball_subset_closedBall (by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self (hr t).1))
  letI : Countable u := hcount.to_subtype
  let B : u→Set ℝ := fun t=>closedBall (t.val:ℝ) (r t.val)
  let B5 : u→Set ℝ := fun t=>closedBall (t.val:ℝ) (5*r t.val)
  have hE : E⊆⋃ t : u,B5 t := by
    intro t ht
    let a : E := ⟨t,ht⟩
    obtain ⟨b,hb,hsub⟩ := hcov a (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hsub (mem_closedBall_self (hr a).1.le)⟩
  have hm : ∀ t : u, volume (B5 t)=5*volume (B t) := by
    intro t
    simp only [B,B5,Real.volume_closedBall]
    rw [show 2*(5*r t.val)=5*(2*r t.val) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5)]
    norm_num
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    exact hd a.property b.property (fun h=>hab (Subtype.ext h))
  have hA : a0*volume E ≤ a0*∑' t : u, volume (B5 t) :=
    mul_le_mul_right ((measure_mono hE).trans (measure_iUnion_le B5)) a0
  have hB : a0*∑' t : u, volume (B5 t) = 5*∑' t : u, a0*volume (B t) := by
    simp_rw [hm,ENNReal.tsum_mul_left]
    ac_rfl
  have hC : (∑' t : u, a0*volume (B t)) ≤ ∑' t : u, ∫⁻ s in B t,g s :=
    ENNReal.tsum_le_tsum (fun t=>(hr t.val).2.2)
  have hD : (∑' t : u, ∫⁻ s in B t,g s) = ∫⁻ s in ⋃ t : u,B t,g s := by
    rw [lintegral_iUnion (fun _=>measurableSet_closedBall) hdis]
  have hE' : (∫⁻ s in ⋃ t : u,B t,g s) ≤ ∫⁻ s,g s := by
    conv_rhs => rw [← Measure.restrict_univ (μ:=(volume:Measure ℝ))]
    exact lintegral_mono_set (subset_univ _)
  exact hA.trans (hB.le.trans (mul_le_mul_right (hC.trans (hD.le.trans hE')) 5))

lemma positiveAverage_threshold {a r : ℝ} (ha : 0<a) (hr : 0<r) (I : ℝ≥0∞) :
    ENNReal.ofReal a < ENNReal.ofReal (1/(2*r))*I ↔
      ENNReal.ofReal (2*r*a) < I := by
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div,mul_comm,
    ← div_eq_mul_inv,ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul ha.le,mul_comm a]

/-- One-dimensional true weak (1,1) for any bounded family of positive
radii: no countability or integrability of g is needed for the covering. -/
theorem realMax_weak1_bounded_radii (g : ℝ→ℝ≥0∞) (a R : ℝ) (ha : 0<a) :
    ENNReal.ofReal a * volume {x : ℝ | ∃ r : ℝ, 0<r ∧ r≤R ∧
      ENNReal.ofReal a < ENNReal.ofReal (1/(2*r))*∫⁻ t in closedBall x r,g t}
      ≤ 5*∫⁻ t,g t := by
  apply realVitali_mass g _ (ENNReal.ofReal a) R
  intro t ht
  rcases ht with ⟨r,hr,hrR,havg⟩
  refine ⟨r,hr,hrR,?_⟩
  rw [Real.volume_closedBall,← ENNReal.ofReal_mul ha.le,mul_comm a]
  exact (positiveAverage_threshold ha hr _).mp havg |>.le

end
end R411

end

/-! ## R411.PositiveWeakTransfer -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

def actualRatLineMaxBounded {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤R}, actualLineAverage v q.val f x

lemma actualRatLineMaxBounded_measurable {n : ℕ} (v : DVec n) (R : ℝ)
    {f : DInput n} (hf : Measurable f) : Measurable (actualRatLineMaxBounded v R f) :=
  Measurable.iSup (fun _=>actualLineAverage_measurable v _ hf)

/-- Exact orbit integration identity, using true Lebesgue translation
invariance on the full Euclidean space, not an assumed disintegration. -/
lemma orbit_lintegral_mass {n : ℕ} (v : DVec n) (T : ℝ) (g : DVec n→ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, ∫⁻ t in Icc (-T) T,g (x-t•v)) =
      ENNReal.ofReal (2*T)*∫⁻ x,g x := by
  have H : Measurable (Function.uncurry (fun (x : DVec n) (t : ℝ)=>g (x-t•v))) :=
    hg.comp (measurable_fst.sub (measurable_snd.smul measurable_const))
  rw [lintegral_lintegral_swap H.aemeasurable]
  simp_rw [lintegral_sub_right_eq_self]
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,
    show T-(-T)=2*T by ring,mul_comm]

lemma lintegral_closedBall_translate (g : ℝ→ℝ≥0∞) (t r : ℝ) :
    (∫⁻ s in closedBall t r,g s)=(∫⁻ u in Icc (-r) r,g (u+t)) := by
  rw [← lintegral_indicator measurableSet_closedBall,← lintegral_indicator measurableSet_Icc]
  have H : (fun u=>(closedBall t r).indicator g (u+t)) =
      (Icc (-r) r).indicator (fun u=>g (u+t)) := by
    funext u
    have Ht : u+t∈closedBall t r ↔ u∈Icc (-r) r := by
      rw [Real.closedBall_eq_Icc]
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    by_cases h : u∈Icc (-r) r
    · rw [indicator_of_mem h,indicator_of_mem (Ht.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt Ht.mp h)]
  rw [← H,lintegral_add_right_eq_self]

def orbitCut {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n) (x : DVec n) : ℝ→ℝ≥0∞ :=
  (Icc (-(2*R)) (2*R)).indicator (fun t=>‖f (x-t•v)‖ₑ)

def orbitLevel {n : ℕ} (v : DVec n) (R : ℝ) (E : Set (DVec n)) (x : DVec n) : Set ℝ :=
  {t : ℝ | t∈Icc (-R) R ∧ x-t•v∈E}

lemma orbitLevel_volume {n : ℕ} (v : DVec n) (R : ℝ) {E : Set (DVec n)} (hE : MeasurableSet E) (x : DVec n) :
    volume (orbitLevel v R E x)= ∫⁻ t in Icc (-R) R,E.indicator (fun _=>1) (x-t•v) := by
  let A := {t : ℝ | x-t•v∈E}
  have hA : MeasurableSet A := hE.preimage (by fun_prop)
  have H : (fun t : ℝ=> E.indicator (fun _ : DVec n=> (1:ℝ≥0∞)) (x-t•v)) =
      A.indicator (fun _ : ℝ=>1) := by
    funext t
    by_cases ht : t∈A
    · rw [indicator_of_mem (show x-t•v∈E from ht),indicator_of_mem ht]
    · change x-t•v∉E at ht
      rw [indicator_of_notMem ht,indicator_of_notMem (show t∉A from ht)]
  rw [H,lintegral_indicator hA,lintegral_const,Measure.restrict_restrict hA,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  rw [show orbitLevel v R E x=A∩Icc (-R) R by ext t; simp [orbitLevel,A,and_comm]]

lemma orbitCut_lineAverage {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n)
    (x : DVec n) (t r : ℝ) (ht : t∈Icc (-R) R) (hr : 0<r) (hrR : r≤R) :
    actualLineAverage v r f (x-t•v)=
      ENNReal.ofReal (1/(2*r))*∫⁻ s in closedBall t r,orbitCut v R f x s := by
  unfold actualLineAverage
  rw [lintegral_closedBall_translate]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
  have H : s+t∈Icc (-(2*R)) (2*R) := by
    constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  rw [orbitCut,indicator_of_mem H,add_smul]
  congr 2
  abel

lemma orbitLevel_weak {n : ℕ} (v : DVec n) (R : ℝ) (f : DInput n) (a : ℝ) (ha : 0<a)
    (x : DVec n) :
    ENNReal.ofReal a*volume (orbitLevel v R {y | ENNReal.ofReal a<actualRatLineMaxBounded v R f y} x)
      ≤5*∫⁻ s,orbitCut v R f x s := by
  apply realVitali_mass (orbitCut v R f x) _ (ENNReal.ofReal a) R
  intro t ht
  have htI : t∈Icc (-R) R := ht.1
  have hA : ENNReal.ofReal a<actualRatLineMaxBounded v R f (x-t•v) := ht.2
  rcases lt_iSup_iff.mp hA with ⟨q,hq⟩
  have hqpos : 0<(q.val:ℝ) := q.property.1
  have hqR : (q.val:ℝ)≤R := q.property.2
  refine ⟨_,hqpos,hqR,?_⟩
  rw [orbitCut_lineAverage v R f x t q.val htI hqpos hqR] at hq
  rw [Real.volume_closedBall,← ENNReal.ofReal_mul ha.le,mul_comm a]
  exact (positiveAverage_threshold ha hqpos _).mp hq |>.le

/-- Weak (1,1) for the measurable maximal over ALL positive rational
radii up to an arbitrary bound R, uniform in R and actual direction. -/
theorem actualRatLineMaxBounded_weak1 {n : ℕ} (v : DVec n) (R : ℝ) (hR : 0<R)
    {f : DInput n} (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualRatLineMaxBounded v R f x}
      ≤10*∫⁻ x,‖f x‖ₑ := by
  let E := {x | ENNReal.ofReal a<actualRatLineMaxBounded v R f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (actualRatLineMaxBounded_measurable v R hf)
  have HF : (∫⁻ x, volume (orbitLevel v R E x)) =
      ENNReal.ofReal (2*R)*volume E := by
    simp_rw [orbitLevel_volume v R hE]
    rw [orbit_lintegral_mass v R _ (measurable_const.indicator hE),lintegral_indicator hE,lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  have HC : (∫⁻ x, ∫⁻ s,orbitCut v R f x s)=ENNReal.ofReal (4*R)*∫⁻ x,‖f x‖ₑ := by
    simp_rw [orbitCut,lintegral_indicator measurableSet_Icc]
    rw [orbit_lintegral_mass v (2*R) _ hf.enorm,show 2*(2*R)=4*R by ring]
  have H := lintegral_mono (μ:=(volume:Measure (DVec n))) (orbitLevel_weak v R f a ha)
  change (∫⁻ x, ENNReal.ofReal a*volume (orbitLevel v R E x))≤
    ∫⁻ x,5*∫⁻ s,orbitCut v R f x s at H
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ (by norm_num),HF,HC] at H
  rw [show ENNReal.ofReal (4*R)=2*ENNReal.ofReal (2*R) by
    rw [show 4*R=2*(2*R) by ring,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; norm_num] at H
  apply (ENNReal.mul_le_mul_iff_right (a:=ENNReal.ofReal (2*R)) (by positivity) ENNReal.ofReal_ne_top).mp
  calc
    _ = ENNReal.ofReal a*(ENNReal.ofReal (2*R)*volume E) := by dsimp [E]; ac_rfl
    _ ≤ 5*(2*ENNReal.ofReal (2*R)*(∫⁻ x,‖f x‖ₑ)) := H
    _ = _ := by ring

end
end R411

end

/-! ## R411.PositiveWeakAll -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

/-- True strict level set equality: arbitrary real radii can be replaced by
positive rational radii because the interval mass is monotone and the
normalizing denominator can be increased arbitrarily little. -/
theorem actualLineMax_level_eq_rat_union {n : ℕ} (v : DVec n) (f : DInput n)
    (a : ℝ) (ha : 0<a) :
    {x | ENNReal.ofReal a<actualLineMax v f x} =
      ⋃ j : ℕ,{x | ENNReal.ofReal a<actualRatLineMaxBounded v ((j:ℝ)+1) f x} := by
  ext x
  constructor
  · intro hx
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualLineAverage v r.val f x at hx
    rcases lt_iSup_iff.mp hx with ⟨r,hr⟩
    have hrpos : 0<r.val := r.property
    have hI := (positiveAverage_threshold ha hrpos _).mp hr
    obtain ⟨b,hb,hbr,hbI⟩ := ENNReal.lt_iff_exists_real_btwn.mp hI
    have hbpos : 0<b := ENNReal.ofReal_pos.mp ((zero_le).trans_lt hbr)
    have hbr' : 2*r.val*a<b := (ENNReal.ofReal_lt_ofReal_iff hbpos).mp hbr
    have hrb : r.val < b/(2*a) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨q,hqr,hqb⟩ := exists_rat_btwn hrb
    have hqpos : 0<(q:ℝ) := hrpos.trans hqr
    have hqb' : 2*(q:ℝ)*a<b := by
      have H := (lt_div_iff₀ (by positivity : 0<2*a)).mp hqb
      linarith
    have hI' : (∫⁻ t in Icc (-r.val) r.val, ‖f (x-t•v)‖ₑ) ≤
        ∫⁻ t in Icc (-(q:ℝ)) (q:ℝ), ‖f (x-t•v)‖ₑ :=
      lintegral_mono_set (Icc_subset_Icc (by linarith) hqr.le)
    have hq : ENNReal.ofReal a<actualLineAverage v q f x :=
      (positiveAverage_threshold ha hqpos _).mpr
        (((ENNReal.ofReal_lt_ofReal_iff hbpos).mpr hqb').trans (hbI.trans_le hI'))
    obtain ⟨j,hj⟩ := exists_nat_gt (q:ℝ)
    have hqj : (q:ℝ)≤(j:ℝ)+1 := by linarith
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualLineAverage v q.val f x
    exact lt_iSup_iff.mpr ⟨⟨q,⟨hqpos,hqj⟩⟩,hq⟩
  · intro hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualLineAverage v q.val f x at hj
    rcases lt_iSup_iff.mp hj with ⟨q,hq⟩
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualLineAverage v r.val f x
    exact lt_iSup_iff.mpr ⟨⟨q.val,q.property.1⟩,hq⟩

lemma actualRatLineMaxBounded_monotone {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    Monotone (fun R=>actualRatLineMaxBounded v R f x) := by
  intro R S hRS
  apply iSup_le
  intro q
  exact le_iSup (fun q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤S}=>actualLineAverage v q.val f x)
    ⟨q.val,⟨q.property.1,q.property.2.trans hRS⟩⟩

/-- Every real radius, all dimensions and arbitrary measurable input;
uniform weak (1,1) constant 10 for each actual centered line maximal. -/
theorem actualLineMax_weak1 {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualLineMax v f x} ≤10*∫⁻ x,‖f x‖ₑ := by
  let E : ℕ→Set (DVec n) := fun j=>{x | ENNReal.ofReal a<actualRatLineMaxBounded v ((j:ℝ)+1) f x}
  have hm : Monotone E := by
    intro i j hij
    intro x hx
    exact hx.trans_le (actualRatLineMaxBounded_monotone v f x (by exact_mod_cast Nat.add_le_add_right hij 1))
  rw [actualLineMax_level_eq_rat_union v f a ha]
  change ENNReal.ofReal a*volume (⋃ j,E j)≤_
  rw [hm.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro j
  exact actualRatLineMaxBounded_weak1 v _ (by positivity) hf a ha

/-- Actual weak upper half of Theorem 1.1 for its positive line operator,
all N, all n (indeed no lower dimension threshold is needed for weak upper). -/
theorem paper_line_positive_weak_upper : ∀ n N : ℕ, ∀ V : Finset (DVec n),
    AdmissibleDirections V N → ∀ f : DInput n, Measurable f →
    actualWeakL1 (actualFiniteMax DirectionalKind.positive V f) ≤
      ENNReal.ofReal (10*N)*actualInputLp 1 f := by
  intro n N V hV f hf
  unfold actualWeakL1
  apply iSup_le
  intro a
  have H := weak_finite_union_bound
    (fun v : {v // v∈V}=>actualLineMax v.val f) a.property
    (10*∫⁻ x,‖f x‖ₑ) (fun v=>actualLineMax_weak1 v.val hf a.val a.property)
  change ENNReal.ofReal a.val*volume {x | ENNReal.ofReal a.val<⨆ v : {v // v∈V},actualLineMax v.val f x}≤_
  apply H.trans
  rw [show Fintype.card {v // v∈V}=V.card by simp,nsmul_eq_mul]
  have hcard : (V.card:ℝ≥0∞)≤N := by exact_mod_cast hV.1
  have Hcard := mul_le_mul_left hcard (10*∫⁻ x,‖f x‖ₑ)
  refine Hcard.trans_eq ?_
  simp [actualInputLp,actualOutputLp,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤10)]
  ring

end
end R411

end

/-! ## R411.ThinWeakVitali -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
theorem euclidVitali_mass {k : ℕ} (hk : 0<k) (g : DVec k→ℝ≥0∞) (E : Set (DVec k)) (a0 : ℝ≥0∞) (R : ℝ)
    (h : ∀ t∈E, ∃ r : ℝ, 0<r ∧ r≤R ∧
       a0*volume (closedBall t r)≤∫⁻ s in closedBall t r,g s) :
    a0*volume E≤(5:ℝ≥0∞)^k*∫⁻ t,g t := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let r : E→ℝ := fun t=>Classical.choose (h t.val t.property)
  have hr (t : E) : 0<r t ∧ r t≤R ∧
      a0*volume (closedBall (t:DVec k) (r t))≤∫⁻ s in closedBall (t:DVec k) (r t),g s :=
    Classical.choose_spec (h t.val t.property)
  obtain ⟨u,_,hd,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (univ:Set E) (fun t=> (t:DVec k)) r R (fun t _=>(hr t).2.1) 5 (by norm_num)
  have hcount : u.Countable := hd.countable_of_nonempty_interior (by
    intro t ht
    refine ⟨(t:DVec k),?_⟩
    exact interior_mono ball_subset_closedBall (by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self (hr t).1))
  letI : Countable u := hcount.to_subtype
  let B : u→Set (DVec k) := fun t=>closedBall (t.val:DVec k) (r t.val)
  let B5 : u→Set (DVec k) := fun t=>closedBall (t.val:DVec k) (5*r t.val)
  have hE : E⊆⋃ t : u,B5 t := by
    intro t ht
    let a : E := ⟨t,ht⟩
    obtain ⟨b,hb,hsub⟩ := hcov a (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hsub (mem_closedBall_self (hr a).1.le)⟩
  have hm : ∀ t : u, volume (B5 t)=(5:ℝ≥0∞)^k*volume (B t) := by
    intro t
    simp only [B,B5,DVec,EuclideanSpace.volume_closedBall, Fintype.card_fin]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5), mul_pow, mul_assoc]
    norm_num
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro a b hab
    exact hd a.property b.property (fun h=>hab (Subtype.ext h))
  have hA : a0*volume E ≤ a0*∑' t : u, volume (B5 t) :=
    mul_le_mul_right ((measure_mono hE).trans (measure_iUnion_le B5)) a0
  have hB : a0*∑' t : u, volume (B5 t) = (5:ℝ≥0∞)^k*∑' t : u, a0*volume (B t) := by
    simp_rw [hm,ENNReal.tsum_mul_left]
    ac_rfl
  have hC : (∑' t : u, a0*volume (B t)) ≤ ∑' t : u, ∫⁻ s in B t,g s :=
    ENNReal.tsum_le_tsum (fun t=>(hr t.val).2.2)
  have hD : (∑' t : u, ∫⁻ s in B t,g s) = ∫⁻ s in ⋃ t : u,B t,g s := by
    rw [lintegral_iUnion (fun _=>measurableSet_closedBall) hdis]
  have hE' : (∫⁻ s in ⋃ t : u,B t,g s) ≤ ∫⁻ s,g s := by
    conv_rhs => rw [← Measure.restrict_univ (μ:=(volume:Measure (DVec k)))]
    exact lintegral_mono_set (subset_univ _)
  exact hA.trans (hB.le.trans (mul_le_mul_right (hC.trans (hD.le.trans hE')) ((5:ℝ≥0∞)^k)))

lemma euclid_ball_volume_mul {k : ℕ} (hk : 0<k) (x : DVec k) {c r : ℝ} (hc : 0≤c) :
    volume (ball x (c*r))=ENNReal.ofReal c^k*volume (ball (0:DVec k) r) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simp only [DVec,EuclideanSpace.volume_ball,Fintype.card_fin]
  rw [ENNReal.ofReal_mul hc,mul_pow,mul_assoc]

lemma euclid_ball_volume_center {k : ℕ} (hk : 0<k) (x : DVec k) (r : ℝ) :
    volume (ball x r)=volume (ball (0:DVec k) r) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simp only [DVec,EuclideanSpace.volume_ball,Fintype.card_fin]

lemma euclid_closedBall_volume {k : ℕ} (hk : 0<k) (x : DVec k) (r : ℝ) :
    volume (closedBall x r)=volume (ball (0:DVec k) r) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  simp only [DVec,EuclideanSpace.volume_ball,EuclideanSpace.volume_closedBall,Fintype.card_fin]

end
end R411

end

/-! ## R411.ThinWeakTransfer -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

def actualRatThinMaxBounded {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (f : DInput m) (x : DVec m) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤R}, actualThinAverage W q.val f x

lemma actualThinAverage_measurable {k m : ℕ} (W : ActualGrassmannian k m) (r : ℝ)
    {f : DInput m} (hf : Measurable f) : Measurable (actualThinAverage W r f) := by
  unfold actualThinAverage
  have hm : Measurable (Function.uncurry (fun (x : DVec m) (y : DVec k)=> ‖f (x+actualPlaneFrame W y)‖ₑ)) :=
    hf.enorm.comp (measurable_fst.add ((actualPlaneFrame W).continuous.measurable.comp measurable_snd))
  exact measurable_const.mul hm.lintegral_prod_right

lemma actualRatThinMaxBounded_measurable {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ)
    {f : DInput m} (hf : Measurable f) : Measurable (actualRatThinMaxBounded W R f) :=
  Measurable.iSup (fun _=>actualThinAverage_measurable W _ hf)

lemma thinOrbit_lintegral_mass {k m : ℕ} (W : ActualGrassmannian k m) (T : ℝ)
    (g : DVec m→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ t in ball (0:DVec k) T,g (x+actualPlaneFrame W t)) =
      volume (ball (0:DVec k) T)*∫⁻ x,g x := by
  have H : Measurable (Function.uncurry (fun (x : DVec m) (t : DVec k)=>g (x+actualPlaneFrame W t))) :=
    hg.comp (measurable_fst.add ((actualPlaneFrame W).continuous.measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap H.aemeasurable]
  simp_rw [lintegral_add_right_eq_self]
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]

lemma lintegral_ball_translate {k : ℕ} (g : DVec k→ℝ≥0∞) (t : DVec k) (r : ℝ) :
    (∫⁻ s in ball t r,g s)=(∫⁻ u in ball (0:DVec k) r,g (u+t)) := by
  rw [← lintegral_indicator measurableSet_ball,← lintegral_indicator measurableSet_ball]
  have H : (fun u=>(ball t r).indicator g (u+t)) =
      (ball (0:DVec k) r).indicator (fun u=>g (u+t)) := by
    funext u
    have Ht : u+t∈ball t r ↔ u∈ball (0:DVec k) r := by
      simp [mem_ball,dist_eq_norm]
    by_cases h : u∈ball (0:DVec k) r
    · rw [indicator_of_mem h,indicator_of_mem (Ht.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt Ht.mp h)]
  rw [← H,lintegral_add_right_eq_self]

def thinOrbitCut {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (f : DInput m) (x : DVec m) : DVec k→ℝ≥0∞ :=
  (ball (0:DVec k) (2*R)).indicator (fun t=>‖f (x+actualPlaneFrame W t)‖ₑ)

def thinOrbitLevel {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (E : Set (DVec m)) (x : DVec m) : Set (DVec k) :=
  {t : DVec k | t∈ball (0:DVec k) R ∧ x+actualPlaneFrame W t∈E}

lemma thinOrbitLevel_volume {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ)
    {E : Set (DVec m)} (hE : MeasurableSet E) (x : DVec m) :
    volume (thinOrbitLevel W R E x)= ∫⁻ t in ball (0:DVec k) R,E.indicator (fun _=>1) (x+actualPlaneFrame W t) := by
  let A := {t : DVec k | x+actualPlaneFrame W t∈E}
  have hA : MeasurableSet A := hE.preimage (by exact measurable_const.add (actualPlaneFrame W).continuous.measurable)
  have H : (fun t : DVec k=> E.indicator (fun _ : DVec m=> (1:ℝ≥0∞)) (x+actualPlaneFrame W t)) =
      A.indicator (fun _ : DVec k=>1) := by
    funext t
    by_cases ht : t∈A
    · rw [indicator_of_mem (show x+actualPlaneFrame W t∈E from ht),indicator_of_mem ht]
    · change x+actualPlaneFrame W t∉E at ht
      rw [indicator_of_notMem ht,indicator_of_notMem (show t∉A from ht)]
  rw [H,lintegral_indicator hA,lintegral_const,Measure.restrict_restrict hA,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  rw [show thinOrbitLevel W R E x=A∩ball (0:DVec k) R by ext t; simp [thinOrbitLevel,A,and_comm]]

lemma thinOrbitCut_average {k m : ℕ} (W : ActualGrassmannian k m) (R : ℝ) (f : DInput m)
    (x : DVec m) (t : DVec k) (r : ℝ) (ht : t∈ball (0:DVec k) R) (hrR : r≤R) :
    actualThinAverage W r f (x+actualPlaneFrame W t)=
      (volume (ball (0:DVec k) r))⁻¹*∫⁻ s in ball t r,thinOrbitCut W R f x s := by
  unfold actualThinAverage
  rw [lintegral_ball_translate (thinOrbitCut W R f x) t r]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with s hs
  have H : s+t∈ball (0:DVec k) (2*R) := by
    simp only [mem_ball,dist_zero_right] at ht hs ⊢
    exact (norm_add_le s t).trans_lt (by linarith)
  rw [thinOrbitCut,indicator_of_mem H,map_add]
  congr 2
  abel

lemma positiveBall_threshold {k : ℕ} {a r : ℝ} (ha : 0<a) (hr : 0<r) (I : ℝ≥0∞) :
    ENNReal.ofReal a < (volume (ball (0:DVec k) r))⁻¹*I ↔
      ENNReal.ofReal a*volume (ball (0:DVec k) r) < I := by
  rw [mul_comm,← div_eq_mul_inv,ENNReal.lt_div_iff_mul_lt
    (Or.inl (Metric.measure_ball_pos volume (0:DVec k) hr).ne') (Or.inl measure_ball_lt_top.ne)]

lemma thinOrbitLevel_weak {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m) (R : ℝ)
    (f : DInput m) (a : ℝ) (ha : 0<a) (x : DVec m) :
    ENNReal.ofReal a*volume (thinOrbitLevel W R {y | ENNReal.ofReal a<actualRatThinMaxBounded W R f y} x)
      ≤(5:ℝ≥0∞)^k*∫⁻ s,thinOrbitCut W R f x s := by
  apply euclidVitali_mass hk (thinOrbitCut W R f x) _ (ENNReal.ofReal a) R
  intro t ht
  have htI : t∈ball (0:DVec k) R := ht.1
  have hA : ENNReal.ofReal a<actualRatThinMaxBounded W R f (x+actualPlaneFrame W t) := ht.2
  rcases lt_iSup_iff.mp hA with ⟨q,hq⟩
  have hqpos : 0<(q.val:ℝ) := q.property.1
  have hqR : (q.val:ℝ)≤R := q.property.2
  refine ⟨_,hqpos,hqR,?_⟩
  rw [thinOrbitCut_average W R f x t q.val htI hqR] at hq
  rw [euclid_closedBall_volume hk]
  exact ((positiveBall_threshold (k:=k) ha hqpos _).mp hq).le.trans (lintegral_mono_set ball_subset_closedBall)

theorem actualRatThinMaxBounded_weak1 {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m)
    (R : ℝ) (hR : 0<R) {f : DInput m} (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualRatThinMaxBounded W R f x}
      ≤(10:ℝ≥0∞)^k*∫⁻ x,‖f x‖ₑ := by
  let E := {x | ENNReal.ofReal a<actualRatThinMaxBounded W R f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (actualRatThinMaxBounded_measurable W R hf)
  have HF : (∫⁻ x,volume (thinOrbitLevel W R E x))=
      volume (ball (0:DVec k) R)*volume E := by
    simp_rw [thinOrbitLevel_volume W R hE]
    rw [thinOrbit_lintegral_mass W R _ (measurable_const.indicator hE),lintegral_indicator hE,lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  have HC : (∫⁻ x,∫⁻ s,thinOrbitCut W R f x s)=volume (ball (0:DVec k) (2*R))*∫⁻ x,‖f x‖ₑ := by
    simp_rw [thinOrbitCut,lintegral_indicator measurableSet_ball]
    rw [thinOrbit_lintegral_mass W (2*R) _ hf.enorm]
  have H := lintegral_mono (μ:=(volume:Measure (DVec m))) (thinOrbitLevel_weak hk W R f a ha)
  change (∫⁻ x, ENNReal.ofReal a*volume (thinOrbitLevel W R E x))≤
    ∫⁻ x,(5:ℝ≥0∞)^k*∫⁻ s,thinOrbitCut W R f x s at H
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num)),HF,HC,euclid_ball_volume_mul hk (0:DVec k) (by norm_num : (0:ℝ)≤2)] at H
  norm_num at H
  apply (ENNReal.mul_le_mul_iff_right (a:=volume (ball (0:DVec k) R))
    (Metric.measure_ball_pos volume (0:DVec k) hR).ne' measure_ball_lt_top.ne).mp
  calc
    _ = ENNReal.ofReal a*(volume (ball (0:DVec k) R)*volume E) := by dsimp [E]; ac_rfl
    _ ≤ (5:ℝ≥0∞)^k*(2^k*volume (ball (0:DVec k) R)*(∫⁻ x,‖f x‖ₑ)) := H
    _ = _ := by
      rw [show (10:ℝ≥0∞)=5*2 by norm_num,mul_pow]
      ac_rfl

end
end R411

end

/-! ## R411.ThinWeakAll -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

def actualThinAll {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m) (x : DVec m) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0<r}, actualThinAverage W r.val f x

lemma actualThinAll_level_eq_rat_union {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m)
    (a : ℝ) (ha : 0<a) :
    {x | ENNReal.ofReal a<actualThinAll W f x} =
      ⋃ j : ℕ,{x | ENNReal.ofReal a<actualRatThinMaxBounded W ((j:ℝ)+1) f x} := by
  ext x
  constructor
  · intro hx
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualThinAverage W r.val f x at hx
    rcases lt_iSup_iff.mp hx with ⟨r,hr⟩
    have hrpos : 0<r.val := r.property
    let I := ∫⁻ t in ball (0:DVec k) r.val, ‖f (x+actualPlaneFrame W t)‖ₑ
    have hI : ENNReal.ofReal a*volume (ball (0:DVec k) r.val)<I :=
      (positiveBall_threshold (k:=k) ha hrpos I).mp hr
    let G : ℝ→ℝ≥0∞ := fun q=>ENNReal.ofReal a*(ENNReal.ofReal (q^k)*volume (ball (0:DVec k) 1))
    have hG : Continuous G := by
      unfold G
      exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        ((ENNReal.continuous_mul_const (measure_ball_lt_top.ne : volume (ball (0:DVec k) 1)≠⊤)).comp
          (ENNReal.continuous_ofReal.comp (continuous_id.pow k)))
    have hGr : G r.val<I := by
      dsimp [G]
      rw [← actualThin_volume_normalizer hrpos]
      exact hI
    have hN : {q | G q<I}∈nhds r.val :=
      (hG.tendsto r.val).eventually (Iio_mem_nhds hGr)
    rcases Metric.mem_nhds_iff.mp hN with ⟨ε,hε,hεsub⟩
    obtain ⟨q,hqr,hqε⟩ := exists_rat_btwn (show r.val < r.val+ε by linarith)
    have hqpos : 0<(q:ℝ) := hrpos.trans hqr
    have hqm : (q:ℝ)∈ball r.val ε := by
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hqr)]
      linarith
    have hqG : G (q:ℝ)<I := hεsub hqm
    have hqV : ENNReal.ofReal a*volume (ball (0:DVec k) (q:ℝ))<I := by
      rw [actualThin_volume_normalizer hqpos]
      exact hqG
    have hI' : I ≤ ∫⁻ t in ball (0:DVec k) (q:ℝ), ‖f (x+actualPlaneFrame W t)‖ₑ :=
      lintegral_mono_set (ball_subset_ball hqr.le)
    have hq : ENNReal.ofReal a<actualThinAverage W q f x :=
      (positiveBall_threshold (k:=k) ha hqpos _).mpr (hqV.trans_le hI')
    obtain ⟨j,hj⟩ := exists_nat_gt (q:ℝ)
    have hqj : (q:ℝ)≤(j:ℝ)+1 := by linarith
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualThinAverage W q.val f x
    exact lt_iSup_iff.mpr ⟨⟨q,⟨hqpos,hqj⟩⟩,hq⟩
  · intro hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    change ENNReal.ofReal a < ⨆ q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤(j:ℝ)+1},actualThinAverage W q.val f x at hj
    rcases lt_iSup_iff.mp hj with ⟨q,hq⟩
    change ENNReal.ofReal a < ⨆ r : {r : ℝ // 0<r},actualThinAverage W r.val f x
    exact lt_iSup_iff.mpr ⟨⟨q.val,q.property.1⟩,hq⟩

lemma actualRatThinMaxBounded_monotone {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m) (x : DVec m) :
    Monotone (fun R=>actualRatThinMaxBounded W R f x) := by
  intro R S hRS
  apply iSup_le
  intro q
  exact le_iSup (fun q : {q : ℚ // 0 < (q:ℝ) ∧ (q:ℝ)≤S}=>actualThinAverage W q.val f x)
    ⟨q.val,⟨q.property.1,q.property.2.trans hRS⟩⟩

theorem actualThinAll_weak1 {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m)
    {f : DInput m} (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal a*volume {x | ENNReal.ofReal a<actualThinAll W f x} ≤(10:ℝ≥0∞)^k*∫⁻ x,‖f x‖ₑ := by
  let E : ℕ→Set (DVec m) := fun j=>{x | ENNReal.ofReal a<actualRatThinMaxBounded W ((j:ℝ)+1) f x}
  have hm : Monotone E := by
    intro i j hij
    intro x hx
    exact hx.trans_le (actualRatThinMaxBounded_monotone W f x (by exact_mod_cast Nat.add_le_add_right hij 1))
  rw [actualThinAll_level_eq_rat_union W f a ha]
  change ENNReal.ofReal a*volume (⋃ j,E j)≤_
  rw [hm.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro j
  exact actualRatThinMaxBounded_weak1 hk W _ (by positivity) hf a ha

/-- Actual weak upper half of Theorem 1.3 uniformly over every scale set.
Every positive k and all m, arbitrary finite actual Grassmannian input. -/
theorem paper_thin_weak_upper : ∀ k m N : ℕ, 0<k → ∀ V : Finset (ActualGrassmannian k m),
    V.card≤N → ∀ S : Set ℝ, S⊆Ioi 0 → ∀ f : DInput m, Measurable f →
      actualWeakL1 (actualThinMax V S f) ≤
        ENNReal.ofReal ((10:ℝ)^k*N)*actualInputLp 1 f := by
  intro k m N hk V hV S hS f hf
  unfold actualWeakL1
  apply iSup_le
  intro a
  have H : actualThinMax V S f ≤ fun x=>⨆ W : {W // W∈V},actualThinAll W.val f x := by
    intro x
    apply iSup_le
    intro W
    apply iSup_le
    intro r
    exact (le_iSup (fun r : {r : ℝ // 0<r}=>actualThinAverage W.val r.val f x) ⟨r.val,hS r.property⟩).trans
      (le_iSup (fun W : {W // W∈V}=>actualThinAll W.val f x) W)
  have hU := weak_finite_union_bound
    (fun W : {W // W∈V}=>actualThinAll W.val f) a.property
    ((10:ℝ≥0∞)^k*∫⁻ x,‖f x‖ₑ) (fun W=>actualThinAll_weak1 hk W.val hf a.val a.property)
  have hlev : {x | ENNReal.ofReal a.val<actualThinMax V S f x}⊆
      {x | ENNReal.ofReal a.val<⨆ W : {W // W∈V},actualThinAll W.val f x} :=
    fun x hx=>hx.trans_le (H x)
  refine (mul_le_mul_right (measure_mono hlev) _).trans (hU.trans ?_)
  rw [show Fintype.card {W // W∈V}=V.card by simp,nsmul_eq_mul]
  have hcard : (V.card:ℝ≥0∞)≤N := by exact_mod_cast hV
  refine (mul_le_mul_left hcard _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤10)]
  simp [actualInputLp,actualOutputLp]
  ac_rfl

end
end R411

end

/-! ## R411.MikhlinSignLower -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 500000

def actualSign1D (s : ℝ) : ℂ :=
  -Complex.I*(if s<0 then -1 else if 0< s then 1 else 0)

lemma actualSign1D_pos {s : ℝ} (hs : 0<s) : actualSign1D s= -Complex.I := by
  simp [actualSign1D,hs,not_lt_of_ge hs.le]
lemma actualSign1D_neg {s : ℝ} (hs : s<0) : actualSign1D s=Complex.I := by simp [actualSign1D,hs]

lemma iteratedDeriv_constant_succ (j : ℕ) (c : ℂ) (s : ℝ) :
    iteratedDeriv (j+1) (fun _ : ℝ=>c) s=0 := by
  induction j generalizing s with
  | zero => simp [iteratedDeriv_succ]
  | succ j ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv (j+1) (fun _ : ℝ=>c)=fun _=>0 from funext ih]
    simp

lemma actualSign1D_mikhlin (n : ℕ) : ActualMikhlinCondition n 1 actualSign1D := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold actualSign1D
    exact measurable_const.mul (measurable_const.piecewise (measurableSet_lt measurable_id measurable_const)
      (measurable_const.piecewise (measurableSet_lt measurable_const measurable_id) measurable_const))
  · exact contDiffOn_const.congr (fun s hs=>actualSign1D_pos hs)
  · exact contDiffOn_const.congr (fun s hs=>actualSign1D_neg hs)
  · intro j hj s hs
    rcases lt_or_gt_of_ne hs with hs'|hs'
    · have HE : actualSign1D=ᶠ[nhds s] (fun _=>Complex.I) :=
        (show ∀ᶠ t : ℝ in nhds s,t∈Iio 0 from Iio_mem_nhds hs').mono (fun t ht=>actualSign1D_neg ht)
      rw [HE.iteratedDeriv_eq j]
      cases j with
      | zero => simp
      | succ j => rw [iteratedDeriv_constant_succ, norm_zero,mul_zero]; norm_num
    · have HE : actualSign1D=ᶠ[nhds s] (fun _=> -Complex.I) :=
        (show ∀ᶠ t : ℝ in nhds s,t∈Ioi 0 from Ioi_mem_nhds hs').mono (fun t ht=>actualSign1D_pos ht)
      rw [HE.iteratedDeriv_eq j]
      cases j with
      | zero => simp
      | succ j => rw [iteratedDeriv_constant_succ, norm_zero,mul_zero]; norm_num

lemma actualSign1D_symbol_eq {n : ℕ} (v : DVec n) (f : ActualL2 n) :
    actualFourierMultiplier (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) v) f =
      actualFourierMultiplier (actualHilbertSymbol v) f := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) v) f,
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) f] with ξ h1 h2
  rw [h1,h2]
  congr 1
  change (if inner ℝ ξ v=0 then 0 else actualSign1D (inner ℝ ξ v))=actualSign1D (inner ℝ ξ v)
  by_cases h : inner ℝ ξ v=0
  · rw [if_pos h,h]; simp [actualSign1D]
  · rw [if_neg h]

def smoothRadialBump (n : ℕ) (δ : ℝ) (hd : 0<δ) : ContDiffBump (0:DVec n) :=
  ⟨2*δ,3*δ,by positivity,by linarith⟩

def compactSmoothSchwartz {n : ℕ} (f : DInput n) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : 𝓢(DVec n,ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : DVec n→ℝ := fun x=>‖x‖^k*‖iteratedFDeriv ℝ j f x‖
    have hj : (j:WithTop ℕ∞) ≤ (∞:WithTop ℕ∞) := by exact_mod_cast (le_top : (j:ℕ∞)≤⊤)
    have hcont : Continuous (fun x=>iteratedFDeriv ℝ j f x) := hf.continuous_iteratedFDeriv hj
    have hc : Continuous g := (continuous_norm.pow k).mul hcont.norm
    have hcs : HasCompactSupport g := (hfc.iteratedFDeriv (𝕜:=ℝ) j).norm.mul_left
    obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hcs
    refine ⟨C,fun x=>?_⟩
    exact (le_abs_self (g x)).trans (by simpa [Real.norm_eq_abs] using! hC x)

def smoothRadialTest (n : ℕ) (δ : ℝ) (hd : 0<δ) : 𝓢(DVec n,ℂ) :=
  compactSmoothSchwartz (fun x=>(smoothRadialBump n δ hd x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (smoothRadialBump n δ hd).contDiff)
    ((smoothRadialBump n δ hd).hasCompactSupport.comp_left Complex.ofReal_zero)

@[simp] lemma smoothRadialTest_apply (n : ℕ) (δ : ℝ) (hd : 0<δ) (x : DVec n) :
    smoothRadialTest n δ hd x=(smoothRadialBump n δ hd x:ℂ) := rfl

lemma smoothRadial_norm_le_radialTest {n : ℕ} (δ : ℝ) (hd : 0<δ) (x : DVec n) :
    ‖smoothRadialTest n δ hd x‖≤‖radialTest δ x‖ := by
  by_cases hx : x∈ball (0:DVec n) (3*δ)
  · rw [smoothRadialTest_apply,radialTest,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (smoothRadialBump n δ hd).nonneg,norm_one]
    exact (smoothRadialBump n δ hd).le_one
  · have h0 : (smoothRadialBump n δ hd) x=0 :=
      (smoothRadialBump n δ hd).zero_of_le_dist (not_lt.mp hx)
    simp [h0,radialTest,hx]

lemma smoothRadial_inputLp_le {n : ℕ} (δ : ℝ) (hd : 0<δ) :
    ENNReal.ofReal ‖schwartzEmbed n (smoothRadialTest n δ hd)‖≤actualInputLp 2 (radialTest (n:=n) δ) := by
  let F := smoothRadialTest n δ hd
  have H : (∫⁻ x, ‖F x‖ₑ^2)≤∫⁻ x : DVec n, ‖radialTest δ x‖ₑ^2 := by
    apply lintegral_mono
    intro x
    apply pow_le_pow_left
    simp_rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (smoothRadial_norm_le_radialTest δ hd x)
  have HE := actualL2_norm_sq_energy (schwartzEmbed n F)
  rw [lintegral_congr_ae (by
    filter_upwards [F.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
    change ‖F.toLp 2 volume x‖ₑ^2=_
    rw [hx])] at HE
  have HH := ENNReal.rpow_le_rpow (HE.trans_le H) (by norm_num : 0≤(1/2:ℝ))
  rw [ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.rpow_natCast,← ENNReal.rpow_mul] at HH
  norm_num at HH
  simpa [actualInputLp,actualOutputLp,ENNReal.rpow_two] using! HH

lemma smoothRadialHilbert_pointwise {n : ℕ} {δ : ℝ} (hd : 0<δ) (hd1 : δ≤1/32)
    {x v : DVec n} (hx0 : (1/4:ℝ)≤‖x‖) (hx1 : ‖x‖≤1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹•x‖≤δ) :
    ENNReal.ofReal (2*δ/Real.pi)≤‖actualHilbertPV v (smoothRadialTest n δ hd) x‖ₑ := by
  let F := smoothRadialTest n δ hd
  let b := smoothRadialBump n δ hd
  let G : ℝ→ℝ := fun t=>t⁻¹*b (x-t•v)
  have hS := radialFiberSupport_bounded hd hd1 hx0 hx1 hv hnear
  have hin := radialFiberSupport_contains hd (by linarith : 0<‖x‖) hx1 hv hnear
  have hzero (t : ℝ) (ht : t∉radialFiberSupport δ x v) : b (x-t•v)=0 :=
    b.zero_of_le_dist (not_lt.mp ht)
  have hG0 : ∀ t,0≤G t := by
    intro t
    by_cases ht : t∈radialFiberSupport δ x v
    · exact mul_nonneg (inv_nonneg.mpr (by linarith [(hS ht).1])) b.nonneg
    · simp [G,hzero t ht]
  have hG : Integrable G := by
    apply (radialFiberRealIntegrand_integrable hS).mono'
      (measurable_id.inv.mul ((b.contDiff (n:=⊤)).continuous.measurable.comp (by fun_prop))).aestronglyMeasurable
    filter_upwards with t
    change ‖G t‖≤radialFiberRealIntegrand δ x v t
    rw [Real.norm_eq_abs,abs_of_nonneg (hG0 t)]
    by_cases ht : t∈radialFiberSupport δ x v
    · rw [radialFiberRealIntegrand,indicator_of_mem ht]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (by linarith [(hS ht).1])) b.le_one
    · simp [G,hzero t ht,radialFiberRealIntegrand,ht]
  let J := Icc (‖x‖-δ) (‖x‖+δ)
  have hJ : Integrable (J.indicator (fun _=>1:ℝ→ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [J,Real.volume_Icc]))
  have hL : 2*δ≤∫ t,G t := by
    have H := integral_mono hJ hG (show J.indicator (fun _=>1:ℝ→ℝ)≤G from by
      intro t
      by_cases ht : t∈J
      · have ht' : |t-‖x‖|≤δ := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
        have Hdist := radial_lower_dist_le (by linarith : 0<‖x‖) hx1 hnear ht' hv
        have hb1 : b (x-t•v)=1 := b.one_of_mem_closedBall (by
          change ‖x-t•v-0‖≤2*δ
          simp only [sub_zero]; linarith)
        rw [indicator_of_mem ht]
        unfold G
        rw [hb1,mul_one]
        exact (one_le_inv₀ (by linarith [(hS (hin ht)).1])).mpr (hS (hin ht)).2
      · rw [indicator_of_notMem ht]
        exact hG0 t)
    rw [integral_indicator measurableSet_Icc,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul,mul_one] at H
    linarith
  have hPV : actualHilbertPV v F x = ((Real.pi⁻¹*(∫ t,G t):ℝ):ℂ) := by
    have hva : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
    rw [schwartz_actualHilbertPV_eq v hva F x,schwartzHilbertValue]
    have HG : (∫ t in Ioi (0:ℝ),oddLineQuotient v F x t)=∫ t,(G t:ℂ) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : 0<t
      · have htneg : -t∉radialFiberSupport δ x v := by
          intro ht'; linarith [(hS ht').1]
        have Hzero : b (x+t•v)=0 := by simpa [neg_smul] using! hzero (-t) htneg
        rw [indicator_of_mem (show t∈Ioi (0:ℝ) from ht),oddLineQuotient]
        change (t:ℂ)⁻¹*(↑(b (x-t•v))-↑(b (x+t•v)))=↑(t⁻¹*b (x-t•v))
        simp [Hzero]
      · have htno : t∉radialFiberSupport δ x v := fun ht'=>by linarith [(hS ht').1]
        rw [indicator_of_notMem (show t∉Ioi (0:ℝ) from ht)]
        simp [G,hzero t htno]
    rw [HG,integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_inv]
  change ENNReal.ofReal (2*δ/Real.pi)≤‖actualHilbertPV v F x‖ₑ
  rw [hPV,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg hG0))]
  exact ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv,mul_comm (2*δ)]; gcongr)

lemma smoothRadial_embed_nonzero {n : ℕ} (δ : ℝ) (hd : 0<δ) :
    schwartzEmbed n (smoothRadialTest n δ hd)≠0 := by
  intro h
  have hz : schwartzEmbed n (smoothRadialTest n δ hd) = schwartzEmbed n 0 := by rw [map_zero]; exact h
  have hf : smoothRadialTest n δ hd=0 := (SchwartzMap.injective_toLp (p := 2) (by norm_num) volume) (by exact hz)
  have h1 := congrFun (congrArg DFunLike.coe hf) (0:DVec n)
  change (smoothRadialBump n δ hd (0:DVec n):ℂ)=0 at h1
  rw [(smoothRadialBump n δ hd).one_of_mem_closedBall (mem_closedBall_self (by
    change 0≤2*δ; positivity)),Complex.ofReal_one] at h1
  exact one_ne_zero h1

end
end R411

end

/-! ## R411.MikhlinFullLower -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 500000

lemma smoothRadialNet_pointwise {n : ℕ} {δ : ℝ} (hd : 0<δ) (hd1 : δ≤1/32)
    {V : Finset (DVec n)} (hV : sphereSeparated δ V)
    (hcover : ∀ x : DVec n,‖x‖=1→∃ v∈V,dist x v<δ)
    {x : DVec n} (hx : x∈radialAnnulus n) :
    ENNReal.ofReal (radialAmplitude*δ)≤actualFiniteMax .Hilbert V (smoothRadialTest n δ hd) x := by
  have hx1 : ‖x‖≤1/2 := le_of_lt (by simpa [radialAnnulus,Metric.mem_ball,dist_zero_right] using! hx.1)
  have hx0 : (1/4:ℝ)≤‖x‖ := le_of_not_gt (by simpa [Metric.mem_ball,dist_zero_right] using! hx.2)
  have hxpos : 0<‖x‖ := by linarith
  have hn : ‖‖x‖⁻¹•x‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (ne_of_gt hxpos)]
  obtain ⟨v,hv,hnear⟩ := hcover _ hn
  have hnear' : ‖v-‖x‖⁻¹•x‖≤δ := by rw [← norm_sub_rev,← dist_eq_norm]; exact hnear.le
  have H := smoothRadialHilbert_pointwise hd hd1 hx0 hx1 (hV.1 v hv) hnear'
  have HL : ENNReal.ofReal (radialAmplitude*δ)≤ENNReal.ofReal (2*δ/Real.pi) := by
    apply ENNReal.ofReal_le_ofReal
    unfold radialAmplitude
    exact (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) hd.le).trans_eq (by ring)
  exact (HL.trans H).trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator .Hilbert w.val (smoothRadialTest n δ hd) x) ⟨v,hv⟩)

lemma finite_labels_cover {n N : ℕ} (V : Finset (DVec n)) (hV : AdmissibleDirections V N) (hne : V.Nonempty) :
    ∃ v : Fin N→DVec n, (∀ i,v i≠0) ∧ ∀ w∈V,∃ i,v i=w := by
  obtain ⟨w0,hw0⟩ := hne
  let e := V.equivFin
  let v : Fin N→DVec n := fun i=>if h : i.val<V.card then (e.symm ⟨i.val,h⟩).val else w0
  refine ⟨v,?_,?_⟩
  · intro i
    unfold v
    split_ifs with h
    · exact hV.2 _ (e.symm ⟨i.val,h⟩).property
    · exact hV.2 _ hw0
  · intro w hw
    let j := e ⟨w,hw⟩
    refine ⟨j.castLE hV.1,?_⟩
    unfold v
    rw [dif_pos (show (j.castLE hV.1).val<V.card from j.isLt)]
    change (e.symm j).val=w
    simp [j]

lemma actualSign_finite_receiver {n N : ℕ} (V : Finset (DVec n)) (hV : AdmissibleDirections V N)
    (v : Fin N→DVec n) (hc : ∀ w∈V,∃ i,v i=w) (f : 𝓢(DVec n,ℂ)) :
    actualOutputLp 2 (actualFiniteMax .Hilbert V f) ≤
      actualOutputLp 2 (fun x=>⨆ i : Fin N, ‖actualFourierMultiplier
        (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) (v i)) (schwartzEmbed n f) x‖ₑ) := by
  have HE : ∀ᵐ x : DVec n ∂volume, ∀ w : {w // w∈V},
      actualHilbertPV w.val f x = actualFourierMultiplier (actualHilbertSymbol w.val) (schwartzEmbed n f) x :=
    ae_all_iff.mpr (fun w=>actualHilbertPV_eq_sign_multiplier_schwartz w.val (hV.2 w.val w.property) f)
  have H : ∀ᵐ x : DVec n ∂volume, actualFiniteMax .Hilbert V f x ≤
      ⨆ i : Fin N, ‖actualFourierMultiplier (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) (v i))
        (schwartzEmbed n f) x‖ₑ := by
    filter_upwards [HE] with x hx
    apply iSup_le
    intro w
    rcases hc w.val w.property with ⟨i,hi⟩
    change ‖actualHilbertPV w.val f x‖ₑ≤_
    rw [hx w,← hi,← actualSign1D_symbol_eq]
    exact le_iSup (fun i : Fin N=>‖actualFourierMultiplier
      (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) (v i)) (schwartzEmbed n f) x‖ₑ) i
  unfold actualOutputLp
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono_ae
  filter_upwards [H] with x hx
  exact ENNReal.rpow_le_rpow hx (by norm_num)

lemma smoothRadial_large_lower {n N : ℕ} (hn : 3≤n) (hN : 1≤N) (hbig : netThreshold n≤N) :
    ∃ V : Finset (DVec n), AdmissibleDirections V N ∧ V.Nonempty ∧
    ∃ f : 𝓢(DVec n,ℂ), schwartzEmbed n f≠0 ∧
      ENNReal.ofReal (largeStrongConst n 2*(N:ℝ)^(lineExponent n 2))*ENNReal.ofReal ‖schwartzEmbed n f‖≤
        actualOutputLp 2 (actualFiniteMax .Hilbert V f) := by
  let δ := netDelta n N
  have hd : 0<δ := netDelta_pos (by omega) hN
  have hd1 : δ≤1/32 := netDelta_small (by omega) hN hbig
  obtain ⟨V,hV,hcard,hcover⟩ := exists_sphere_net (show 1≤n by omega) hd (by linarith : δ≤1)
  have hc : V.card≤N := by
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    change (V.card:ℝ)*netDelta n N^(n-1)≤(n:ℝ)*4^n at hcard
    rw [netDelta_pow (by omega : 2≤n) hN] at hcard
    have H := mul_le_mul_of_nonneg_right hcard hN0.le
    rw [mul_assoc,div_mul_cancel₀ _ (ne_of_gt hN0)] at H
    have Hreal : (V.card:ℝ)≤(N:ℝ) := (mul_le_mul_iff_left₀ (netConst_pos (show 1≤n by omega))).mp (by simpa [netConst,mul_comm] using! H)
    exact_mod_cast Hreal
  have hne : V.Nonempty := by
    let u : DVec n := EuclideanSpace.single ⟨0,by omega⟩ 1
    have hu : ‖u‖=1 := by unfold u; rw [PiLp.norm_single,norm_one]
    obtain ⟨v,hv,_⟩ := hcover u hu
    exact ⟨v,hv⟩
  refine ⟨V,⟨hc,fun v hv=>norm_ne_zero_iff.mp (by rw [hV.1 v hv]; norm_num)⟩,hne,
    smoothRadialTest n δ hd,smoothRadial_embed_nonzero δ hd,?_⟩
  have H := actualOutput_level_strong (show 0<(2:ℝ) by norm_num) (mul_pos radialAmplitude_pos hd)
    (radialAnnulus_measurable n) (fun x hx=> smoothRadialNet_pointwise hd hd1 hV hcover hx)
  rw [volume_radialAnnulus,ENNReal.ofReal_rpow_of_nonneg (radialAnnulusVol_pos (by omega)).le (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg radialAmplitude_pos.le hd.le)] at H
  refine (mul_le_mul_right (smoothRadial_inputLp_le δ hd) _).trans ?_
  rw [radialTest_inputLp hd (by norm_num : 0<(2:ℝ)),← ENNReal.ofReal_mul
    (mul_nonneg (largeStrongConst_pos (by omega : 2≤n) 2).le (Real.rpow_nonneg (by positivity) _))]
  rw [largeStrong_product (by omega : 2≤n) hN (by norm_num : 0<(2:ℝ))]
  exact H

lemma smoothRadial_small_lower {n N : ℕ} (hn : 3≤n) (hN : 1≤N) (hsmall : ¬netThreshold n≤N) :
    ∃ V : Finset (DVec n), AdmissibleDirections V N ∧ V.Nonempty ∧
    ∃ f : 𝓢(DVec n,ℂ), schwartzEmbed n f≠0 ∧
      ENNReal.ofReal ((smallStrongConst n 2/(netThreshold n)^(lineExponent n 2))*(N:ℝ)^(lineExponent n 2))*
        ENNReal.ofReal ‖schwartzEmbed n f‖≤actualOutputLp 2 (actualFiniteMax .Hilbert V f) := by
  let v : DVec n := EuclideanSpace.single ⟨0,by omega⟩ 1
  have hv : ‖v‖=1 := by unfold v; rw [PiLp.norm_single,norm_one]
  let V : Finset (DVec n) := {v}
  have hV : AdmissibleDirections V N := by
    refine ⟨by simpa [V] using! hN,?_⟩
    intro w hw
    obtain rfl : w=v := by simpa [V] using! hw
    exact norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  let δ : ℝ := 1/32
  have hd : 0<δ := by norm_num [δ]
  let f := smoothRadialTest n δ hd
  let S := Metric.ball ((3/8:ℝ)•v) (1/1024)
  have hpoint : ∀ x∈S, ENNReal.ofReal (radialAmplitude/32)≤actualFiniteMax .Hilbert V f x := by
    intro x hx
    obtain ⟨hx0,hx1,hnear⟩ := smallBall_near hv hx
    have H := smoothRadialHilbert_pointwise hd (show δ≤1/32 by rfl) hx0 hx1 hv hnear
    have HL : ENNReal.ofReal (radialAmplitude/32)≤ENNReal.ofReal (2*δ/Real.pi) := by
      apply ENNReal.ofReal_le_ofReal
      unfold radialAmplitude δ
      exact (div_le_div_of_nonneg_right (min_le_right (1:ℝ) (2/Real.pi)) (by norm_num : (0:ℝ)≤32)).trans_eq (by ring)
    exact (HL.trans H).trans (le_iSup (fun w : {w // w∈V}=>actualSingleOperator .Hilbert w.val f x) ⟨v,by simp [V]⟩)
  refine ⟨V,hV,by simp [V],f,smoothRadial_embed_nonzero δ hd,?_⟩
  have H := actualOutput_level_strong (show 0<(2:ℝ) by norm_num) (div_pos radialAmplitude_pos (by norm_num))
    Metric.isOpen_ball.measurableSet hpoint
  rw [smallBall_volume,ENNReal.ofReal_rpow_of_nonneg (smallBallVol_pos n).le (by positivity),
    ← ENNReal.ofReal_mul (div_nonneg radialAmplitude_pos.le (by norm_num))] at H
  have HN : (N:ℝ)^(lineExponent n 2)≤(netThreshold n)^(lineExponent n 2) :=
    Real.rpow_le_rpow (by positivity) (lt_of_not_ge hsmall).le (lineExponent_nonneg hn (by norm_num) (by norm_num))
  have Hc : smallStrongConst n 2/(netThreshold n)^(lineExponent n 2)*(N:ℝ)^(lineExponent n 2)≤ smallStrongConst n 2 :=
    (mul_le_mul_of_nonneg_left HN (div_nonneg (smallStrongConst_pos n 2).le
      (Real.rpow_nonneg (netThreshold_pos (by omega)).le _))).trans_eq
      (div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _)))
  apply (mul_le_mul_left (ENNReal.ofReal_le_ofReal Hc) _).trans
  refine (mul_le_mul_right (smoothRadial_inputLp_le δ hd) _).trans ?_
  rw [radialTest_inputLp hd (by norm_num : 0<(2:ℝ)),← ENNReal.ofReal_mul (smallStrongConst_pos n 2).le]
  apply (ENNReal.ofReal_le_ofReal ?_).trans H
  unfold smallStrongConst δ
  rw [show (3:ℝ)*(1/32)=3/32 by ring,div_mul_cancel₀ _
    (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (unitBallVol_pos n) _)))]

/-- Full sharpness half of paper Theorem 1.2 for its actual scalar symbol class,
all n≥3, all N≥1, genuine L² input and all N labels; sign normalized A=1. -/
theorem paper_mikhlin_lower : PaperMikhlinLower := by
  intro n hn
  let c := min (largeStrongConst n 2) (smallStrongConst n 2/(netThreshold n)^(lineExponent n 2))
  have hc : 0<c := lt_min (largeStrongConst_pos (by omega) _) (div_pos (smallStrongConst_pos n _) (Real.rpow_pos_of_pos (netThreshold_pos (by omega)) _))
  refine ⟨c,hc,?_⟩
  intro N hN
  have H : ∃ V : Finset (DVec n), AdmissibleDirections V N ∧ V.Nonempty ∧
      ∃ f : 𝓢(DVec n,ℂ), schwartzEmbed n f≠0 ∧
        ENNReal.ofReal (c*(N:ℝ)^(lineExponent n 2))*ENNReal.ofReal ‖schwartzEmbed n f‖≤
          actualOutputLp 2 (actualFiniteMax .Hilbert V f) := by
    by_cases hbig : netThreshold n≤N
    · obtain ⟨V,hV,hne,f,hfz,hf⟩ := smoothRadial_large_lower hn hN hbig
      exact ⟨V,hV,hne,f,hfz,(mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _))) _).trans hf⟩
    · obtain ⟨V,hV,hne,f,hfz,hf⟩ := smoothRadial_small_lower hn hN hbig
      exact ⟨V,hV,hne,f,hfz,(mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by positivity) _))) _).trans hf⟩
  obtain ⟨V,hV,hne,f,hfz,hf⟩ := H
  obtain ⟨v,hv,hvc⟩ := finite_labels_cover V hV hne
  refine ⟨v,fun _=>actualSign1D,fun _=>actualSign1D_mikhlin n,hv,schwartzEmbed n f,hfz,?_⟩
  have Hexp : ((n:ℝ)-2)/(2*((n:ℝ)-1))=lineExponent n 2 := by
    unfold lineExponent
    have hn' : (3:ℝ)≤n := by exact_mod_cast hn
    field_simp [show (n:ℝ)-1≠0 by linarith]
  rw [Hexp]
  exact hf.trans (actualSign_finite_receiver V hV v hvc f)

end
end R411

end

/-! ## R411.ThinPlaneFrames -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def eucCoords {n : ℕ} (z : Fin n→ℝ) : DVec n := (EuclideanSpace.equiv (Fin n) ℝ).symm z

@[simp] lemma eucCoords_apply {n : ℕ} (z : Fin n→ℝ) (i : Fin n) : eucCoords z i=z i := rfl

def eucPre {a b : ℕ} (x : DVec (a+b)) : DVec a := eucCoords (fun i=>x (Fin.castAdd b i))
def eucPost {a b : ℕ} (x : DVec (a+b)) : DVec b := eucCoords (fun i=>x (Fin.natAdd a i))
def eucMerge {a b : ℕ} (u : DVec a) (w : DVec b) : DVec (a+b) :=
  eucCoords (Fin.addCases (fun i=>u i) (fun i=>w i))

@[simp] lemma eucPre_apply {a b : ℕ} (x : DVec (a+b)) (i : Fin a) :
    eucPre x i=x (Fin.castAdd b i) := rfl
@[simp] lemma eucPost_apply {a b : ℕ} (x : DVec (a+b)) (i : Fin b) :
    eucPost x i=x (Fin.natAdd a i) := rfl
@[simp] lemma eucMerge_left {a b : ℕ} (u : DVec a) (w : DVec b) (i : Fin a) :
    eucMerge u w (Fin.castAdd b i)=u i := by simp [eucMerge]
@[simp] lemma eucMerge_right {a b : ℕ} (u : DVec a) (w : DVec b) (i : Fin b) :
    eucMerge u w (Fin.natAdd a i)=w i := by simp [eucMerge]

lemma eucNorm_sq_sum {n : ℕ} (u : DVec n) : ‖u‖^2=∑ i, (u i)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  congr 1
  funext i
  rw [Real.norm_eq_abs,sq_abs]

lemma eucNorm_sq_split {a b : ℕ} (x : DVec (a+b)) :
    ‖x‖^2=‖eucPre x‖^2+‖eucPost x‖^2 := by
  simp_rw [eucNorm_sq_sum,eucPre_apply,eucPost_apply]
  exact Fin.sum_univ_add _

lemma eucMerge_norm_sq {a b : ℕ} (u : DVec a) (w : DVec b) :
    ‖eucMerge u w‖^2=‖u‖^2+‖w‖^2 := by
  rw [eucNorm_sq_split]
  congr 1 <;> rw [eucNorm_sq_sum,eucNorm_sq_sum] <;> simp

def eucLineFrameFun {a b : ℕ} (v : DVec a) (y : DVec (1+b)) : DVec (a+b) :=
  eucMerge ((y (Fin.castAdd b ⟨0,by omega⟩)) • v) (eucPost y)

def eucLineFrame {a b : ℕ} (v : DVec a) (hv : ‖v‖=1) : DVec (1+b)→ₗᵢ[ℝ] DVec (a+b) where
  toFun := eucLineFrameFun v
  map_add' x y := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [eucLineFrameFun,add_mul]
    | right i => simp [eucLineFrameFun]
  map_smul' c y := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [eucLineFrameFun,mul_assoc]
    | right i => simp [eucLineFrameFun]
  norm_map' y := by
    change ‖eucLineFrameFun v y‖=‖y‖
    have Hsq : ‖eucLineFrameFun v y‖^2=‖y‖^2 := by
      rw [eucLineFrameFun,eucMerge_norm_sq,eucNorm_sq_split y,norm_smul,hv,mul_one]
      have H : ‖(eucPre (a:=1) (b:=b) y)‖^2=(y (Fin.castAdd b ⟨0,by omega⟩))^2 := by
        rw [eucNorm_sq_sum,Fin.sum_univ_one,eucPre_apply] <;> rfl
      rw [H,Real.norm_eq_abs,sq_abs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp Hsq with H|H
    · exact H
    · linarith [norm_nonneg (eucLineFrameFun v y),norm_nonneg y]

@[simp] lemma eucLineFrame_apply {a b : ℕ} (v : DVec a) (hv : ‖v‖=1) (y : DVec (1+b)) :
    eucLineFrame (b:=b) v hv y=eucLineFrameFun v y := rfl

def actualLinePlusPlane {a b : ℕ} (v : DVec a) (hv : ‖v‖=1) : ActualGrassmannian (1+b) (a+b) :=
  ⟨LinearMap.range (eucLineFrame (b:=b) v hv).toLinearMap,by
    have H := LinearMap.finrank_range_add_finrank_ker (eucLineFrame (b:=b) v hv).toLinearMap
    have Hker : LinearMap.ker (eucLineFrame (b:=b) v hv).toLinearMap=⊥ := LinearMap.ker_eq_bot.mpr (eucLineFrame (b:=b) v hv).injective
    rw [Hker,finrank_bot,add_zero,finrank_euclideanSpace_fin] at H
    exact H⟩

def lineFrameIso {k m : ℕ} (L : DVec k→ₗᵢ[ℝ] DVec m) : DVec k ≃ₗᵢ[ℝ] LinearMap.range L.toLinearMap :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap:=L.toLinearMap.codRestrict (LinearMap.range L.toLinearMap) (fun x=>⟨x,rfl⟩)
      norm_map' := L.norm_map }
    (by intro x; obtain ⟨y,hy⟩:=x.property; exact ⟨y,Subtype.ext hy⟩)

lemma actualThinAverage_eq_isometric_frame {k m : ℕ} (W : ActualGrassmannian k m)
    (L : DVec k→ₗᵢ[ℝ] DVec m) (hL : LinearMap.range L.toLinearMap=W.val)
    (r : ℝ) {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinAverage W r f x= (volume (ball (0:DVec k) r))⁻¹*
      ∫⁻ y in ball (0:DVec k) r,‖f (x+L y)‖ₑ := by
  let E : DVec k ≃ₗᵢ[ℝ] W.val :=
    LinearIsometryEquiv.ofSurjective
      {toLinearMap:=L.toLinearMap.codRestrict W.val (fun y=>hL ▸ ⟨y,rfl⟩)
       norm_map':=L.norm_map}
      (by
        intro z
        have hz : (z:DVec m)∈LinearMap.range L.toLinearMap := hL.symm ▸ z.property
        obtain ⟨y,hy⟩:=hz
        exact ⟨y,Subtype.ext hy⟩)
  let E0 : DVec k ≃ₗᵢ[ℝ] W.val :=
    ((stdOrthonormalBasis ℝ W.val).reindex (finCongr W.property)).repr.symm
  let U : DVec k ≃ₗᵢ[ℝ] DVec k := E.trans E0.symm
  have hU : ∀ y,actualPlaneFrame W (U y)=L y := by
    intro y
    change ((E0 (E0.symm (E y)):W.val):DVec m)=L y
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hpre : U ⁻¹' ball (0:DVec k) r=ball (0:DVec k) r := by
    ext y
    simp [mem_ball,dist_zero_right,U.norm_map]
  have hm : MeasurePreserving U (volume.restrict (ball (0:DVec k) r)) (volume.restrict (ball (0:DVec k) r)) := by
    have H := U.measurePreserving.restrict_preimage (s:=ball (0:DVec k) r) measurableSet_ball
    simpa only [hpre] using! H
  have H := hm.lintegral_comp (f:=fun y=>‖f (x+actualPlaneFrame W y)‖ₑ)
    (hf.enorm.comp (measurable_const.add (actualPlaneFrame W).continuous.measurable))
  simp_rw [hU] at H
  unfold actualThinAverage
  rw [H]

def eucBox {n : ℕ} (l u : Fin n→ℝ) : Set (DVec n) :=
  {x | ∀ i, x i∈Icc (l i) (u i)}

lemma eucBox_measurable {n : ℕ} (l u : Fin n→ℝ) : MeasurableSet (eucBox l u) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have H : e ⁻¹' (Set.univ.pi (fun i=>Icc (l i) (u i)))=eucBox l u := by
    ext x
    rw [mem_preimage,mem_univ_pi]
    rfl
  have hm : MeasurableSet (Set.univ.pi (fun i=>Icc (l i) (u i))) :=
    (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _=>measurableSet_Icc))
  rw [← H]
  exact hm.preimage e.measurable

lemma eucBox_volume {n : ℕ} (l u : Fin n→ℝ) :
    volume (eucBox l u)=∏ i, ENNReal.ofReal (u i-l i) := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have H : e ⁻¹' (Set.univ.pi (fun i=>Icc (l i) (u i)))=eucBox l u := by
    ext x
    rw [mem_preimage,mem_univ_pi]
    rfl
  have hm : MeasurableSet (Set.univ.pi (fun i=>Icc (l i) (u i))) :=
    (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _=>measurableSet_Icc))
  have hE := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage hm.nullMeasurableSet
  change volume (e ⁻¹' (Set.univ.pi (fun i=>Icc (l i) (u i))))=volume (Set.univ.pi (fun i=>Icc (l i) (u i))) at hE
  rw [H] at hE
  rw [hE]
  change Measure.pi (fun _ : Fin n=> (volume:Measure ℝ)) _=_
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc]

end
end R411

end
