module

public import R411.FacetRadialCutoff

/-! ## R411.FacetBallMax -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma actualThinAll_eq_ratSup {k m : ℕ} (W : ActualGrassmannian k m) (f : DInput m) (x : DVec m) :
    actualThinAll W f x=⨆ j : ℕ,actualRatThinMaxBounded W ((j:ℝ)+1) f x := by
  apply le_antisymm
  · by_contra! H
    obtain ⟨a,ha,hA,hB⟩ := ENNReal.lt_iff_exists_real_btwn.mp H
    have ha' : 0<a := ENNReal.ofReal_pos.mp ((zero_le).trans_lt hA)
    have hx : x ∈ {x | ENNReal.ofReal a<actualThinAll W f x} := hB
    rw [actualThinAll_level_eq_rat_union W f a ha'] at hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    exact not_lt_of_ge ((le_iSup (fun j : ℕ=>actualRatThinMaxBounded W ((j:ℝ)+1) f x) j).trans hA.le) hj
  · apply iSup_le
    intro j
    apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ // 0<r}=>actualThinAverage W r.val f x) ⟨q.val,q.property.1⟩

lemma actualThinAll_measurable {k m : ℕ} (W : ActualGrassmannian k m) {f : DInput m} (hf : Measurable f) :
    Measurable (actualThinAll W f) := by
  rw [show actualThinAll W f=fun x=>⨆ j : ℕ,actualRatThinMaxBounded W ((j:ℝ)+1) f x from funext (actualThinAll_eq_ratSup W f)]
  exact Measurable.iSup (fun j=>actualRatThinMaxBounded_measurable W _ hf)

lemma actualThinAll_high_bound {k m : ℕ} (W : ActualGrassmannian k m) {f : DInput m}
    (hf : Measurable f) {a : ℝ} (ha : 0<a) (x : DVec m) :
    actualThinAll W f x≤actualThinAll W (lineHigh f a) x+ENNReal.ofReal (a/2) := by
  apply iSup_le
  intro r
  have hr : 0<r.val := r.property
  let B := ball (0:DVec k) r.val
  have hb0 : volume B≠0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hbt : volume B≠⊤ := measure_ball_lt_top.ne
  have H := lintegral_mono (μ:=(volume:Measure (DVec k)).restrict B)
    (fun t=>lineHigh_point_bound f ha (x+actualPlaneFrame W t))
  have HM : Measurable (fun t : DVec k=>‖lineHigh f a (x+actualPlaneFrame W t)‖ₑ) :=
    (lineHigh_measurable hf a).enorm.comp (measurable_const.add (actualPlaneFrame W).continuous.measurable)
  rw [lintegral_add_left HM,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  change (volume B)⁻¹*(∫⁻ t in B,‖f (x+actualPlaneFrame W t)‖ₑ)≤_
  refine (mul_le_mul_right H _).trans ?_
  rw [mul_add,mul_left_comm _ (ENNReal.ofReal (a/2)),ENNReal.inv_mul_cancel hb0 hbt,mul_one]
  exact add_le_add_left (le_iSup (fun r : {r : ℝ //0<r}=>actualThinAverage W r.val (lineHigh f a) x) r) _

lemma actualThinAll_level_high_subset {k m : ℕ} (W : ActualGrassmannian k m) {f : DInput m}
    (hf : Measurable f) {a : ℝ} (ha : 0<a) :
    {x | ENNReal.ofReal a<actualThinAll W f x}⊆{x | ENNReal.ofReal (a/2)<actualThinAll W (lineHigh f a) x} := by
  intro x hx
  change ENNReal.ofReal (a/2)<actualThinAll W (lineHigh f a) x
  by_contra! H
  have HH := (actualThinAll_high_bound W hf ha x).trans (add_le_add_left H _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show a/2+a/2=a by ring] at HH
  exact not_lt_of_ge HH hx

lemma actualThinAll_square_distribution_bound {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m) {f : DInput m}
    (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal (2*a)*volume {x | ENNReal.ofReal a<actualThinAll W f x}≤
      (4*(10:ℝ≥0∞)^k)*(∫⁻ x,‖lineHigh f a x‖ₑ) := by
  have H := actualThinAll_weak1 hk W (lineHigh_measurable hf a) (a/2) (by positivity)
  have H' := mul_le_mul_right ((mul_le_mul_right (measure_mono (actualThinAll_level_high_subset W hf ha)) _).trans H) 4
  rw [← mul_assoc,← mul_assoc,
    show (4:ℝ≥0∞)*ENNReal.ofReal (a/2)=ENNReal.ofReal (2*a) by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      congr 1; ring] at H'
  exact H'

theorem actualThinAll_square_bound {k m : ℕ} (hk : 0<k) (W : ActualGrassmannian k m)
    {f : DInput m} (hf : Measurable f) :
    (∫⁻ x,(actualThinAll W f x)^2)≤(8*(10:ℝ≥0∞)^k)*(∫⁻ x,‖f x‖ₑ^2) := by
  rw [ennreal_square_layer (actualThinAll W f) (actualThinAll_measurable W hf)]
  calc
    _ ≤ ∫⁻ a in Ioi (0:ℝ), (4*(10:ℝ≥0∞)^k)*(∫⁻ x,‖lineHigh f a x‖ₑ) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with a ha
      exact actualThinAll_square_distribution_bound hk W hf a ha
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness),lineHigh_orbit_mass hf,← mul_assoc]
      congr 1
      ring

def facetWholeSpace (n : ℕ) : ActualGrassmannian n n := ⟨⊤,by simp [DVec]⟩

def facetBallMax {n : ℕ} (f : DInput n) := actualThinAll (facetWholeSpace n) f

lemma facetBallAverage_eq {n : ℕ} (r : ℝ) (f : DInput n) (hf : Measurable f) (x : DVec n) :
    actualThinAverage (facetWholeSpace n) r f x =
      (volume (ball (0:DVec n) r))⁻¹*(∫⁻ y in ball (0:DVec n) r,‖f (x-y)‖ₑ) := by
  let L : DVec n→ₗᵢ[ℝ] DVec n := (LinearIsometryEquiv.neg ℝ (E:=DVec n)).toLinearIsometry
  rw [actualThinAverage_eq_isometric_frame (facetWholeSpace n) L]
  · simp [L,sub_eq_add_neg]
  · ext x
    simp [L,facetWholeSpace]
    exact ⟨-x,neg_neg x⟩
  · exact hf

lemma facetBall_mass_le_max {n : ℕ} {r : ℝ} (hr : 0<r) (f : DInput n) (hf : Measurable f) (x : DVec n) :
    (∫⁻ y in ball (0:DVec n) r,‖f (x-y)‖ₑ)≤volume (ball (0:DVec n) r)*facetBallMax f x := by
  have H := le_iSup (fun s : {s : ℝ //0<s}=>actualThinAverage (facetWholeSpace n) s.val f x) ⟨r,hr⟩
  change actualThinAverage (facetWholeSpace n) r f x≤facetBallMax f x at H
  rw [facetBallAverage_eq r f hf x] at H
  have HH := mul_le_mul_right H (volume (ball (0:DVec n) r))
  rwa [← mul_assoc,ENNReal.mul_inv_cancel (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne,one_mul] at HH

end
end R411

end

/-! ## R411.FacetAmbientConvolution -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def facetAmbientConv {n : ℕ} (k : DVec n→ℂ) (f : DInput n) (x : DVec n) : ℂ :=
  ∫ t, k t * f (x-t)

lemma facetAmbientConv_prod_integrable {n : ℕ}     {k : DVec n→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (fun z : DVec n×DVec n=>k z.1*f (z.2-z.1))
      ((volume:Measure (DVec n)).prod volume) := by
  apply (integrable_prod_iff (by exact (show Measurable (fun z : DVec n×DVec n=>k z.1*f (z.2-z.1)) by
    exact (hkM.comp measurable_fst).mul (f.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable)).2
  constructor
  · filter_upwards with t
    have H0 : Integrable (translateSchwartz (-(t)) f : DVec n→ℂ) volume := (translateSchwartz (-(t)) f).integrable
    have H := H0.const_mul (k t)
    simpa only [translateSchwartz_apply,sub_eq_add_neg] using! H
  · have H : (fun t : DVec n=>∫ x : DVec n, ‖k t*f (x-t)‖) =
      fun t=>‖k t‖*(∫ x : DVec n, ‖f x‖) := by
      funext t
      simp_rw [norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x : DVec n=>‖f x‖) (t)]
    rw [H]
    exact hk.norm.mul_const _

lemma facetAmbientConv_integrable {n : ℕ}     {k : DVec n→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (facetAmbientConv k f) :=
  (facetAmbientConv_prod_integrable hk hkM f).integral_prod_right

lemma facetAmbientConv_bound {n : ℕ} {k : DVec n→ℂ}
    (hk : Integrable k) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    ‖facetAmbientConv k f x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖ := by
  unfold facetAmbientConv
  calc
    _ ≤ ∫ t, SchwartzMap.seminorm ℝ 0 0 f * ‖k t‖ := by
      apply norm_integral_le_of_norm_le (hk.norm.const_mul _)
      filter_upwards with t
      rw [norm_mul,mul_comm (SchwartzMap.seminorm ℝ 0 0 f)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

lemma facetAmbientConv_memLp {n : ℕ}     {k : DVec n→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    MemLp (facetAmbientConv k f) 2 volume := by
  have hi := facetAmbientConv_integrable hk hkM f
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖)).mono'
    (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (facetAmbientConv_bound hk f x) (norm_nonneg _)

def facetAmbientSymbol {n : ℕ} (k : DVec n→ℂ) (hk : Integrable k) : ActualSymbol n where
  m ξ := 𝓕 k ξ
  C := ∫ t, ‖k t‖
  measurable := (show Continuous (𝓕 k) from VectorFourier.fourierIntegral_continuous
    (L:=innerₗ (DVec n)) Real.continuous_fourierChar continuous_inner hk).measurable
  bound ξ := by
    rw [Real.fourier_eq']
    apply norm_integral_le_of_norm_le hk.norm
    filter_upwards with t
    rw [norm_smul,Complex.norm_exp]
    simp

lemma facetAmbientConv_fourier {n : ℕ} {k : DVec n→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) (ξ : DVec n) :
    𝓕 (facetAmbientConv k f) ξ=(facetAmbientSymbol k hk).m ξ * 𝓕 (⇑f) ξ := by
  let w : DVec n→ℂ := fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hw : Continuous w := by unfold w; fun_prop
  have hnorm : ∀ x, ‖w x‖=1 := by intro x; unfold w; rw [Complex.norm_exp]; simp
  have hi := facetAmbientConv_prod_integrable hk hkM f
  have hip : Integrable (fun z : DVec n×DVec n=>w z.2*(k z.1*f (z.2-z.1))) (volume.prod volume) :=
    hi.bdd_mul (c:=1) (hw.measurable.comp measurable_snd).aestronglyMeasurable (ae_of_all _ (fun z=>le_of_eq (hnorm _)))
  rw [Real.fourier_eq']
  simp only [smul_eq_mul, facetAmbientConv]
  change (∫ x, w x * (∫ t, k t * f (x-t)))=_
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap hip]
  have H : (fun t : DVec n=>∫ x, w x * (k t*f (x-t))) =
      fun t=> k t * ((translationPhase (-(t))).m ξ * 𝓕 (⇑f) ξ) := by
    funext t
    have H1 : (fun x : DVec n=>w x*(k t*f (x-t))) =
        fun x=>k t*(w x*f (x-t)) := by funext x; ring
    rw [H1,integral_const_mul]
    congr 1
    rw [← translateFourier_integral (-(t)) f ξ,Real.fourier_eq']
    simp [w,sub_eq_add_neg,smul_eq_mul]
  rw [H]
  simp_rw [← mul_assoc,integral_mul_const]
  congr 1
  change (∫ t, k t*(translationPhase (-(t))).m ξ)=𝓕 k ξ
  rw [Real.fourier_eq']
  congr 1
  funext t
  simp only [translationPhase,inner_neg_left,RCLike.inner_apply,smul_eq_mul]
  rw [mul_comm (k t)]
  congr 2
  push_cast
  ring

/-- Genuine physical ambient convolution equals the actual L² multiplier
for every measurable integrable kernel (not only finite formal sums). -/
theorem facetAmbientConv_eq_multiplier {n : ℕ} {k : DVec n→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    (facetAmbientConv_memLp hk hkM f).toLp (facetAmbientConv k f)=
      actualFourierMultiplier (facetAmbientSymbol k hk) (schwartzEmbed n f) := by
  let F := SchwartzMap.fourierTransformCLM ℂ f
  have hF : MemLp (𝓕 (⇑f)) 2 volume := F.memLp 2 (by norm_num) volume
  have hT : MemLp (𝓕 (facetAmbientConv k f)) 2 volume := by
    apply (hF.norm.const_mul (facetAmbientSymbol k hk).C).of_le
    · rw [show 𝓕 (facetAmbientConv k f) =
        fun ξ=>(facetAmbientSymbol k hk).m ξ*𝓕 (⇑f) ξ from funext (facetAmbientConv_fourier hk hkM f)]
      exact ((facetAmbientSymbol k hk).measurable.mul F.continuous.measurable).aestronglyMeasurable
    · filter_upwards with ξ
      rw [facetAmbientConv_fourier hk hkM f ξ,norm_mul]
      refine (mul_le_mul_of_nonneg_right ((facetAmbientSymbol k hk).bound ξ) (norm_nonneg _)).trans ?_
      exact le_abs_self _
  apply (actualFourierL2 n).injective
  rw [actualFourierL2_eq_integral (facetAmbientConv_integrable hk hkM f)
    (facetAmbientConv_memLp hk hkM f) hT]
  apply Lp.ext
  filter_upwards [hT.coeFn_toLp, actualFourierMultiplier_freq_ae (facetAmbientSymbol k hk)
    (schwartzEmbed n f), show (actualFourierL2 n (schwartzEmbed n f) : DVec n→ℂ)=ᵐ[volume] F by
      rw [actualFourierL2_on_schwartz]; exact F.coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2 h3
  rw [h1,h2,h3]
  exact facetAmbientConv_fourier hk hkM f ξ

end
end R411

end

/-! ## R411.FacetScaledKernel -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def facetScaledKernel (n : ℕ) (s : ℝ) (x : DVec n) : ℂ :=
  ((s:ℂ)^n)⁻¹ * facetAmbientInverse n (s⁻¹•x)

lemma facetScaledKernel_integrable (n : ℕ) {s : ℝ} (hs : 0<s) : Integrable (facetScaledKernel n s) :=
  ((facetAmbientInverse n).integrable.comp_smul (inv_ne_zero hs.ne')).const_mul _

lemma facetScaledKernel_measurable (n : ℕ) (s : ℝ) : Measurable (facetScaledKernel n s) :=
  measurable_const.mul ((facetAmbientInverse n).continuous.measurable.comp (by fun_prop))

lemma facetScaledKernel_fourier (n : ℕ) {s : ℝ} (hs : 0<s) (ξ : DVec n) :
    𝓕 (facetScaledKernel n s) ξ=facetCutoff (s*‖ξ‖) := by
  rw [Real.fourier_eq']
  let g : DVec n→ℂ := fun x=>Complex.exp ((-2*Real.pi*inner ℝ x (s•ξ):ℝ)*Complex.I)*facetAmbientInverse n x
  have H : (fun x : DVec n=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I) • facetScaledKernel n s x)=
      fun x=>((s:ℂ)^n)⁻¹*g (s⁻¹•x) := by
    funext x
    unfold facetScaledKernel g
    rw [smul_eq_mul,real_inner_smul_left,real_inner_smul_right,← mul_assoc s⁻¹ s,inv_mul_cancel₀ hs.ne',one_mul]
    ring
  rw [H,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume g hs.le]
  rw [show Module.finrank ℝ (DVec n)=n by simp [DVec],Complex.real_smul]
  push_cast
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero n (by exact_mod_cast hs.ne')),one_mul]
  rw [show (∫ x,g x)=𝓕 (facetAmbientInverse n : DVec n→ℂ) (s•ξ) by rw [Real.fourier_eq']; rfl]
  rw [facetAmbientInverse_fourier,facetAmbientCutoff,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

lemma facetSchwartz_weighted_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E,ℂ)) (N : ℕ) :
    ∃ K : ℝ,0<K ∧ ∀ x,‖f x‖*(max 1 ‖x‖)^N≤K := by
  let K := 1+SchwartzMap.seminorm ℝ 0 0 f+SchwartzMap.seminorm ℝ N 0 f
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro x
  by_cases h : ‖x‖≤1
  · rw [max_eq_left h,one_pow,mul_one]
    exact (SchwartzMap.norm_le_seminorm ℝ f x).trans (by dsimp [K]; linarith [show 0≤SchwartzMap.seminorm ℝ N 0 f from apply_nonneg _ _])
  · rw [max_eq_right (le_of_not_ge h),mul_comm]
    exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ f N x).trans (by dsimp [K]; linarith [show 0≤SchwartzMap.seminorm ℝ 0 0 f from apply_nonneg _ _])

def facetRadialEnvelope {n : ℕ} (s : ℝ) (u : DVec n) : ℝ :=
  (s^n)⁻¹ / (max 1 (‖u‖/s))^(n+1)

lemma facetRadialEnvelope_nonneg {n : ℕ} {s : ℝ} (hs : 0<s) (u : DVec n) :
    0≤facetRadialEnvelope s u := by
  unfold facetRadialEnvelope
  exact div_nonneg (by positivity) (pow_nonneg ((zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _)) _)

lemma facetRadialEnvelope_measurable (n : ℕ) (s : ℝ) : Measurable (facetRadialEnvelope (n:=n) s) := by
  unfold facetRadialEnvelope
  fun_prop

lemma facetRadialEnvelope_dyadic {n : ℕ} (s : ℝ) (hs : 0<s) (u : DVec n) :
    ∃ j : ℕ,u∈ball (0:DVec n) (dyadicRadius s j) ∧
      facetRadialEnvelope s u ≤ ((2:ℝ)^(n+1)/s^n)*( (1/2:ℝ)^(n+1))^j := by
  have he : ∃ j : ℕ, ‖u‖<dyadicRadius s j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (‖u‖/s) (show 1<(2:ℝ) by norm_num)
    exact ⟨j,(div_lt_iff₀ hs).mp hj⟩
  let j := Nat.find he
  have hj := Nat.find_spec he
  refine ⟨j,by rwa [mem_ball,dist_zero_right],?_⟩
  by_cases h0 : j=0
  · rw [h0,pow_zero,mul_one]
    unfold facetRadialEnvelope
    have H : 1≤(max 1 (‖u‖/s))^(n+1) := one_le_pow₀ (le_max_left _ _)
    have H2 : 1≤(2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
    exact (div_le_self (by positivity) H).trans (by rw [← one_div]; exact div_le_div_of_nonneg_right H2 (by positivity))
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have H := le_of_not_gt (Nat.find_min he (show k<j by omega))
    have H2 : (2:ℝ)^k ≤ max 1 (‖u‖/s) := ((le_div_iff₀ hs).mpr H).trans (le_max_right _ _)
    have HP := pow_le_pow_left₀ (show 0≤(2:ℝ)^k by positivity) H2 (n+1)
    unfold facetRadialEnvelope
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) HP).trans_eq ?_
    rw [hk,← pow_mul,← pow_mul,one_div,inv_pow]
    rw [show (n+1)*k.succ=k*(n+1)+(n+1) by rw [Nat.succ_eq_add_one]; ring,pow_add (2:ℝ) (k*(n+1)) (n+1)]
    field_simp [hs.ne'] <;> ring

lemma facetRadialEnvelope_le_sum {n : ℕ} (s : ℝ) (hs : 0<s) (u : DVec n) :
    ENNReal.ofReal (facetRadialEnvelope s u)≤
      ∑' j : ℕ,(ball (0:DVec n) (dyadicRadius s j)).indicator
        (fun _=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)) u := by
  obtain ⟨j,hj,h⟩ := facetRadialEnvelope_dyadic s hs u
  exact (ENNReal.ofReal_le_ofReal h).trans (by
    exact (show _ = (ball (0:DVec n) (dyadicRadius s j)).indicator (fun _=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)) u by rw [indicator_of_mem hj]).le.trans (le_tsum (fun j : ℕ => (ball (0:DVec n) (dyadicRadius s j)).indicator (fun _=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)) u) j))

lemma facetDyadic_weight_mass (n : ℕ) (s : ℝ) (hs : 0<s) (j : ℕ) :
    ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)*volume (ball (0:DVec n) (dyadicRadius s j))=
      ENNReal.ofReal ((2:ℝ)^(n+1))*(1/2:ℝ≥0∞)^j*volume (ball (0:DVec n) 1) := by
  rw [actualThin_volume_normalizer (dyadicRadius_pos hs j),← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have H : ((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j*(dyadicRadius s j)^n =
      (2:ℝ)^(n+1)*(1/2:ℝ)^j := by
    unfold dyadicRadius
    rw [mul_pow,← pow_mul,← pow_mul]
    rw [show (n+1)*j=n*j+j by ring,pow_add]
    have HH : ((1/2:ℝ)^(n*j))*((2:ℝ)^(j*n))=1 := by rw [Nat.mul_comm j n,← mul_pow]; norm_num
    calc
      _ = (2:ℝ)^(n+1)*((1/2:ℝ)^j)*(((1/2:ℝ)^(n*j))*((2:ℝ)^(j*n))) * (s^n/(s^n)) := by ring
      _ = _ := by rw [HH,mul_one,div_self (pow_ne_zero n hs.ne'),mul_one,pow_succ (2:ℝ) n] <;> simp
  rw [H,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2)]
  rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat,one_div]

theorem facetRadialEnvelope_ball_bound {n : ℕ} (s : ℝ) (hs : 0<s)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    (∫⁻ u,ENNReal.ofReal (facetRadialEnvelope s u)*‖f (x-u)‖ₑ)≤
      (2*ENNReal.ofReal ((2:ℝ)^(n+1))*volume (ball (0:DVec n) 1))*facetBallMax f x := by
  let G (j : ℕ) (u : DVec n) := (ball (0:DVec n) (dyadicRadius s j)).indicator
    (fun _=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)) u * ‖f (x-u)‖ₑ
  have H := lintegral_mono (μ:=volume) (fun u => (mul_le_mul_left (facetRadialEnvelope_le_sum s hs u) ‖f (x-u)‖ₑ).trans_eq
    (by rw [← ENNReal.tsum_mul_right] : _=∑' j,G j u))
  have HG : ∀ j,AEMeasurable (G j) volume := fun j=>((measurable_const.indicator measurableSet_ball).mul (hf.enorm.comp (by fun_prop))).aemeasurable
  rw [lintegral_tsum HG] at H
  refine H.trans ?_
  have HS (j : ℕ) : (∫⁻ u,G j u)≤
      ENNReal.ofReal ((2:ℝ)^(n+1))*(1/2:ℝ≥0∞)^j*volume (ball (0:DVec n) 1)*facetBallMax f x := by
    rw [show G j=(ball (0:DVec n) (dyadicRadius s j)).indicator
      (fun u=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)*‖f (x-u)‖ₑ) from by
        funext u; unfold G; by_cases h : u∈ball (0:DVec n) (dyadicRadius s j)
        · rw [indicator_of_mem h,indicator_of_mem h]
        · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul],
      lintegral_indicator measurableSet_ball,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right (facetBall_mass_le_max (dyadicRadius_pos hs j) f hf x) _).trans_eq (by
      rw [← mul_assoc,facetDyadic_weight_mass n s hs])
  refine (ENNReal.tsum_le_tsum HS).trans_eq ?_
  simp_rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num
  ring

end
end R411

end

/-! ## R411.FacetTransportKernel -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def facetDirection {d : ℕ} (y z : DVec d) : DVec (d+1) :=
  (‖actualChartDirection y‖/‖actualChartDirection z‖)•actualChartDirection z

lemma facetDirection_norm {d : ℕ} (y z : DVec d) :
    ‖facetDirection y z‖=‖actualChartDirection y‖ := by
  unfold facetDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (actualChartDirection_nonzero z))]

lemma facetDirection_nonzero {d : ℕ} (y z : DVec d) : facetDirection y z≠0 := by
  rw [← norm_ne_zero_iff,facetDirection_norm]
  exact norm_ne_zero_iff.mpr (actualChartDirection_nonzero y)

lemma facetChart_norm_ge_one {d : ℕ} (y : DVec d) : 1≤‖actualChartDirection y‖ := by
  have H : ‖actualChartDirection y‖^2=1+‖y‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp [actualChartDirection]
  nlinarith [norm_nonneg (actualChartDirection y),sq_nonneg ‖y‖]

lemma facetChart_distance {d : ℕ} (y z : DVec d) :
    ‖actualChartDirection y-actualChartDirection z‖=‖y-z‖ := by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Fin.sum_univ_succ]
  simp [actualChartDirection]

lemma facetDirection_displacement {d : ℕ} (y z : DVec d) :
    ‖actualChartDirection y-facetDirection y z‖≤ 2*min 1 ‖y-z‖*‖actualChartDirection y‖ := by
  let v := actualChartDirection y
  let w := actualChartDirection z
  let wp := facetDirection y z
  have hv : 1≤‖v‖ := facetChart_norm_ge_one y
  have hw : 0<‖w‖ := norm_pos_iff.mpr (actualChartDirection_nonzero z)
  have Hwp : ‖wp‖=‖v‖ := facetDirection_norm y z
  change ‖v-wp‖≤_
  by_cases h : 1≤‖y-z‖
  · rw [min_eq_left h]
    linarith [norm_sub_le v wp]
  · have h' : ‖y-z‖≤1 := le_of_not_ge h
    rw [min_eq_right h']
    have H : ‖w-wp‖=|‖w‖-‖v‖| := by
      change ‖w-(‖v‖/‖w‖)•w‖=_
      have HH : w-(‖v‖/‖w‖)•w=(1-‖v‖/‖w‖)•w := by rw [sub_smul,one_smul]
      rw [HH,norm_smul,Real.norm_eq_abs,← abs_of_pos hw,← abs_mul]
      congr 1
      field_simp [hw.ne'] <;> rw [abs_of_pos hw] <;> ring
    calc
      ‖v-wp‖ ≤ ‖v-w‖+‖w-wp‖ := by simpa using! norm_add_le (v-w) (w-wp)
      _ ≤ 2*‖v-w‖ := by rw [H]; linarith [abs_norm_sub_norm_le w v,norm_sub_rev w v]
      _ = 2*‖y-z‖ := by rw [facetChart_distance]
      _ ≤ _ := by simpa [v] using! mul_le_mul_of_nonneg_left hv (show 0≤2*‖y-z‖ by positivity)

lemma facetShift_max_bound {n : ℕ} {s r C : ℝ} (hs : 0<s) (hr : 0<r) (hC : 0≤C)
    (Δ u : DVec n) (t : ℝ) (hΔ : ‖Δ‖≤C*s/r) :
    max 1 (‖u‖/s) ≤ (1+C)*max 1 (|t|/r)*max 1 (‖u-t•Δ‖/s) := by
  let a := max 1 (|t|/r)
  let b := max 1 (‖u-t•Δ‖/s)
  have ha : 1≤a := le_max_left _ _
  have hb : 1≤b := le_max_left _ _
  have hab : 1≤a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  apply max_le
  · nlinarith [mul_nonneg hC (show 0≤a*b by positivity)]
  · have H : ‖u‖≤‖u-t•Δ‖+ |t| * ‖Δ‖ := by
      simpa [norm_smul,Real.norm_eq_abs] using! (norm_add_le (u-t•Δ) (t•Δ))
    have H' : ‖u‖/s≤b+C*a := by
      apply (div_le_iff₀ hs).mpr
      have H1 : ‖u-t•Δ‖≤b*s := (div_le_iff₀ hs).mp (le_max_right _ _)
      have H2 : |t|≤a*r := (div_le_iff₀ hr).mp (le_max_right _ _)
      have H3 : |t| *‖Δ‖≤a*r*(C*s/r) := mul_le_mul H2 hΔ (norm_nonneg _) (by positivity)
      have H4 : a*r*(C*s/r)=C*a*s := by field_simp [hr.ne'] <;> ring
      rw [H4] at H3
      linarith [H,H1,H3]
    refine H'.trans ?_
    have H1 : b≤a*b := by nlinarith
    have H2 : a≤a*b := by nlinarith
    have H3 := mul_le_mul_of_nonneg_left H2 hC
    nlinarith

theorem facetJointKernel_bound {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (C : ℝ) (hC : 0≤C) : ∃ K : ℝ,0<K ∧
    ∀ (s r : ℝ),0<s→0<r→∀ (Δ u : DVec n) (t : ℝ),‖Δ‖≤C*s/r→
      ‖actualSmoothKernel P r t‖*‖facetScaledKernel n s (u-t•Δ)‖≤
        K*poissonEnvelope r t*facetRadialEnvelope s u := by
  obtain ⟨Kψ,hKψ,hψ⟩ := facetSchwartz_weighted_bound P.ψ (n+3)
  obtain ⟨Kκ,hKκ,hκ⟩ := facetSchwartz_weighted_bound (facetAmbientInverse n) (n+1)
  let K := 2*Kψ*Kκ*(1+C)^(n+1)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro s r hs hr Δ u t hΔ
  let a := max 1 (|t|/r)
  let b := max 1 (‖u-t•Δ‖/s)
  let c := max 1 (‖u‖/s)
  have ha : 0<a := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0<b := zero_lt_one.trans_le (le_max_left _ _)
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  have Hψ : ‖P.ψ (t/r)‖*a^(n+3)≤Kψ := by simpa [a,Real.norm_eq_abs,abs_div,abs_of_pos hr] using! hψ (t/r)
  have Hκ : ‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*b^(n+1)≤Kκ := by
    simpa [b,norm_smul,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos (inv_pos.mpr hs),div_eq_inv_mul,mul_comm] using! hκ (s⁻¹•(u-t•Δ))
  have Hs : c^(n+1)≤((1+C)*a*b)^(n+1) := pow_le_pow_left₀ hc.le
    (facetShift_max_bound hs hr hC Δ u t hΔ) _
  have Ht : 1+(t/r)^2≤2*a^2 := by
    have H1 : 1≤a := le_max_left _ _
    have H2 : |t/r|≤a := by simpa [a,abs_div,abs_of_pos hr] using! (le_max_right 1 (|t|/r))
    nlinarith [sq_abs (t/r),mul_nonneg (sub_nonneg.mpr H2) (show 0≤a+|t/r| by positivity)]
  unfold actualSmoothKernel facetScaledKernel poissonEnvelope facetRadialEnvelope
  rw [norm_mul,norm_mul,norm_inv,norm_inv,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hs]
  change r⁻¹*‖P.ψ (t/r)‖*((s^n)⁻¹*‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖)≤K*(r/(r^2+t^2))*((s^n)⁻¹/c^(n+1))
  have Hψκ := mul_le_mul Hψ Hκ (by positivity) hKψ.le
  have H' := mul_le_mul (mul_le_mul_of_nonneg_left Hs
    (show 0≤‖P.ψ (t/r)‖*‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖ by positivity)) Ht (by positivity) (by positivity)
  have H'' : ‖P.ψ (t/r)‖*‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*c^(n+1)*(1+(t/r)^2)≤K := by
    refine H'.trans ?_
    rw [show n+3=n+1+2 by omega,pow_add] at Hψκ
    unfold K
    calc
      _ = 2*(1+C)^(n+1)*((‖P.ψ (t/r)‖*a^(n+1)*a^2)*(‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*b^(n+1))) := by rw [mul_pow,mul_pow]; ring
      _ ≤ _ := by
        have HH : ‖P.ψ (t/r)‖*a^(n+1)*a^2* (‖facetAmbientInverse n (s⁻¹•(u-t•Δ))‖*b^(n+1))≤Kψ*Kκ := by simpa [mul_assoc] using! Hψκ
        nlinarith [mul_le_mul_of_nonneg_left HH (show 0≤2*(1+C)^(n+1) by positivity)]
  have Hden : r^2*(1+(t/r)^2)=r^2+t^2 := by field_simp [hr.ne'] <;> ring
  let D := r⁻¹*(s^n)⁻¹/(c^(n+1)*(1+(t/r)^2))
  have H0 : 0≤D := by dsimp [D]; positivity
  have H3 := mul_le_mul_of_nonneg_right H'' H0
  convert H3 using 1
  · dsimp [D]
    field_simp [hr.ne',hs.ne',hc.ne',show 1+(t/r)^2≠0 by positivity]
    <;> ring
  · dsimp [D]
    rw [← Hden]
    field_simp [hr.ne',hs.ne',hc.ne',show 1+(t/r)^2≠0 by positivity]
    <;> ring

end
end R411

end

/-! ## R411.FacetPhysicalBridge -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma facetBallMax_bounded {n : ℕ} (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    facetBallMax f x≤ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f) := by
  apply iSup_le
  intro r
  unfold actualThinAverage
  let B := ball (0:DVec n) r.val
  have hb0 : volume B≠0 := (measure_ball_pos volume _ r.property).ne'
  have hbt : volume B≠⊤ := measure_ball_lt_top.ne
  have H : (∫⁻ y in B, ‖f (x+actualPlaneFrame (facetWholeSpace n) y)‖ₑ)≤
      ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f)*volume B := by
    rw [← show (∫⁻ _ : DVec n in B,ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f))=ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f)*volume B by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
    apply lintegral_mono
    intro y
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ f _)
  exact (mul_le_mul_right H (volume B)⁻¹).trans_eq (by rw [mul_left_comm,ENNReal.inv_mul_cancel hb0 hbt,mul_one])

def facetMajorant {n : ℕ} (f : 𝓢(DVec n,ℂ)) (x : DVec n) : ℂ :=
  Complex.ofReal (‖f x‖+(facetBallMax f x).toReal)

lemma facetMajorant_enorm {n : ℕ} (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    ‖facetMajorant f x‖ₑ=‖f x‖ₑ+facetBallMax f x := by
  have h : facetBallMax f x≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (facetBallMax_bounded f x)
  rw [← ofReal_norm,facetMajorant,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg,ofReal_norm,ENNReal.ofReal_toReal h]

lemma facetMajorant_measurable {n : ℕ} (f : 𝓢(DVec n,ℂ)) : Measurable (facetMajorant f) :=
  Complex.continuous_ofReal.measurable.comp (f.continuous.norm.measurable.add
    (ENNReal.measurable_toReal.comp (actualThinAll_measurable _ f.continuous.measurable)))

def facetBallConstant (n : ℕ) : ℝ := Real.sqrt (8*(10:ℝ)^n)

lemma facetMajorant_L2_bound {n : ℕ} (hn : 0<n) (f : 𝓢(DVec n,ℂ)) :
    eLpNorm (facetMajorant f) 2 volume ≤ENNReal.ofReal (1+facetBallConstant n)*ENNReal.ofReal ‖schwartzEmbed n f‖ := by
  have H : actualOutputLp 2 (facetBallMax f) ≤ ENNReal.ofReal (facetBallConstant n)*eLpNorm (f:DVec n→ℂ) 2 volume := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : 0<(2:ℝ)),ENNReal.rpow_ofNat,ENNReal.rpow_ofNat,
      mul_pow,actualOutputLp_two_square,raw_two_eq f.continuous.aestronglyMeasurable,eLpNorm_two_square_eq]
    rw [facetBallConstant,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤10)]
    push_cast
    simpa [facetBallMax] using! actualThinAll_square_bound hn (facetWholeSpace n) f.continuous.measurable
  have HE : actualOutputLp 2 (fun x=>‖f x‖ₑ)=eLpNorm (f:DVec n→ℂ) 2 volume := by
    rw [raw_two_eq f.continuous.aestronglyMeasurable,← actualInputLp_two_eLpNorm]; rfl
  rw [raw_two_eq (facetMajorant_measurable f).aestronglyMeasurable,← actualInputLp_two_eLpNorm,actualInputLp,show (fun x=>‖facetMajorant f x‖ₑ)=fun x=>‖f x‖ₑ+facetBallMax f x from funext (facetMajorant_enorm f)]
  refine (actualOutputLp_two_add f.continuous.measurable.enorm.aemeasurable
    (actualThinAll_measurable _ f.continuous.measurable).aemeasurable).trans ?_
  rw [HE]
  refine (add_le_add_right H _).trans_eq ?_
  rw [show ENNReal.ofReal (1+facetBallConstant n)=1+ENNReal.ofReal (facetBallConstant n) by rw [ENNReal.ofReal_add zero_le_one (show 0≤facetBallConstant n from Real.sqrt_nonneg _),ENNReal.ofReal_one],
    add_mul,one_mul]
  rw [raw_two_eq f.continuous.aestronglyMeasurable,← actualInputLp_two_eLpNorm,actualInputLp_two_ofLp (f.memLp 2 (by norm_num) volume)]
  have hh : (f.memLp 2 (by norm_num) volume).toLp (f:DVec n→ℂ) = schwartzEmbed n f := by
    apply Lp.ext
    exact ((f.memLp 2 (by norm_num) volume).coeFn_toLp).trans (f.coeFn_toLp (p:=2) (by norm_num) volume).symm
  rw [hh]

lemma facetMajorant_memLp {n : ℕ} (hn : 0<n) (f : 𝓢(DVec n,ℂ)) : MemLp (facetMajorant f) 2 volume :=
  (memLp_iff_eLpNorm_of_pos (by norm_num : (0:ℝ≥0∞) < 2)).mpr <| (facetMajorant_L2_bound hn f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

lemma facetAmbientConv_measurable {n : ℕ} {k : DVec n→ℂ} (hk : Measurable k) {f : DInput n} (hf : Measurable f) :
    Measurable (facetAmbientConv k f) := by
  have H : StronglyMeasurable (fun z : DVec n×DVec n=>k z.2*f (z.1-z.2)) :=
    ((hk.comp measurable_snd).mul (hf.comp (by fun_prop))).stronglyMeasurable
  exact H.integral_prod_right.measurable

lemma facetLowMultiplier_physical {d : ℕ} (P : ActualPositiveBandlimitedKernel)
    (y : DVec d) {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (f : 𝓢(DVec (d+1),ℂ)) :
    (actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff y r δ) (schwartzEmbed _ f) : DVec (d+1)→ℂ)=ᵐ[volume]
      actualLineConv (actualChartDirection y) (actualSmoothKernel P r)
        (facetAmbientConv (facetScaledKernel (d+1) (r*(coneEps d*δ*‖actualChartDirection y‖))) f) := by
  let v := actualChartDirection y
  let s := r*(coneEps d*δ*‖v‖)
  have hs : 0< s := by dsimp [s,v]; exact mul_pos hr (mul_pos (mul_pos (coneEps_pos d) hδ) (norm_pos_iff.mpr (actualChartDirection_nonzero y)))
  let k := facetScaledKernel (d+1) s
  let hi := facetScaledKernel_integrable (d+1) hs
  let hM := facetScaledKernel_measurable (d+1) s
  let w := (facetAmbientConv_memLp hi hM f).toLp (facetAmbientConv k f)
  have hEq : actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff y r δ) (schwartzEmbed _ f)=
      actualFourierMultiplier (actualSmoothSymbol P v r) w := by
    rw [show w=actualFourierMultiplier (facetAmbientSymbol k hi) (schwartzEmbed _ f) from facetAmbientConv_eq_multiplier hi hM f,← actualFourierMultiplier_product]
    apply actualFourierMultiplier_congr
    intro ξ
    change _*facetCutoff (r*(coneEps d*δ*‖v‖*‖ξ‖)) = _ * 𝓕 k ξ
    rw [facetScaledKernel_fourier _ hs]
    congr 2
    unfold s
    ring
  rw [hEq]
  exact (actualSmoothMultiplier_eq_physical P v r hr w).trans
    (actualLineConv_congr_ae v _ (Lp.stronglyMeasurable w).measurable (facetAmbientConv_measurable hM f.continuous.measurable) (facetAmbientConv_memLp hi hM f).coeFn_toLp)

theorem facetPhysical_joint_domination {n : ℕ} (P : ActualPositiveBandlimitedKernel) (C : ℝ) (hC : 0≤C) :
    ∃ K : ℝ,0<K ∧ ∀ (s r : ℝ),0<s→0<r→∀ (v w : DVec n),‖v-w‖≤C*s/r→
      ∀ (f : 𝓢(DVec n,ℂ)) (x : DVec n),
      ‖actualLineConv v (actualSmoothKernel P r) (facetAmbientConv (facetScaledKernel n s) f) x‖ₑ≤
        ENNReal.ofReal K * actualLineMax w (facetMajorant f) x := by
  obtain ⟨A,hA,hA'⟩ := facetJointKernel_bound (n:=n) P C hC
  let B := 2*ENNReal.ofReal ((2:ℝ)^(n+1))*volume (ball (0:DVec n) 1)
  have hBt : B≠⊤ := by dsimp [B]; finiteness
  let K := 1+16*A*B.toReal
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro s r hs hr v w hΔ f x
  let k := actualSmoothKernel P r
  let l := facetScaledKernel n s
  have hmL := facetScaledKernel_measurable n s
  have HF : ∀ t : ℝ, (∫⁻ u : DVec n,‖l u‖ₑ*‖f (x-t•v-u)‖ₑ)=
      ∫⁻ u : DVec n,‖l (u-t•(v-w))‖ₑ*‖f (x-t•w-u)‖ₑ := by
    intro t
    rw [← lintegral_sub_right_eq_self (fun u : DVec n=>‖l u‖ₑ*‖f (x-t•v-u)‖ₑ) (t•(v-w))]
    apply lintegral_congr
    intro u
    rw [show x-t•v-(u-t•(v-w))=x-t•w-u by module]
  calc
    _ ≤ ∫⁻ t : ℝ,‖k t‖ₑ*‖facetAmbientConv l f (x-t•v)‖ₑ := by
      simpa only [actualLineConv,enorm_mul] using! (enorm_integral_le_lintegral_enorm (fun t : ℝ=>k t*facetAmbientConv l f (x-t•v)))
    _ ≤ ∫⁻ t : ℝ,‖k t‖ₑ*(∫⁻ u : DVec n,‖l u‖ₑ*‖f (x-t•v-u)‖ₑ) := by
      apply lintegral_mono
      intro t
      apply mul_le_mul_right
      simpa only [facetAmbientConv,enorm_mul] using! (enorm_integral_le_lintegral_enorm (fun u : DVec n=>l u*f (x-t•v-u)))
    _ = ∫⁻ t : ℝ,∫⁻ u : DVec n, (‖k t‖ₑ*‖l (u-t•(v-w))‖ₑ)*‖f (x-t•w-u)‖ₑ := by
      simp_rw [HF]
      apply lintegral_congr
      intro t
      simp_rw [mul_assoc]
      rw [lintegral_const_mul' _ _ (by simp)]
    _ ≤ ∫⁻ t : ℝ,∫⁻ u : DVec n, (ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t)*ENNReal.ofReal (facetRadialEnvelope s u))*‖f (x-t•w-u)‖ₑ := by
      apply lintegral_mono
      intro t
      apply lintegral_mono
      intro u
      apply mul_le_mul_left
      change ‖k t‖ₑ*‖l (u-t•(v-w))‖ₑ≤ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t)*ENNReal.ofReal (facetRadialEnvelope s u)
      rw [← ofReal_norm (k t),← ofReal_norm (l (u-t•(v-w))),← ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_mul hA.le,
        ← ENNReal.ofReal_mul (mul_nonneg hA.le (show 0≤poissonEnvelope r t by unfold poissonEnvelope; positivity))]
      exact ENNReal.ofReal_le_ofReal (hA' s r hs hr (v-w) u t hΔ)
    _ = ∫⁻ t : ℝ, (ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t))*
        (∫⁻ u : DVec n,ENNReal.ofReal (facetRadialEnvelope s u)*‖f (x-t•w-u)‖ₑ) := by
      simp_rw [mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ t : ℝ,(ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t))*(B*facetBallMax f (x-t•w)) := by
      apply lintegral_mono
      intro t
      exact mul_le_mul_right (facetRadialEnvelope_ball_bound s hs f.continuous.measurable (x-t•w)) _
    _ ≤ ∫⁻ t : ℝ,(ENNReal.ofReal A*B)*(ENNReal.ofReal (poissonEnvelope r t)*‖facetMajorant f (x-t•w)‖ₑ) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [facetMajorant_enorm]
      calc _ = (ENNReal.ofReal A*B)*(ENNReal.ofReal (poissonEnvelope r t)*facetBallMax f (x-t•w)) := by ac_rfl
           _ ≤ _ := by gcongr; exact le_add_left le_rfl
    _ ≤ (ENNReal.ofReal A*B)*(16*actualLineMax w (facetMajorant f) x) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)]
      exact mul_le_mul_right (poissonEnvelope_line_bound w r hr (facetMajorant_measurable f) x) _
    _ ≤ _ := by
      rw [← mul_assoc,← ENNReal.ofReal_toReal hBt,← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      dsimp [K]
      linarith

end
end R411

end

/-! ## R411.FacetSwitchProved -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3400000

lemma actualPositiveLineBound_raw {n : ℕ} {M L : ℝ}
    (h : ActualPositiveLineBound n M L) {Q : Type} [Fintype Q] (hc : (Fintype.card Q:ℝ)≤M)
    (v : Q→DVec n) (hv : ∀ a,v a≠0) (f : DInput n) (hf : Measurable f)
    (hfin : actualInputLp 2 f<⊤) :
    actualOutputLp 2 (actualLabelPositive v f)≤ENNReal.ofReal L*actualInputLp 2 f := by
  have hL : MemLp f 2 volume := memLp_two_of_actualInput hf hfin
  let u := hL.toLp f
  have he : actualLabelPositive v f=ᵐ[volume] actualLabelLineMax v u := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>actualLineMax_congr_ae (v a) (Lp.stronglyMeasurable u).measurable hf hL.coeFn_toLp)] with x hx
    unfold actualLabelPositive actualLabelLineMax
    simp_rw [hx]
  rw [actualInputLp_two_ofLp hL]
  exact (actualOutputLp_two_mono_ae he.le).trans (h hc v hv u)

def facetHyperplane {d : ℕ} (a : DVec (d+1)) (ha : a≠0) : ActualGrassmannian d (d+1) :=
  ⟨(ℝ ∙ a)ᗮ,by
    have H := (ℝ ∙ a).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton ha,finrank_euclideanSpace_fin] at H
    omega⟩

lemma facetHyperplane_bound {d : ℕ} {M L : ℝ} (hL : 0≤L) (h : ActualPositiveLineBound d M L)
    {Q : Type} [Fintype Q] (hc : (Fintype.card Q:ℝ)≤M)
    (normal : DVec (d+1)) (hn : normal≠0) (v : Q→DVec (d+1))
    (hv : ∀ a,v a≠0) (horth : ∀ a,inner ℝ normal (v a)=0)
    (u : ActualL2 (d+1)) :
    actualOutputLp 2 (actualLabelPositive v u)≤ENNReal.ofReal L*ENNReal.ofReal ‖u‖ := by
  let W := facetHyperplane normal hn
  let A := actualPlaneFrame W
  have H (a : Q) : v a ∈ LinearMap.range A.toLinearMap := by
    rw [actualPlaneFrame_range]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth a)
  choose w hw using H
  have hw0 (a : Q) : w a≠0 := by
    intro h0
    exact hv a (by rw [← hw a,h0]; simp)
  have hB := actualLabelPositive_frame_bound A w (by norm_num : 0<(2:ℝ)) hL
    (actualPositiveLineBound_raw h hc w hw0) u (Lp.stronglyMeasurable u).measurable
    (by rw [actualInputLp_two_eLpNorm,← raw_two_eq (Lp.aestronglyMeasurable u)]; exact (Lp.memLp u).eLpNorm_lt_top)
  rw [actualInputLp_two_eLpNorm,← raw_two_eq (Lp.aestronglyMeasurable u)] at hB
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne]
  simpa only [show (fun a=>A (w a))=v from funext hw] using! hB

lemma facetUnion_bound {d F : ℕ} {M L : ℝ} (hL : 0≤L) (h : ActualPositiveLineBound d M L)
    {Q : Type} [Fintype Q] (hc : (Fintype.card Q:ℝ)≤M)
    (normal : Fin F→DVec (d+1)) (hn : ∀ i,normal i≠0)
    (group : Q→Fin F) (v : Q→DVec (d+1))
    (hv : ∀ a,v a≠0) (horth : ∀ a,inner ℝ (normal (group a)) (v a)=0)
    (u : ActualL2 (d+1)) :
    actualOutputLp 2 (actualLabelPositive v u)≤ENNReal.ofReal ((F:ℝ)*L)*ENNReal.ofReal ‖u‖ := by
  let G (i : Fin F) := actualLabelPositive (fun a : {a : Q//group a=i}=>v a.val) u
  have hGm (i : Fin F) : Measurable (G i) := actualLabelPositive_measurable _ (Lp.stronglyMeasurable u).measurable
  have hGb (i : Fin F) : actualOutputLp 2 (G i)≤ENNReal.ofReal L*ENNReal.ofReal ‖u‖ := by
    have Hc : (Fintype.card {a : Q//group a=i}:ℝ)≤M := (by exact_mod_cast Fintype.card_subtype_le (fun a : Q=>group a=i) : _≤(Fintype.card Q:ℝ)).trans hc
    exact facetHyperplane_bound hL h Hc (normal i) (hn i) (fun a=>v a.val) (fun a=>hv a.val)
      (fun a=>by simpa [a.property] using! horth a.val) u
  have hSum (S : Finset (Fin F)) : actualOutputLp 2 (fun x=>∑ i∈S,G i x)≤
      ∑ i∈S,actualOutputLp 2 (G i) := by
    induction S using Finset.induction_on with
    | empty => simp [actualOutputLp]
    | insert i S hi IH =>
      simp_rw [Finset.sum_insert hi]
      exact (actualOutputLp_two_add (hGm i).aemeasurable
        ((Finset.measurable_fun_sum S (fun j _=>hGm j)).aemeasurable)).trans (add_le_add_right IH _)
  have H : actualOutputLp 2 (actualLabelPositive v u)≤actualOutputLp 2 (fun x=>∑ i : Fin F,G i x) := by
    apply actualOutputLp_two_mono
    intro x
    apply iSup_le
    intro a
    exact (le_iSup (fun b : {b : Q//group b=group a}=>actualLineMax (v b.val) u x) ⟨a,rfl⟩).trans
      (Finset.single_le_sum (f:=fun i=>G i x) (fun _ _=>zero_le) (Finset.mem_univ (group a)))
  refine H.trans ((hSum Finset.univ).trans ((Finset.sum_le_sum (fun i _=>hGb i)).trans_eq ?_))
  simp [Finset.sum_const,← ENNReal.ofReal_mul (Nat.cast_nonneg F),nsmul_eq_mul,ENNReal.ofReal_natCast,mul_assoc]
  all_goals (rw [← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg F)])

theorem actualFacetSwitch_schwartz (d F : ℕ) (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ {Q : Type} [Fintype Q] (M L : ℝ),1≤M→0≤L→(Fintype.card Q:ℝ)≤M→
    ActualPositiveLineBound d M L→
    ∀ (y z : Q→DVec d) (δ : Q→ℝ) (normal : Fin F→DVec (d+1)),
    (∀ a,δ a=min 1 ‖y a-z a‖)→(∀ j,normal j≠0)→
    (∀ a,∃ j : Fin F,inner ℝ (normal j) (actualChartDirection (z a))=0)→
    ∀ f : 𝓢(DVec (d+1),ℂ),
    actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) (schwartzEmbed _ f)))≤
      ENNReal.ofReal (K*L)*ENNReal.ofReal ‖schwartzEmbed _ f‖ := by
  obtain ⟨A,hA,hJoint⟩ := facetPhysical_joint_domination (n:=d+1) P (2/coneEps d) (div_nonneg (by norm_num) (coneEps_pos d).le)
  obtain ⟨B,hB,hSingle⟩ := actualSmoothKernel_poissonEnvelope P
  let K := (1+(F:ℝ))*max A (16*B)*(1+facetBallConstant (d+1))
  have hK : 0<K := by dsimp [K]; exact mul_pos (mul_pos (by positivity) (hA.trans_le (le_max_left _ _))) (by unfold facetBallConstant; positivity)
  refine ⟨K,hK,?_⟩
  intro Q instQ M L hM hL hc hLower y z δ normal hδ hn hfac f
  choose group hg using hfac
  let w (a : Q) := facetDirection (y a) (z a)
  have hw : ∀ a,w a≠0 := fun a=>facetDirection_nonzero _ _
  have horth (a : Q) : inner ℝ (normal (group a)) (w a)=0 := by
    unfold w facetDirection
    rw [real_inner_smul_right,hg a,mul_zero]
  let G := facetMajorant f
  let hG := facetMajorant_memLp (by omega : 0<d+1) f
  let g := hG.toLp G
  have H (p : Q×PositiveRational) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) (schwartzEmbed _ f) x‖ₑ≤
        ENNReal.ofReal (max A (16*B))*actualLineMax (w p.1) G x := by
    let a := p.1
    let r := (p.2.val:ℝ)
    have hr : 0<r := by dsimp [r]; exact_mod_cast p.2.property
    change ∀ᵐ x ∂volume,‖actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y a) r (δ a)) (schwartzEmbed _ f) x‖ₑ≤_
    have hδ0 : 0≤δ a := by rw [hδ]; positivity
    by_cases hh : 0<δ a
    · let s := r*(coneEps d*δ a*‖actualChartDirection (y a)‖)
      have hs : 0< s := mul_pos hr (mul_pos (mul_pos (coneEps_pos d) hh) (norm_pos_iff.mpr (actualChartDirection_nonzero _)))
      have Hdis : ‖actualChartDirection (y a)-w a‖≤(2/coneEps d)*s/r := by
        refine (facetDirection_displacement _ _).trans_eq ?_
        rw [← hδ]
        unfold s
        field_simp [(coneEps_pos d).ne',hr.ne'] <;> ring
      filter_upwards [facetLowMultiplier_physical P (y a) hr hh f] with x hx
      rw [hx]
      exact (hJoint s r hs hr _ _ Hdis f x).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    · have hz : δ a=0 := le_antisymm (le_of_not_gt hh) hδ0
      have hyz : y a=z a := by
        have hh' : min 1 ‖y a-z a‖=0 := (hδ a).symm.trans hz
        have hn0 : ‖y a-z a‖=0 := by by_contra h; exact (ne_of_gt (lt_min zero_lt_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)))) hh'
        exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
      have hwv : w a=actualChartDirection (y a) := by
        unfold w facetDirection
        rw [← hyz,div_self (norm_ne_zero_iff.mpr (actualChartDirection_nonzero _)),one_smul]
      have HE : actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y a) r (δ a)) (schwartzEmbed _ f)=
          actualFourierMultiplier (actualSmoothSymbol P (w a) r) (schwartzEmbed _ f) := by
        apply actualFourierMultiplier_congr
        intro ξ
        rw [hwv]
        change _*facetCutoff (r*(coneEps d*δ a*‖actualChartDirection (y a)‖*‖ξ‖))=_
        rw [hz,mul_zero,zero_mul,zero_mul,mul_zero,facetCutoff_one 0 (by norm_num),mul_one]
      rw [HE]
      filter_upwards [actualSmoothMultiplier_eq_physical P (w a) r hr (schwartzEmbed _ f),
        actualLineConv_congr_ae (w a) (actualSmoothKernel P r) (Lp.stronglyMeasurable (schwartzEmbed _ f)).measurable
          f.continuous.measurable (f.coeFn_toLp (p := 2) (by norm_num) volume)] with x hx hrep
      rw [hx,hrep]
      have H1 : ‖actualLineConv (w a) (actualSmoothKernel P r) f x‖ₑ≤
          ENNReal.ofReal B*(∫⁻ t : ℝ,ENNReal.ofReal (poissonEnvelope r t)*‖G (x-t•w a)‖ₑ) := by
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro t
        simp only [enorm_mul,mul_assoc]
        rw [← mul_assoc]
        have HB : ‖actualSmoothKernel P r t‖ₑ≤ENNReal.ofReal B*ENNReal.ofReal (poissonEnvelope r t) := by
          rw [← ofReal_norm,← ENNReal.ofReal_mul hB.le]
          exact ENNReal.ofReal_le_ofReal (hSingle r hr t)
        have HG : ‖f (x-t•w a)‖ₑ≤‖G (x-t•w a)‖ₑ := by rw [facetMajorant_enorm]; exact le_self_add
        exact mul_le_mul' HB HG
      refine H1.trans ((mul_le_mul_right (poissonEnvelope_line_bound (w a) r hr (facetMajorant_measurable f) x) _).trans ?_)
      rw [← mul_assoc,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul hB.le,mul_comm B 16]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

  have Hpt : (fun x=>actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) (schwartzEmbed _ f)) x)
        ≤ᵐ[volume] fun x=>ENNReal.ofReal (max A (16*B))*actualLabelPositive w g x := by
    filter_upwards [ae_all_iff.mpr H,ae_all_iff.mpr (fun a : Q=>actualLineMax_congr_ae (w a)
      (Lp.stronglyMeasurable g).measurable (facetMajorant_measurable f) hG.coeFn_toLp)] with x hx he
    apply iSup_le
    intro p
    exact (hx p).trans (by rw [← he p.1]; exact mul_le_mul_right (le_iSup (fun a : Q=>actualLineMax (w a) g x) p.1) _)
  refine (actualOutputLp_two_mono_ae Hpt).trans ?_
  rw [actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (facetUnion_bound hL hLower hc normal hn group w hw horth g) _).trans ?_
  have Hg : ENNReal.ofReal ‖g‖≤ENNReal.ofReal (1+facetBallConstant (d+1))*ENNReal.ofReal ‖schwartzEmbed _ f‖ := by
    rw [show g=hG.toLp G from rfl,Lp.norm_toLp,ENNReal.ofReal_toReal hG.eLpNorm_lt_top.ne]
    exact facetMajorant_L2_bound (by omega) f
  refine (mul_le_mul_right (mul_le_mul_right Hg _) _).trans ?_
  have hMax : 0≤ max A (16*B) := (hA.trans_le (le_max_left _ _)).le
  have hF : 0≤(F:ℝ)*L := mul_nonneg (Nat.cast_nonneg F) hL
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hMax,← ENNReal.ofReal_mul (mul_nonneg hMax hF)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  unfold K
  have HH : (F:ℝ)≤1+(F:ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right HH (show 0≤ max A (16*B)*L*(1+facetBallConstant (d+1)) by unfold facetBallConstant; positivity)]

end
end R411

end

/-! ## R411.MainFourIngredients -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

lemma facetDense_extend {n : ℕ} {Q : Type*} [Countable Q]
    (m : Q→ActualSymbol n) (K : ℝ) (hK : 0≤K)
    (h : ∀ f : 𝓢(DVec n,ℂ),actualOutputLp 2 (actualFamilyMax (fun a=>actualFourierMultiplier (m a) (schwartzEmbed n f)))≤
      ENNReal.ofReal K*ENNReal.ofReal ‖schwartzEmbed n f‖)
    (u : ActualL2 n) :
    actualOutputLp 2 (actualFamilyMax (fun a=>actualFourierMultiplier (m a) u))≤ENNReal.ofReal (2*K)*ENNReal.ofReal ‖u‖ := by
  by_cases hu : u=0
  · subst u
    have H (a : Q) : actualFourierMultiplier (m a) 0=0 := (actualFourierMultiplierLM (m a)).map_zero
    have he : actualFamilyMax (fun a=>actualFourierMultiplier (m a) 0)=ᵐ[volume] (fun _=>0) := by
      filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure (DVec n)))] with x hx
      unfold actualFamilyMax
      simp_rw [H]
      change (⨆ a : Q,‖(0:ActualL2 n) x‖ₑ)=0
      rw [hx]
      simp
    exact (actualOutputLp_two_mono_ae he.le).trans (by simp [actualOutputLp])
  · obtain ⟨G,hG⟩ : ∃ G : ℕ→𝓢(DVec n,ℂ), ∀ j,dist u (schwartzEmbed n (G j))< min (abelDelta j) ‖u‖ := by
      have h' (j : ℕ) : ∃ f : 𝓢(DVec n,ℂ),dist u (schwartzEmbed n f)< min (abelDelta j) ‖u‖ :=
        (Metric.denseRange_iff.mp (actualSchwartz_dense (n:=n))) u _ (lt_min (abelDelta_pos j) (norm_pos_iff.mpr hu))
      choose G hG using h'
      exact ⟨G,hG⟩
    let g (j : ℕ) := schwartzEmbed n (G j)
    have hg : Tendsto g atTop (nhds u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>by
        have H := (hG j).le.trans (min_le_left _ _)
        rw [dist_eq_norm,norm_sub_rev] at H
        exact H) abelDelta_tendsto
    have hgn (j : ℕ) : ‖g j‖≤2*‖u‖ := by
      have H := (hG j).le.trans (min_le_right _ _)
      rw [dist_eq_norm] at H
      have H' : ‖g j-u‖≤‖u‖ := by simpa only [norm_sub_rev (g j) u] using! H
      calc
        ‖g j‖ = ‖(g j-u)+u‖ := by rw [sub_add_cancel]
        _ ≤ ‖g j-u‖+‖u‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    apply actualCountableFamily_bound_closed (fun j a=>actualFourierMultiplier (m a) (g j))
      (fun a=>actualFourierMultiplier (m a) u) (fun a=>((actualFourierMultiplier_continuous (m a)).tendsto u).comp hg)
    intro j
    refine (h (G j)).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),mul_assoc,mul_left_comm]
    exact mul_le_mul_right (by exact (ENNReal.ofReal_le_ofReal (hgn j)).trans_eq (ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2))) _

/-- Actual DPP-type facet-switch receiver, with the explicit fixed smooth
radial cutoff. The spatial Schwartz/Poisson tube domination, genuine
full-dimensional centered maximal bound and actual lower-dimensional
hyperplane fiber lifting prove the exact receiver used in the original
paper. No analytic local inequality is an assumption. -/
theorem actualFacetSwitchLocalTheorem_proved (d F : ℕ) (P : ActualPositiveBandlimitedKernel) :
    ActualFacetSwitchLocalTheorem d F P facetRadialCutoff := by
  obtain ⟨K,hK,hS⟩ := actualFacetSwitch_schwartz d F P
  refine ⟨2*K,by positivity,?_⟩
  intro Q instQ M L hM hL hc hLower y z δ normal hy hδ hn hFac u
  let m (p : Q×PositiveRational) := actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)
  have H := facetDense_extend m (K*L) (by positivity)
    (hS M L hM hL hc hLower y z δ normal hδ hn hFac) u
  convert H using 2
  ring

/-- Three original main theorems jointly from four named external
classical theorem families. DPP analytic localization and all thin
Haar geometry are now internal. -/
theorem paper_R411_main_from_four_ingredients
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hW : ScalarHilbertWeakOne)
    (hHonzik : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  let hLine := paper_line_theorem_from_external_ingredients P facetRadialCutoff hKatz hGeom
    (fun d _ F=>actualFacetSwitchLocalTheorem_proved d F P) hW
  exact ⟨hLine,paper_mikhlin_from_geometry_Honzik
    (fun d hd=>actualMikhlinGeometricDensity_of_smooth (hGeom d hd)) hHonzik,
    paper_thin_from_actual_line hLine⟩

end
end R411

end

/-! ## R411.KatzLineBase -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def katzSlopeVec (t : ℝ) : DVec 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _=>t)

@[simp] lemma katzSlopeVec_apply (t : ℝ) (i : Fin 1) : katzSlopeVec t i=t := rfl

lemma katzSlopeVec_eq (x : DVec 1) : katzSlopeVec (x 0)=x := by
  apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  rw [hi]
  rfl

lemma katzSlopeNorm (x : DVec 1) : ‖x‖=|x 0| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_one,Real.norm_eq_abs]

lemma katzLineAverage_probability {n : ℕ} (v : DVec n) (r : ℝ) (f : DInput n) (x : DVec n) :
    actualLineAverage v r f x=∫⁻ t,‖f (x-t•v)‖ₑ ∂lineIntervalProbability r := by
  rw [lineIntervalProbability,lintegral_smul_measure,smul_eq_mul]
  rfl

lemma katzLineAverage_scale_pos {n : ℕ} (v : DVec n) {c r : ℝ} (hc : 0<c) (hr : 0<r)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    actualLineAverage (c•v) r f x=actualLineAverage v (c*r) f x := by
  have HM (y : ℝ) : Measurable (fun t : ℝ=>y*t) := measurable_const.mul measurable_id
  have hF : Measurable (fun t : ℝ=>‖f (x-t•v)‖ₑ) := hf.enorm.comp (by fun_prop)
  rw [katzLineAverage_probability,katzLineAverage_probability,← lineIntervalProbability_scale hr,← lineIntervalProbability_scale (mul_pos hc hr)]
  rw [lintegral_map (show Measurable (fun t : ℝ=>‖f (x-t•(c•v))‖ₑ) from hf.enorm.comp (by fun_prop)) (HM r),lintegral_map hF (HM (c*r))]
  apply lintegral_congr
  intro t
  congr 2
  module

lemma katzLineAverage_neg {n : ℕ} (v : DVec n) (r : ℝ) {f : DInput n} (hf : Measurable f)
    (x : DVec n) : actualLineAverage (-v) r f x=actualLineAverage v r f x := by
  unfold actualLineAverage
  congr 1
  have hM : Measurable (fun t : ℝ=>‖f (x-t•v)‖ₑ) := hf.enorm.comp (by fun_prop)
  have hE : (Neg.neg : ℝ→ℝ) ⁻¹' Icc (-r) r=Icc (-r) r := by ext t; simp [mem_Icc]
  have HM := (Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (measurableSet_Icc (a:=-r) (b:=r))
  rw [hE] at HM
  rw [← HM.lintegral_comp hM]
  simp [smul_neg,neg_smul]

lemma katzLineMax_scale_pos {n : ℕ} (v : DVec n) {c : ℝ} (hc : 0<c) {f : DInput n}
    (hf : Measurable f) (x : DVec n) : actualLineMax (c•v) f x=actualLineMax v f x := by
  apply le_antisymm
  · apply iSup_le
    intro r
    rw [katzLineAverage_scale_pos v hc r.property hf]
    exact le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage v r.val f x) ⟨c*r.val,mul_pos hc r.property⟩
  · apply iSup_le
    intro r
    have H := le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage (c•v) r.val f x) ⟨r.val/c,div_pos r.property hc⟩
    rw [katzLineAverage_scale_pos v hc (div_pos r.property hc) hf,show c*(r.val/c)=r.val by field_simp [hc.ne']] at H
    exact H

lemma katzLineMax_neg {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    (x : DVec n) : actualLineMax (-v) f x=actualLineMax v f x := by
  unfold actualLineMax
  simp_rw [katzLineAverage_neg v _ hf x]

lemma katzLineMax_scale {n : ℕ} (v : DVec n) {c : ℝ} (hc : c≠0) {f : DInput n}
    (hf : Measurable f) (x : DVec n) : actualLineMax (c•v) f x=actualLineMax v f x := by
  rcases lt_or_gt_of_ne hc with h|h
  · rw [show c•v=(-c)•(-v) by simp, katzLineMax_scale_pos _ (neg_pos.mpr h) hf,katzLineMax_neg v hf]
  · exact katzLineMax_scale_pos v h hf x

theorem katzLineBound_one (M : ℝ) : ActualPositiveLineBound 1 M 9 := by
  intro Q instQ hc v hv u
  let w := katzSlopeVec 1
  have H (a : Q) : v a=v a 0•w := by
    apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    rw [hi]
    simp [w]
  have hne (a : Q) : v a 0≠0 := by
    intro h
    exact hv a (by rw [H a,h,zero_smul])
  have hU : actualOutputLp 2 (actualLabelLineMax v u)≤actualOutputLp 2 (actualLineMax w u) := by
    apply actualOutputLp_two_mono
    intro x
    apply iSup_le
    intro a
    rw [H a,katzLineMax_scale w (hne a) (Lp.stronglyMeasurable u).measurable]
  refine hU.trans ?_
  have HH := actualLineMax_square_bound w (Lp.stronglyMeasurable u).measurable
  rw [← actualOutputLp_two_square,← actualL2_norm_sq_energy] at HH
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : 0<(2:ℝ)),ENNReal.rpow_ofNat,ENNReal.rpow_ofNat,mul_pow,← ENNReal.ofReal_pow (norm_nonneg _)]
  exact HH.trans (mul_le_mul_left (by norm_num) _)

end
end R411

end

/-! ## R411.KatzCell -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def katzInterval (a b : ℝ) : Set (DVec 1) := {y | y 0∈Icc a b}

lemma katzEval_eq (ξ : DVec 2) (y : DVec 1) :
    actualChartEval ξ y=ξ 0+ξ 1*y 0 := by
  unfold actualChartEval
  simp [Fin.sum_univ_one]

lemma katzInterval_interior_bounds {a b : ℝ} {x : DVec 1} (hx : x∈interior (katzInterval a b)) :
    a≤x 0 ∧ x 0≤b := show x∈katzInterval a b from interior_subset hx

lemma katzCross_exists_zero {a b : ℝ} {ξ : DVec 2} (h : ξ∈actualCrossMask (katzInterval a b)) :
    ∃ t : ℝ,a<t ∧ t<b ∧ ξ 0+ξ 1*t=0 ∧ ξ 1≠0 := by
  rcases h with ⟨x,hx,y,hy,hneg,hpos⟩
  rw [katzEval_eq] at hneg hpos
  have hx' := katzInterval_interior_bounds hx
  have hy' := katzInterval_interior_bounds hy
  have hξ : ξ 1≠0 := by intro h; simp [h] at hneg hpos; linarith
  let t := -(ξ 0)/(ξ 1)
  have ht : ξ 0+ξ 1*t=0 := by unfold t; field_simp [hξ] <;> ring
  refine ⟨t,?_,?_,ht,hξ⟩
  · rcases lt_or_gt_of_ne hξ with hξn|hξp
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonpos_left (H.trans hy'.1) hξn.le
      linarith
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonneg_left (H.trans hx'.1) hξp.le
      linarith
  · rcases lt_or_gt_of_ne hξ with hξn|hξp
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonpos_left (hx'.2.trans H) hξn.le
      linarith
    · apply lt_of_not_ge
      intro H
      have hM := mul_le_mul_of_nonneg_left (hy'.2.trans H) hξp.le
      linarith

lemma katzCross_disjoint (a b c : ℝ) :
    Disjoint (actualCrossMask (katzInterval a b)) (actualCrossMask (katzInterval b c)) := by
  rw [Set.disjoint_left]
  intro ξ h1 h2
  obtain ⟨t,ht1,ht2,hz,hn⟩ := katzCross_exists_zero h1
  obtain ⟨s,hs1,hs2,hsz,_⟩ := katzCross_exists_zero h2
  have HE : ξ 1*(t-s)=0 := by linarith
  have H := (mul_eq_zero.mp HE).resolve_left hn
  linarith

def katzComparison (a b : ℝ) (y : DVec 1) : DVec 1 :=
  katzSlopeVec (if y 0-a≤b-y 0 then a else b)

lemma katzComparison_dist {a b : ℝ} {y : DVec 1} (hy : y 0∈Icc a b) :
    ‖y-katzComparison a b y‖=min (y 0-a) (b-y 0) := by
  rw [katzSlopeNorm]
  unfold katzComparison
  simp only [PiLp.sub_apply,katzSlopeVec_apply]
  split_ifs with h
  · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr hy.1)]
  · rw [min_eq_right (le_of_not_ge h),abs_of_nonpos (sub_nonpos.mpr hy.2)]
    ring

lemma katzInterval_ball {a b : ℝ} {y : DVec 1} (hy : y 0∈Icc a b) :
    ball y (min 1 ‖y-katzComparison a b y‖)⊆interior (katzInterval a b) := by
  intro x hx
  rw [mem_ball,dist_eq_norm,katzSlopeNorm,katzComparison_dist hy] at hx
  have Habs : |x 0-y 0|< min (y 0-a) (b-y 0) := hx.trans_le (min_le_right _ _)
  have H1 : a<x 0 := by linarith [((abs_lt.mp (Habs.trans_le (min_le_left _ _))).1)]
  have H2 : x 0<b := by linarith [((abs_lt.mp (Habs.trans_le (min_le_right _ _))).2)]
  let U := {v : DVec 1|a<v 0 ∧ v 0<b}
  have hU : IsOpen U := (isOpen_lt continuous_const ((continuous_apply (0:Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous)).inter (isOpen_lt ((continuous_apply (0:Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous) continuous_const)
  have hsub : U⊆katzInterval a b := fun v hv=>⟨hv.1.le,hv.2.le⟩
  exact interior_maximal hsub hU ⟨H1,H2⟩

def katzNormal (a : ℝ) : DVec 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm (Fin.cons (-a) (fun _=>1))

lemma katzNormal_nonzero (a : ℝ) : katzNormal a≠0 := by
  intro h
  have H := congrArg (fun x : DVec 2=>x 1) h
  change (1:ℝ)=0 at H
  norm_num at H

lemma katzNormal_orth (a : ℝ) : inner ℝ (katzNormal a) (actualChartDirection (katzSlopeVec a))=0 := by
  rw [← actualChartEval_eq_inner,katzEval_eq]
  change -a+1*a=0
  ring

theorem katzLocalCell_bound (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (a b : ℝ) (y : Q→DVec 1)
    (hy : ∀ q,y q 0∈Icc a b) (hy1 : ∀ q,|y q 0|≤1) (u : ActualL2 2),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (y p.1)) (p.2.val:ℝ))
          (actualFourierProjection (actualCrossMask (katzInterval a b))ᶜ (actualCrossMask_open _).measurableSet.compl u)))≤
        ENNReal.ofReal C*ENNReal.ofReal ‖u‖ := by
  obtain ⟨K,hK,hFac⟩ := actualFacetSwitchLocalTheorem_proved 1 2 P
  refine ⟨9*K,by positivity,?_⟩
  intro Q instQ a b y hy hy1 u
  let C := katzInterval a b
  let z (q : Q) := katzComparison a b (y q)
  let δ (q : Q) := min 1 ‖y q-z q‖
  let normal : Fin 2→DVec 2 := Fin.cases (katzNormal a) (fun _=>katzNormal b)
  have hn (j : Fin 2) : normal j≠0 := by fin_cases j <;> exact katzNormal_nonzero _
  have horth (q : Q) : ∃ j : Fin 2,inner ℝ (normal j) (actualChartDirection (z q))=0 := by
    unfold z katzComparison
    split_ifs with h
    · exact ⟨0,katzNormal_orth a⟩
    · exact ⟨1,katzNormal_orth b⟩
  have hy2 (q : Q) (j : Fin 1) : |y q j|≤2 := by
    rw [show j=0 from Subsingleton.elim _ _]
    linarith [hy1 q]
  let v := actualFourierProjection (actualCrossMask C)ᶜ (actualCrossMask_open _).measurableSet.compl u
  have H (p : Q×PositiveRational) :
      actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (y p.1)) (p.2.val:ℝ)) v=
        actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) v := by
    by_cases h : 0<δ p.1
    · exact actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open _).measurableSet
        (Eventually.of_forall (fun ξ hξ=>actualSmoothLow_off_cross P facetRadialCutoff.toActualLowCutoff (by exact_mod_cast p.2.property)
          (hy2 p.1) h (min_le_left _ _) le_rfl (katzInterval_ball (hy p.1)) ξ hξ)) u
    · have h0 : δ p.1=0 := le_antisymm (le_of_not_gt h) (by dsimp [δ]; positivity)
      rw [h0]
      apply actualFourierMultiplier_congr
      intro ξ
      exact (actualSmoothLow_zero P facetRadialCutoff.toActualLowCutoff _ _ ξ).symm
  change actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (y p.1)) (p.2.val:ℝ)) v))≤_
  simp_rw [H]
  have HM : 1≤(Fintype.card Q:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card Q)]
  have HB := hFac ((Fintype.card Q:ℝ)+1) 9 HM (by norm_num) (by linarith)
    (katzLineBound_one _) y z δ normal hy2 (fun _=>rfl) hn horth v
  refine HB.trans ?_
  rw [mul_comm K 9]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  simpa [v,actualFourierProjection,actualMaskSymbol] using! actualFourierMultiplier_norm_le
    (actualMaskSymbol (actualCrossMask C)ᶜ (actualCrossMask_open _).measurableSet.compl) u

end
end R411

end

/-! ## R411.KatzPartition -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

/-- Exact balanced partition of any finite REAL slope set by a true scalar
threshold. Cardinal budget two^J is retained on each side. -/
lemma katzSplit_real_finset (S : Finset ℝ) (k : ℕ) (hk : 0<k)
    (hlo : k<S.card) (hhi : S.card≤2*k) :
    ∃ b : ℝ,b∈S ∧ (S.filter fun t=>t≤b).card≤k ∧ (S.filter fun t=>b<t).card≤k := by
  let e := S.orderIsoOfFin (rfl : S.card=S.card)
  let i : Fin S.card := ⟨k-1,by omega⟩
  let b := (e i).val
  refine ⟨b,(e i).property,?_⟩
  let A := S.filter fun t=>t≤b
  let B := S.filter fun t=>b<t
  have hA (x : A) : (e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).val<k := by
    have h := (Finset.mem_filter.mp x.property).2
    have hh : (⟨x.val,(Finset.mem_filter.mp x.property).1⟩:S)≤e i := h
    have HH := e.symm.monotone hh
    rw [e.symm_apply_apply] at HH
    change (e.symm _).val≤k-1 at HH
    omega
  have hB (x : B) : k≤(e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).val := by
    have h := (Finset.mem_filter.mp x.property).2
    have hh : e i<(⟨x.val,(Finset.mem_filter.mp x.property).1⟩:S) := h
    have HH := e.symm.strictMono hh
    rw [e.symm_apply_apply] at HH
    change k-1 < (e.symm _).val at HH
    omega
  let f (x : A) : Fin k := ⟨_,hA x⟩
  let g (x : B) : Fin k := ⟨(e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).val-k,by have := hB x; have := (e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩).isLt; omega⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have H := congrArg Fin.val h
    have HE : e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩=e.symm ⟨y.val,(Finset.mem_filter.mp y.property).1⟩ := Fin.ext H
    exact congrArg (fun p : S=>p.val) (e.symm.injective HE)
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    have H := congrArg Fin.val h
    have HE : e.symm ⟨x.val,(Finset.mem_filter.mp x.property).1⟩=e.symm ⟨y.val,(Finset.mem_filter.mp y.property).1⟩ := Fin.ext (by
      have H1 := hB x
      have H2 := hB y
      change _-k=_-k at H
      omega)
    exact congrArg (fun p : S=>p.val) (e.symm.injective HE)
  exact ⟨by simpa using! Fintype.card_le_of_injective f hf,by simpa using! Fintype.card_le_of_injective g hg⟩

end
end R411

end

/-! ## R411.KatzRecursive -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000

def katzPosMax (P : ActualPositiveBandlimitedKernel) (S : Finset ℝ) (u : ActualL2 2) : DVec 2→ℝ≥0∞ :=
  actualFamilyMax (fun p : S×PositiveRational=>actualFourierMultiplier
    (actualSmoothSymbol P (actualChartDirection (katzSlopeVec p.1.val)) (p.2.val:ℝ)) u)

lemma katzPosMax_measurable (P : ActualPositiveBandlimitedKernel) (S : Finset ℝ) (u : ActualL2 2) :
    Measurable (katzPosMax P S u) := actualFamilyMax_measurable _

lemma katzProjection_pair_energy {A B : Set (DVec 2)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) (u : ActualL2 2) :
    ‖actualFourierProjection A hA u‖^2+‖actualFourierProjection B hB u‖^2≤‖u‖^2 := by
  let V : Bool→Set (DVec 2) := fun i=>if i then A else B
  have hV (i : Bool) : MeasurableSet (V i) := by cases i <;> simp [V,hA,hB]
  have hc (ξ : DVec 2) : (Finset.univ.filter fun i : Bool=>ξ∈V i).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    cases i <;> cases j <;> simp_all [V,Set.disjoint_left.mp hd]
  have H := actual_physical_path_level_energy V hV (fun i=>[i]) (fun i=>by simp) u 1 hc
  simpa [Fintype.sum_bool,actualFourierPath,V] using! H

lemma katzOutputMax_square {f g : DVec 2→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (actualOutputLp 2 (fun x=>max (f x) (g x)))^2≤
      (actualOutputLp 2 f)^2+(actualOutputLp 2 g)^2 := by
  rw [actualOutputLp_two_square,actualOutputLp_two_square,actualOutputLp_two_square,← lintegral_add_left (hf.pow_const 2)]
  apply lintegral_mono
  intro x
  dsimp only
  rcases le_total (f x) (g x) with h|h
  · rw [max_eq_right h]; exact le_add_left le_rfl
  · rw [max_eq_left h]; exact le_self_add

lemma katzOutputMax_le_sum {f g : DVec 2→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    actualOutputLp 2 (fun x=>max (f x) (g x))≤actualOutputLp 2 f+actualOutputLp 2 g :=
  (actualOutputLp_two_mono (fun x=>max_le (le_self_add) (le_add_left le_rfl))).trans
    (actualOutputLp_two_add hf.aemeasurable hg.aemeasurable)

lemma katzPosMax_subadd_split (P : ActualPositiveBandlimitedKernel) (S : Finset ℝ) (b : ℝ)
    (A B : ActualL2 2) (C D : ActualL2 2) (u : ActualL2 2)
    (hAB : A+B=u) (hCD : C+D=u) :
    katzPosMax P S u ≤ᵐ[volume] fun x=>
      max (katzPosMax P (S.filter fun t=>t≤b) A x) (katzPosMax P (S.filter fun t=>b<t) C x)+
      max (katzPosMax P (S.filter fun t=>t≤b) B x) (katzPosMax P (S.filter fun t=>b<t) D x) := by
  let m (p : S×PositiveRational) := actualSmoothSymbol P (actualChartDirection (katzSlopeVec p.1.val)) (p.2.val:ℝ)
  have h1 (p : S×PositiveRational) :
      ∀ᵐ x : DVec 2 ∂volume,‖actualFourierMultiplier (m p) u x‖ₑ≤
        ‖actualFourierMultiplier (m p) A x‖ₑ+‖actualFourierMultiplier (m p) B x‖ₑ := by
    rw [← hAB,actualFourierMultiplier_add]
    filter_upwards [Lp.coeFn_add (actualFourierMultiplier (m p) A) (actualFourierMultiplier (m p) B)] with x hx
    rw [hx]
    exact enorm_add_le _ _
  have h2 (p : S×PositiveRational) :
      ∀ᵐ x : DVec 2 ∂volume,‖actualFourierMultiplier (m p) u x‖ₑ≤
        ‖actualFourierMultiplier (m p) C x‖ₑ+‖actualFourierMultiplier (m p) D x‖ₑ := by
    rw [← hCD,actualFourierMultiplier_add]
    filter_upwards [Lp.coeFn_add (actualFourierMultiplier (m p) C) (actualFourierMultiplier (m p) D)] with x hx
    rw [hx]
    exact enorm_add_le _ _
  filter_upwards [ae_all_iff.mpr h1,ae_all_iff.mpr h2] with x hx1 hx2
  apply iSup_le
  intro p
  by_cases h : p.1.val≤b
  · let p' : (S.filter fun t=>t≤b)×PositiveRational := (⟨p.1.val,Finset.mem_filter.mpr ⟨p.1.property,h⟩⟩,p.2)
    have HA : ‖actualFourierMultiplier (m p) A x‖ₑ≤katzPosMax P (S.filter fun t=>t≤b) A x :=
      le_iSup (fun q : (S.filter fun t=>t≤b)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) A x‖ₑ) p'
    have HB : ‖actualFourierMultiplier (m p) B x‖ₑ≤katzPosMax P (S.filter fun t=>t≤b) B x :=
      le_iSup (fun q : (S.filter fun t=>t≤b)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) B x‖ₑ) p'
    exact (hx1 p).trans (add_le_add (HA.trans (le_max_left _ _)) (HB.trans (le_max_left _ _)))
  · let p' : (S.filter fun t=>b<t)×PositiveRational := (⟨p.1.val,Finset.mem_filter.mpr ⟨p.1.property,lt_of_not_ge h⟩⟩,p.2)
    have HC : ‖actualFourierMultiplier (m p) C x‖ₑ≤katzPosMax P (S.filter fun t=>b<t) C x :=
      le_iSup (fun q : (S.filter fun t=>b<t)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) C x‖ₑ) p'
    have HD : ‖actualFourierMultiplier (m p) D x‖ₑ≤katzPosMax P (S.filter fun t=>b<t) D x :=
      le_iSup (fun q : (S.filter fun t=>b<t)×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec q.1.val)) (q.2.val:ℝ)) D x‖ₑ) p'
    exact (hx2 p).trans (add_le_add (HC.trans (le_max_right _ _)) (HD.trans (le_max_right _ _)))

theorem katzPosMax_log_depth (P : ActualPositiveBandlimitedKernel) :
    ∃ C : ℝ,0<C ∧ ∀ J : ℕ,∀ S : Finset ℝ,S.card≤2^J→(∀ x∈S,|x|≤1)→
      ∀ u : ActualL2 2,actualOutputLp 2 (katzPosMax P S u)≤ENNReal.ofReal (C*(J+1))*ENNReal.ofReal ‖u‖ := by
  obtain ⟨A,hA,hCell⟩ := katzLocalCell_bound P
  obtain ⟨B,hB,hSingle⟩ := actualSmoothKindLabel_crude P
  let C := 2*A+B
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro J
  induction J with
  | zero =>
    intro S hc hs u
    have H := hSingle (B:=1) (fun a : S=>actualChartDirection (katzSlopeVec a.val))
      (fun a=>actualChartDirection_nonzero _) (by simpa using! hc) false u
    simp [Real.sqrt_one,actualSmoothKindSymbol,katzPosMax] at H ⊢
    exact H.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)) _)
  | succ J IH =>
    intro S hc hs u
    by_cases hSmall : S.card≤2^J
    · refine (IH S hSmall hs u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      push_cast
      linarith
    · have hhi : S.card≤2*2^J := by rw [pow_succ,mul_comm] at hc; exact hc
      obtain ⟨b,hb,hcL,hcR⟩ := katzSplit_real_finset S (2^J) (by positivity) (lt_of_not_ge hSmall) hhi
      let S₁ := S.filter fun t=>t≤b
      let S₂ := S.filter fun t=>b<t
      let P₁ := actualCrossMask (katzInterval (-1) b)
      let P₂ := actualCrossMask (katzInterval b 1)
      let g₁ := actualFourierProjection P₁ (actualCrossMask_open _).measurableSet u
      let g₂ := actualFourierProjection P₂ (actualCrossMask_open _).measurableSet u
      let h₁ := actualFourierProjection P₁ᶜ (actualCrossMask_open _).measurableSet.compl u
      let h₂ := actualFourierProjection P₂ᶜ (actualCrossMask_open _).measurableSet.compl u
      have hsum1 : g₁+h₁=u := by
        rw [show h₁=u-g₁ from actualFourierProjection_complement _ _ _]
        abel
      have hsum2 : g₂+h₂=u := by
        rw [show h₂=u-g₂ from actualFourierProjection_complement _ _ _]
        abel
      have hPenergy : ‖g₁‖^2+‖g₂‖^2≤‖u‖^2 :=
        katzProjection_pair_energy _ _ (katzCross_disjoint (-1) b 1) u
      let G₁ := katzPosMax P S₁ g₁
      let G₂ := katzPosMax P S₂ g₂
      let H₁ := katzPosMax P S₁ h₁
      let H₂ := katzPosMax P S₂ h₂
      have HG₁ := IH S₁ hcL (fun x hx=>hs x (Finset.mem_filter.mp hx).1) g₁
      have HG₂ := IH S₂ hcR (fun x hx=>hs x (Finset.mem_filter.mp hx).1) g₂
      have HH₁ : actualOutputLp 2 H₁≤ENNReal.ofReal A*ENNReal.ofReal ‖u‖ :=
        hCell (-1) b (fun x : S₁=>katzSlopeVec x.val) (fun x=>⟨(abs_le.mp (hs x.val (Finset.mem_filter.mp x.property).1)).1,(Finset.mem_filter.mp x.property).2⟩)
          (fun x=>hs x.val (Finset.mem_filter.mp x.property).1) u
      have HH₂ : actualOutputLp 2 H₂≤ENNReal.ofReal A*ENNReal.ofReal ‖u‖ :=
        hCell b 1 (fun x : S₂=>katzSlopeVec x.val) (fun x=>⟨((Finset.mem_filter.mp x.property).2).le,(abs_le.mp (hs x.val (Finset.mem_filter.mp x.property).1)).2⟩)
          (fun x=>hs x.val (Finset.mem_filter.mp x.property).1) u
      have hGmax : actualOutputLp 2 (fun x=>max (G₁ x) (G₂ x))≤ENNReal.ofReal (C*(J+1))*ENNReal.ofReal ‖u‖ := by
        have H := katzOutputMax_square (katzPosMax_measurable P S₁ g₁) (katzPosMax_measurable P S₂ g₂)
        have hCj : 0≤C*(J+1) := by positivity
        have H1 := pow_le_pow_left HG₁ 2
        have H2 := pow_le_pow_left HG₂ 2
        change (actualOutputLp 2 G₁)^2≤_ at H1
        change (actualOutputLp 2 G₂)^2≤_ at H2
        rw [← ENNReal.rpow_le_rpow_iff (by norm_num : 0<(2:ℝ)),ENNReal.rpow_ofNat,ENNReal.rpow_ofNat]
        refine H.trans ((add_le_add H1 H2).trans ?_)
        simp only [mul_pow,← mul_add]
        rw [← ENNReal.ofReal_pow (norm_nonneg g₁),← ENNReal.ofReal_pow (norm_nonneg g₂),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),← ENNReal.ofReal_pow (norm_nonneg u)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hPenergy) _
      have hHmax : actualOutputLp 2 (fun x=>max (H₁ x) (H₂ x))≤
          ENNReal.ofReal (2*A)*ENNReal.ofReal ‖u‖ := by
        refine (katzOutputMax_le_sum (katzPosMax_measurable P S₁ h₁) (katzPosMax_measurable P S₂ h₂)).trans ((add_le_add HH₁ HH₂).trans_eq ?_)
        rw [← add_mul,← ENNReal.ofReal_add hA.le hA.le,show A+A=2*A by ring]
      refine (actualOutputLp_two_mono_ae (katzPosMax_subadd_split P S b g₁ h₁ g₂ h₂ u hsum1 hsum2)).trans ?_
      refine (actualOutputLp_two_add ((katzPosMax_measurable P S₁ g₁).max (katzPosMax_measurable P S₂ g₂)).aemeasurable
        ((katzPosMax_measurable P S₁ h₁).max (katzPosMax_measurable P S₂ h₂)).aemeasurable).trans ?_
      refine (add_le_add hGmax hHmax).trans ?_
      rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      push_cast
      dsimp [C]
      linarith

end
end R411

end

/-! ## R411.KatzGlobal -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

lemma katzDepth_log (q : ℝ) (hq : 1≤q) :
    ∃ J : ℕ,q≤(2:ℝ)^J ∧ (J:ℝ)+1≤(3/Real.log 2)*Real.log (2+q) := by
  have hEx : ∃ j : ℕ,q≤(2:ℝ)^j := by
    obtain ⟨j,h⟩ := pow_unbounded_of_one_lt q (show 1<(2:ℝ) by norm_num)
    exact ⟨j,h.le⟩
  let J := Nat.find hEx
  have hJ := Nat.find_spec hEx
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2≤Real.log (2+q) := Real.log_le_log (by norm_num) (by linarith)
  have hqL : Real.log q≤Real.log (2+q) := Real.log_le_log (by linarith) (by linarith)
  refine ⟨J,hJ,?_⟩
  by_cases h0 : J=0
  · rw [h0,Nat.cast_zero,zero_add]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hl).mpr (by linarith)
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin := lt_of_not_ge (Nat.find_min hEx (show k<J by omega))
    have hlog := Real.log_lt_log (show 0<(2:ℝ)^k by positivity) hmin
    rw [Real.log_pow] at hlog
    rw [hk,Nat.cast_succ,div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).mpr
    nlinarith

def ActualKatzSmoothChart (P : ActualPositiveBandlimitedKernel) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (y : Q→DVec 1),(∀ a j,|y a j|≤1)→∀ u : ActualL2 2,
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol false P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
      ENNReal.ofReal (C*Real.log (2+q))*ENNReal.ofReal ‖u‖

theorem actualKatzSmoothChart_proved (P : ActualPositiveBandlimitedKernel) : ActualKatzSmoothChart P := by
  obtain ⟨C,hC,hB⟩ := katzPosMax_log_depth P
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C*(3/Real.log 2),by positivity,?_⟩
  intro Q instQ q hq hc y hy u
  let S := Finset.univ.image (fun a : Q=>y a 0)
  have hS : (S.card:ℝ)≤q := (by exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ) : _≤(Fintype.card Q:ℝ)).trans hc
  have hSbound (t : ℝ) (ht : t∈S) : |t|≤1 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact hy a 0
  have H : actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothKindSymbol false P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
      actualOutputLp 2 (katzPosMax P S u) := by
    apply actualOutputLp_two_mono
    intro x
    apply iSup_le
    intro p
    let p' : S×PositiveRational := (⟨y p.1 0,by exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,rfl⟩⟩,p.2)
    have H' := le_iSup (fun p : S×PositiveRational=>‖actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection (katzSlopeVec p.1.val)) (p.2.val:ℝ)) u x‖ₑ) p'
    simpa [p',katzSlopeVec_eq,actualSmoothKindSymbol] using! H'
  obtain ⟨J,hJ,hJ'⟩ := katzDepth_log q hq
  have hcJ : S.card≤2^J := by exact_mod_cast hS.trans hJ
  refine H.trans ((hB J S hcJ hSbound u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hJ' hC.le

def ActualKatzSmoothGlobal (P : ActualPositiveBandlimitedKernel) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (v : Q→DVec 2),(∀ a,v a≠0)→∀ u : ActualL2 2,
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)) u))≤
      ENNReal.ofReal (C*Real.log (2+q))*ENNReal.ofReal ‖u‖

theorem actualKatzSmoothGlobal_proved (P : ActualPositiveBandlimitedKernel) : ActualKatzSmoothGlobal P := by
  obtain ⟨C,hC,hBound⟩ := actualKatzSmoothChart_proved P
  refine ⟨Real.sqrt 2*C,by positivity,?_⟩
  intro Q instQ q hq hc v hv u
  have H (a : Q) := actualChartNormalize_exists (d:=1) (v a) (hv a)
  choose group c hc₀ y hy heq using H
  let K := C*Real.log (2+q)
  have hK : 0≤K := mul_nonneg hC.le (Real.log_nonneg (by linarith))
  let m (p : Q×PositiveRational) := actualSmoothKindSymbol false P (v p.1) (p.2.val:ℝ)
  have hLocal (i : Fin 2) (w : ActualL2 2) :
      actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖w‖ := by
    let Q' := {a : Q //group a=i}
    let T (p : Q'×PositiveRational) :=
      actualSmoothKindSymbol false P (actualChartDirection (y p.1.val)) (|c p.1.val| *(p.2.val:ℝ))
    have hcNat : Fintype.card Q'≤Fintype.card Q := Fintype.card_subtype_le _
    have hc' : (Fintype.card Q':ℝ)≤q := (show (Fintype.card Q':ℝ)≤Fintype.card Q by exact_mod_cast hcNat).trans hc
    have hT (z : ActualL2 2) :
      actualOutputLp 2 (actualFamilyMax (fun p=>actualFourierMultiplier (T p) z))≤ENNReal.ofReal K*ENNReal.ofReal ‖z‖ :=
      actualSmoothKind_arbitrary_radii_from_rat P false (fun a : Q'=>actualChartDirection (y a.val))
        (fun a=>actualChartDirection_nonzero _) z (fun p=>|c p.1.val| *(p.2.val:ℝ))
        (fun p=>mul_pos (abs_pos.mpr (hc₀ p.1.val)) (by exact_mod_cast p.2.property)) _
        (hBound q hq hc' (fun a=>y a.val) (fun a=>hy a.val) z)
    let U (p : Q'×PositiveRational) := actualPulledSymbol (actualChartSwap i) (T p)
    have hU := actual_symbol_family_coordinate_bound_L2 (actualChartSwap i) T K hK hT w
    let f (p : {p : Q×PositiveRational //group p.1=i}) : Q'×PositiveRational := (⟨p.val.1,p.property⟩,p.val.2)
    have hSym (p : {p : Q×PositiveRational //group p.1=i}) :
      ∀ ξ,(m p.val).m ξ=(U (f p)).m ξ := by
      intro ξ
      have hv' : actualChartSwap i (v p.val.1)=c p.val.1•actualChartDirection (y p.val.1) := by
        simpa only [p.property] using! heq p.val.1
      have hInner : inner ℝ ξ (v p.val.1)=inner ℝ (actualChartSwap i ξ)
          (c p.val.1•actualChartDirection (y p.val.1)) := by
        rw [← hv',actualChartSwap_inner]
      have H₀ : (actualSmoothKindSymbol false P (v p.val.1) (p.val.2.val:ℝ)).m ξ=
          (actualSmoothKindSymbol false P (c p.val.1•actualChartDirection (y p.val.1)) (p.val.2.val:ℝ)).m (actualChartSwap i ξ) := by
        change actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ ξ (v p.val.1))=
            actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))
        rw [hInner]
      unfold m U T f
      rw [H₀]
      simpa using! actualSmoothKind_scale_symbol P false (actualChartDirection (y p.val.1)) (c p.val.1) (p.val.2.val:ℝ)
        (hc₀ p.val.1) (actualChartSwap i ξ)
    have hMul (p : {p : Q×PositiveRational //group p.1=i}) :
        actualFourierMultiplier (m p.val) w=actualFourierMultiplier (U (f p)) w :=
      actualFourierMultiplier_congr (hSym p) w
    simp_rw [hMul]
    refine (actualOutputLp_two_mono (fun x=>?_)).trans hU
    apply iSup_le
    intro p
    exact le_iSup (fun p : Q'×PositiveRational=>‖actualFourierMultiplier (U p) w x‖ₑ) (f p)
  have H := actualCountableFamily_union_L2 (fun p : Q×PositiveRational=>group p.1) m K hK hLocal u
  have hh : actualFamilyMax (fun p : Q×PositiveRational=>actualFourierMultiplier (m p) u) = (fun x=>⨆ p : Q×PositiveRational, ‖actualFourierMultiplier (m p) u x‖ₑ) := by
    funext x
    rfl
  change actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>actualFourierMultiplier (m p) u)) ≤ _
  rw [hh]
  simpa [K,Fintype.card_fin,mul_assoc] using H

/-- Fully internal actual planar Katz O(log(2+N)) positive line maximal
estimate, using a finite rank bisection of actual slopes and disjoint
frequency crossing sectors. Every input is the actual completed L². -/
theorem actualKatzPlanarBound_proved : ActualKatzPlanarBound := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  obtain ⟨A,hA,hG⟩ := actualKatzSmoothGlobal_proved P
  obtain ⟨B,hB,hRec⟩ := actualLabelLineMax_smooth_receiver P
  refine ⟨B*A,by positivity,?_⟩
  intro M hM Q instQ hc v hv u
  refine (hRec v hv u).trans (mul_le_mul_right (hG M hM hc v hv (actualMagnitudeLp u)) _ |>.trans_eq ?_)
  rw [actualMagnitudeLp_norm,← mul_assoc,← ENNReal.ofReal_mul hB.le]
  congr 1
  ring

theorem paper_R411_main_from_three_ingredients
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hW : ScalarHilbertWeakOne)
    (hHonzik : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems :=
  paper_R411_main_from_four_ingredients actualKatzPlanarBound_proved hGeom hW hHonzik

end
end R411

end

/-! ## R411.ScalarHilbertL2 -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def scalarLineEmbedding : ℝ→ₗᵢ[ℝ] DVec 1 where
  toFun := katzSlopeVec
  map_add' a b := by apply (EuclideanSpace.equiv (Fin 1) ℝ).injective; funext i; rfl
  map_smul' a b := by apply (EuclideanSpace.equiv (Fin 1) ℝ).injective; funext i; rfl
  norm_map' a := by change ‖katzSlopeVec a‖=‖a‖; rw [katzSlopeNorm,katzSlopeVec_apply,Real.norm_eq_abs]

def scalarLineEquiv : ℝ ≃ₗᵢ[ℝ] DVec 1 :=
  LinearIsometryEquiv.ofSurjective scalarLineEmbedding (fun x=>⟨x 0,katzSlopeVec_eq x⟩)

lemma scalarLineEquiv_measure : MeasurePreserving scalarLineEquiv volume volume :=
  scalarLineEquiv.measurePreserving

lemma scalarLineEquiv_apply (x : ℝ) : scalarLineEquiv x=katzSlopeVec x := rfl

lemma scalarHilbertStar_pullback (f : ℝ→ℂ) (x : ℝ) :
    actualHilbertMaxTrunc (scalarLineEquiv 1) (f ∘ scalarLineEquiv.symm) (scalarLineEquiv x)=scalarHilbertStar f x := by
  unfold actualHilbertMaxTrunc scalarHilbertStar
  congr 1
  funext r
  rw [actualHilbertTrunc_eq_conv]
  congr 1
  unfold actualLineConv
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  change f (scalarLineEquiv.symm (scalarLineEquiv x-t•scalarLineEquiv 1))=f (x-t)
  rw [← map_smul,← map_sub,LinearIsometryEquiv.symm_apply_apply]
  simp [smul_eq_mul]

theorem scalarHilbertStar_square_bound {f : ℝ→ℂ} (hf : Measurable f) (hL : MemLp f 2 volume) :
    (∫⁻ x,(scalarHilbertStar f x)^2)≤163840*(∫⁻ x,‖f x‖ₑ^2) := by
  let F := f ∘ scalarLineEquiv.symm
  have hF : Measurable F := hf.comp scalarLineEquiv.symm.continuous.measurable
  have hFL : MemLp F 2 volume := hL.comp_measurePreserving scalarLineEquiv.symm.measurePreserving
  have hv : scalarLineEquiv 1≠0 := by simp
  have H := actualHilbertMaxTrunc_measurable_L2_square_bound (scalarLineEquiv 1) hv hF hFL
  have hmeas : AEMeasurable (fun x=>actualHilbertMaxTrunc (scalarLineEquiv 1) F x^2) volume :=
    (actualHilbertMaxTrunc_aemeasurable_all_p _ hv hF (by norm_num : 1≤(2:ℝ)) le_rfl
      (by rw [actualInputLp_two_eLpNorm,← raw_two_eq hFL.aestronglyMeasurable]; exact hFL.eLpNorm_lt_top)).pow_const 2
  rw [← scalarLineEquiv_measure.lintegral_comp_emb scalarLineEquiv.toMeasurableEquiv.measurableEmbedding,
      ← scalarLineEquiv_measure.lintegral_comp_emb scalarLineEquiv.toMeasurableEquiv.measurableEmbedding (f:=fun x=>‖F x‖ₑ^2)] at H
  simpa only [F,Function.comp_apply,scalarHilbertStar_pullback,LinearIsometryEquiv.symm_apply_apply] using! H

/-- True physical truncated convolution in the original integration
variable y, rather than displacement t. -/
lemma scalarTail_change (f : ℝ→ℂ) (x r : ℝ) :
    (∫ t : ℝ,sharpTailKernel r t*f (x-t))=∫ y : ℝ,sharpTailKernel r (x-y)*f y := by
  rw [← integral_sub_left_eq_self (fun t : ℝ=> sharpTailKernel r t*f (x-t)) volume x]
  congr 1
  funext y
  rw [sub_sub_cancel]

lemma sharpTail_norm_le_inv (r : ℝ) (hr : 0<r) (t : ℝ) :
    ‖sharpTailKernel r t‖≤r⁻¹ :=
  (sharpTailKernel_uniform_bound r hr t).trans (inv_anti₀ hr (by nlinarith [Real.pi_gt_three]))


lemma scalarTail_integrable (r : ℝ) (hr : 0<r) (x : ℝ) {f : ℝ→ℂ} (hf : Integrable f) (hfm : Measurable f) :
    Integrable (fun y=> sharpTailKernel r (x-y)*f y) := by
  apply (hf.norm.const_mul r⁻¹).mono'
  · exact ((sharpTailKernel_measurable r).comp (by fun_prop : Measurable (fun y : ℝ=>x-y))).aestronglyMeasurable.mul hfm.aestronglyMeasurable
  · filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (sharpTail_norm_le_inv r hr _) (norm_nonneg _)

end
end R411

end

/-! ## R411.ScalarBadKernel -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def scalarTail (r : ℝ) (f : ℝ→ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ,sharpTailKernel r (x-y)*f y

lemma scalarTail_star_eq (f : ℝ→ℂ) (x : ℝ) :
    scalarHilbertStar f x=⨆ r : {r : ℝ//0<r},‖scalarTail r.val f x‖ₑ := by
  unfold scalarHilbertStar scalarTail
  simp_rw [scalarTail_change]

lemma scalarTail_add {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {r : ℝ} (hr : 0<r) (x : ℝ) :
    scalarTail r (f+g) x=scalarTail r f x+scalarTail r g x := by
  unfold scalarTail
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (scalarTail_integrable r hr x hf hfm) (scalarTail_integrable r hr x hg hgm)]

lemma scalarTail_sub {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {r : ℝ} (hr : 0<r) (x : ℝ) :
    scalarTail r (f-g) x=scalarTail r f x-scalarTail r g x := by
  unfold scalarTail
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (scalarTail_integrable r hr x hf hfm) (scalarTail_integrable r hr x hg hgm)]

lemma scalarTail_sum {I : Type*} [Fintype I] (b : I→ℝ→ℂ) (hb : ∀ i,Integrable (b i))
    (hbm : ∀ i,Measurable (b i)) {r : ℝ} (hr : 0<r) (x : ℝ) :
    scalarTail r (∑ i,b i) x=∑ i,scalarTail r (b i) x := by
  unfold scalarTail
  simp_rw [Finset.sum_apply,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _=> scalarTail_integrable r hr x (hb i) (hbm i))]

lemma scalarTailKernel_norm_by_dist (r t : ℝ) :
    ‖sharpTailKernel r t‖≤|t|⁻¹ := by
  unfold sharpTailKernel
  by_cases h : t∈symmetricTail r
  · rw [indicator_of_mem h,norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hπ : Real.pi⁻¹≤1 := by
      have H := inv_anti₀ zero_lt_one (show (1:ℝ)≤Real.pi by linarith [Real.pi_gt_three])
      simpa using! H
    simpa only [one_mul] using! mul_le_mul_of_nonneg_right hπ (inv_nonneg.mpr (abs_nonneg t))
  · rw [indicator_of_notMem h,norm_zero]
    positivity

lemma scalarKernel_far_difference {r x c y h : ℝ} (hr : 0<r) (hh : 0<h)
    (hx : 2*h<abs (x-c)) (hy : abs (y-c)≤h) (hfar : h< abs (r - abs (x-c))) :
    ‖sharpTailKernel r (x-y)-sharpTailKernel r (x-c)‖≤2*h/((abs (x-c))^2) := by
  let d := |x-c|
  have hd : 0<d := by dsimp [d]; linarith
  have hdist : d-h≤abs (x-y) := by
    have H := abs_add_le (x-y) (y-c)
    rw [show x-y+(y-c)=x-c by ring] at H
    dsimp [d]
    linarith
  have hdistU : abs (x-y)≤d+h := by
    have H := abs_add_le (x-c) (c-y)
    rw [show x-c+(c-y)=x-y by ring,abs_sub_comm c y] at H
    exact H.trans (add_le_add_right hy _)
  have hxy : 0<abs (x-y) := by dsimp [d] at hdist; linarith
  have hcases : r<d-h ∨ d+h<r := by
    change h< |r-d| at hfar
    rcases lt_or_ge (r-d) 0 with hh'|hh'
    · rw [abs_of_neg hh'] at hfar
      left; linarith
    · rw [abs_of_nonneg hh'] at hfar
      right; linarith
  rcases hcases with hsmall|hlarge
  · have hy' : x-y∈symmetricTail r := hsmall.trans_le hdist
    have hc' : x-c∈symmetricTail r := by change r<d; linarith
    rw [sharpTailKernel,indicator_of_mem hy',sharpTailKernel,indicator_of_mem hc',← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have Hdiff : ((x-y:ℝ):ℂ)⁻¹-((x-c:ℝ):ℂ)⁻¹=((y-c:ℝ):ℂ)/(((x-y:ℝ):ℂ)*((x-c:ℝ):ℂ)) := by
      have h1 : x-y≠0 := abs_pos.mp hxy
      have h2 : x-c≠0 := abs_pos.mp hd
      rw [inv_sub_inv (show ((x-y:ℝ):ℂ)≠0 by exact_mod_cast h1) (show ((x-c:ℝ):ℂ)≠0 by exact_mod_cast h2)]
      congr 1
      push_cast
      ring
    rw [Hdiff,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    have hπ : Real.pi⁻¹≤1 := by simpa using! (inv_anti₀ zero_lt_one (show (1:ℝ)≤Real.pi by linarith [Real.pi_gt_three]))
    refine (mul_le_mul_of_nonneg_right hπ (by positivity)).trans ?_
    rw [one_mul]
    refine (div_le_div_of_nonneg_right hy (by positivity)).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change 2*h<d at hx
    change h*d^2≤2*h*(abs (x-y)*d)
    have H1 : d≤2*abs (x-y) := by linarith
    have H2 := mul_le_mul_of_nonneg_right H1 (show 0≤h*d by positivity)
    nlinarith
  · have hy' : x-y∉symmetricTail r := fun h'=>not_lt_of_ge (hdistU.trans hlarge.le) h'
    have hc' : x-c∉symmetricTail r := fun h'=>by change r<d at h'; linarith
    rw [sharpTailKernel,indicator_of_notMem hy',sharpTailKernel,indicator_of_notMem hc',sub_zero,norm_zero]
    positivity

lemma scalarBadTail_far (b : ℝ→ℂ) (hb : Integrable b) (hbm : Measurable b)
    (c h : ℝ) (hh : 0<h) (hsupp : ∀ y,abs (y-c)>h →b y=0) (hm : (∫ y,b y)=0)
    {x r : ℝ} (hr : 0<r) (hx : 2*h<abs (x-c)) (hfar : h< abs (r - abs (x-c))) :
    ‖scalarTail r b x‖≤(2*h/((abs (x-c))^2))*(∫ y,‖b y‖) := by
  unfold scalarTail
  have HE : (∫ y : ℝ, sharpTailKernel r (x-y)*b y)=
      ∫ y : ℝ,(sharpTailKernel r (x-y)-sharpTailKernel r (x-c))*b y := by
    simp_rw [sub_mul]
    rw [integral_sub (scalarTail_integrable r hr x hb hbm) (hb.const_mul _),integral_const_mul,hm,mul_zero,sub_zero]
  rw [HE,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hb.norm.const_mul _)
  filter_upwards with y
  by_cases hy : abs (y-c)≤h
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (scalarKernel_far_difference hr hh hx hy hfar) (norm_nonneg _)
  · rw [hsupp y (lt_of_not_ge hy),norm_zero,mul_zero,norm_zero,mul_zero]

lemma scalarBadTail_near (b : ℝ→ℂ) (hb : Integrable b) (hbm : Measurable b)
    (c h : ℝ) (hh : 0<h) (hsupp : ∀ y,abs (y-c)>h →b y=0)
    {x r : ℝ} (hr : 0<r) (hx : 2*h<abs (x-c)) :
    ‖scalarTail r b x‖≤h⁻¹*(∫ y,‖b y‖) := by
  unfold scalarTail
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hb.norm.const_mul _)
  filter_upwards with y
  by_cases hy : abs (y-c)≤h
  · have H := abs_add_le (x-y) (y-c)
    rw [show x-y+(y-c)=x-c by ring] at H
    have hxy : h≤abs (x-y) := by linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((scalarTailKernel_norm_by_dist r _).trans (inv_anti₀ hh hxy)) (norm_nonneg _)
  · rw [hsupp y (lt_of_not_ge hy),norm_zero,mul_zero,norm_zero,mul_zero]


end
end R411

end

/-! ## R411.ScalarCZSelection -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

abbrev CZInterval := ℝ×ℝ
def czInterval (i : CZInterval) := Ico i.1 i.2
def czLength (i : CZInterval) := i.2-i.1
def czMass (f : ℝ→ℂ) (i : CZInterval) : ℝ := ∫ x in czInterval i,‖f x‖

lemma czMass_nonneg (f : ℝ→ℂ) (i : CZInterval) : 0 ≤ czMass f i :=
  integral_nonneg (fun _=>norm_nonneg _)

lemma czMass_le {f : ℝ→ℂ} (hf : Integrable f) {i j : CZInterval} (h : czInterval i⊆czInterval j) :
    czMass f i ≤ czMass f j :=
  setIntegral_mono_set hf.norm.integrableOn (by filter_upwards; exact fun _=>norm_nonneg _) (Eventually.of_forall h)

structure CZSelection (f : ℝ→ℂ) (α : ℝ) (a b : ℝ) (J : ℕ) where
  S : Finset CZInterval
  inside : ∀ i ∈ S,a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b
  heavy : ∀ i ∈ S,α*czLength i < czMass f i ∧ czMass f i ≤ 2*α*czLength i
  disjoint : ∀ i ∈ S,∀ j ∈ S,i ≠ j→Disjoint (czInterval i) (czInterval j)
  light : ∀ x ∈ Ico a b,(∀ i ∈ S,x ∉ czInterval i)→
    ∃ i : CZInterval,x ∈ czInterval i ∧ 0 < czLength i ∧ czLength i ≤ (b-a)/(2:ℝ)^J ∧ czMass f i ≤ α*czLength i

/-- Finite genuine dyadic first-hit selection. Heavy intervals stop at
their first crossing; every unselected point is in an actual tiny
low-average leaf. No differentiation or hidden maximal decomposition
premise is used. -/
theorem czSelection_exists {f : ℝ→ℂ} (hf : Integrable f) {α : ℝ} (hα : 0 < α) :
    ∀ J : ℕ,∀ a b : ℝ,a < b→czMass f (a,b) ≤ 2*α*(b-a)→Nonempty (CZSelection f α a b J) := by
  intro J
  induction J with
  | zero =>
    intro a b hab hm
    by_cases h : α*(b-a) < czMass f (a,b)
    · refine ⟨⟨{(a,b)},?_,?_,?_,?_⟩⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨le_rfl,hab,le_rfl⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨h,hm⟩
      · intro i hi j hj hij; exact (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
      · intro x hx hnot; exact (hnot (a,b) (by simp) hx).elim
    · refine ⟨⟨∅,by simp,by simp,by simp,?_⟩⟩
      intro x hx hnot
      exact ⟨(a,b),hx,sub_pos.mpr hab,by simp [czLength],le_of_not_gt h⟩
  | succ J IH =>
    intro a b hab hm
    by_cases h : α*(b-a) < czMass f (a,b)
    · refine ⟨⟨{(a,b)},?_,?_,?_,?_⟩⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨le_rfl,hab,le_rfl⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨h,hm⟩
      · intro i hi j hj hij; exact (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
      · intro x hx hnot; exact (hnot (a,b) (by simp) hx).elim
    · let c := (a+b)/2
      have hac : a < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hML : czMass f (a,c) ≤ 2*α*(c-a) := by
        refine (czMass_le hf (i:=(a,c)) (j:=(a,b)) (show Ico a c⊆Ico a b from Ico_subset_Ico_right hcb.le)).trans ((le_of_not_gt h).trans_eq ?_)
        dsimp [c]; ring
      have hMR : czMass f (c,b) ≤ 2*α*(b-c) := by
        refine (czMass_le hf (i:=(c,b)) (j:=(a,b)) (show Ico c b⊆Ico a b from Ico_subset_Ico_left hac.le)).trans ((le_of_not_gt h).trans_eq ?_)
        dsimp [c]; ring
      obtain ⟨L⟩ := IH a c hac hML
      obtain ⟨R⟩ := IH c b hcb hMR
      refine ⟨⟨L.S∪R.S,?_,?_,?_,?_⟩⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h|h
        · obtain ⟨h1,h2,h3⟩ := L.inside i h
          exact ⟨h1,h2,h3.trans hcb.le⟩
        · obtain ⟨h1,h2,h3⟩ := R.inside i h
          exact ⟨hac.le.trans h1,h2,h3⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h|h
        · exact L.heavy i h
        · exact R.heavy i h
      · intro i hi j hj hij
        have hcross (i j : CZInterval) (hi : i ∈ L.S) (hj : j ∈ R.S) : Disjoint (czInterval i) (czInterval j) := by
          rw [Set.disjoint_left]
          intro x hx hy
          exact not_lt_of_ge ((R.inside j hj).1.trans hy.1) (hx.2.trans_le (L.inside i hi).2.2)
        rcases Finset.mem_union.mp hi with hi|hi  <;> rcases Finset.mem_union.mp hj with hj|hj
        · exact L.disjoint i hi j hj hij
        · exact hcross i j hi hj
        · exact (hcross j i hj hi).symm
        · exact R.disjoint i hi j hj hij
      · intro x hx hnot
        by_cases hx' : x < c
        · obtain ⟨i,hi,hpos,hsmall,hlight⟩ := L.light x ⟨hx.1,hx'⟩ (fun i hi=>hnot i (Finset.mem_union_left _ hi))
          refine ⟨i,hi,hpos,hsmall.trans_eq ?_,hlight⟩
          dsimp [c]
          rw [pow_succ]
          field_simp <;> ring
        · obtain ⟨i,hi,hpos,hsmall,hlight⟩ := R.light x ⟨le_of_not_gt hx',hx.2⟩ (fun i hi=>hnot i (Finset.mem_union_right _ hi))
          refine ⟨i,hi,hpos,hsmall.trans_eq ?_,hlight⟩
          dsimp [c]
          rw [pow_succ]
          field_simp <;> ring
end
end R411

end

/-! ## R411.ScalarCZDecomposition -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000

def czAverage (f : ℝ→ℂ) (i : CZInterval) : ℂ :=
  ((czLength i:ℝ):ℂ)⁻¹*(∫ x in czInterval i,f x)

def czBad (f : ℝ→ℂ) (i : CZInterval) : ℝ→ℂ :=
  (czInterval i).indicator (fun x=>f x-czAverage f i)

def czGood (f : ℝ→ℂ) (S : Finset CZInterval) : ℝ→ℂ :=
  fun x=>f x-∑ i∈S,czBad f i x

def czCenter (i : CZInterval) : ℝ := (i.1+i.2)/2
def czHalf (i : CZInterval) : ℝ := (i.2-i.1)/2

lemma czInterval_measurable (i : CZInterval) : MeasurableSet (czInterval i) := measurableSet_Ico

lemma czVolumeReal (i : CZInterval) (hi : 0<czLength i) : (volume (czInterval i)).toReal=czLength i := by
  rw [czInterval,Real.volume_Ico]
  exact ENNReal.toReal_ofReal hi.le

lemma czAverage_norm {f : ℝ→ℂ} (i : CZInterval) (hi : 0<czLength i) :
    ‖czAverage f i‖≤czMass f i/czLength i := by
  unfold czAverage czMass
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hi.le)

lemma czBad_measurable {f : ℝ→ℂ} (hf : Measurable f) (i : CZInterval) : Measurable (czBad f i) :=
  (hf.sub measurable_const).indicator (czInterval_measurable i)

lemma czBad_integrable {f : ℝ→ℂ} (hf : Integrable f) (i : CZInterval) : Integrable (czBad f i) := by
  unfold czBad
  rw [integrable_indicator_iff (czInterval_measurable i)]
  exact hf.integrableOn.sub (integrableOn_const measure_Ico_lt_top.ne)

lemma czBad_mean_zero {f : ℝ→ℂ} (hf : Integrable f) (i : CZInterval) (hi : 0<czLength i) :
    (∫ x,czBad f i x)=0 := by
  have hI : (volume : Measure ℝ) (czInterval i)≠⊤ := measure_Ico_lt_top.ne
  rw [czBad,integral_indicator (czInterval_measurable i),integral_sub hf.integrableOn (integrableOn_const hI),
    setIntegral_const,Measure.real,czVolumeReal i hi,Complex.real_smul,czAverage,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hi.ne'),one_mul,sub_self]

lemma czBad_support (f : ℝ→ℂ) (i : CZInterval) {x : ℝ} (hx : czHalf i<abs (x-czCenter i)) :
    czBad f i x=0 := by
  unfold czBad
  apply indicator_of_notMem
  intro h
  have h' : i.1≤x ∧ x < i.2 := h
  unfold czHalf czCenter at hx
  rcases lt_or_ge (x-(i.1+i.2)/2) 0 with hn|hp
  · rw [abs_of_neg hn] at hx; linarith [h'.1]
  · rw [abs_of_nonneg hp] at hx; linarith [h'.2]

lemma czBad_mass_bound {f : ℝ→ℂ} (hf : Integrable f) (i : CZInterval) (hi : 0<czLength i) :
    (∫ x,‖czBad f i x‖)≤2*czMass f i := by
  simp_rw [czBad,norm_indicator_eq_indicator_norm]
  rw [integral_indicator (czInterval_measurable i)]
  calc
    _ ≤ ∫ x in czInterval i,‖f x‖+‖czAverage f i‖ := by
      apply integral_mono_of_nonneg
      · filter_upwards; exact fun _=>norm_nonneg _
      · exact hf.norm.integrableOn.add (integrableOn_const measure_Ico_lt_top.ne)
      · filter_upwards; exact fun x=>norm_sub_le _ _
    _ ≤ _ := by
      have hI : (volume : Measure ℝ) (czInterval i)≠⊤ := measure_Ico_lt_top.ne
      rw [integral_add hf.norm.integrableOn (integrableOn_const hI),
        setIntegral_const,smul_eq_mul,Measure.real,czVolumeReal i hi]
      have HH := mul_le_mul_of_nonneg_left (czAverage_norm (f:=f) i hi) hi.le
      have HE : czLength i*(czMass f i/czLength i)=czMass f i := by field_simp [hi.ne']
      rw [HE] at HH
      unfold czMass at HH ⊢
      linarith

lemma czMass_sum_bound {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    ∑ i∈S,czMass f i≤∫ x,‖f x‖ := by
  rw [show (∑ i∈S,czMass f i)=∫ x in (⋃ i∈S,czInterval i),‖f x‖ from by
    unfold czMass
    rw [integral_biUnion_finset S (fun i _=>czInterval_measurable i)
      (fun i hi j hj hij=>hd i hi j hj hij) (fun i _=>hf.norm.integrableOn)]]
  exact setIntegral_le_integral hf.norm (by filter_upwards; exact fun _=>norm_nonneg _)

lemma czGood_integrable {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval) : Integrable (czGood f S) :=
  hf.sub (integrable_finsetSum S (fun i _=>czBad_integrable hf i))

lemma czGood_measurable {f : ℝ→ℂ} (hf : Measurable f) (S : Finset CZInterval) : Measurable (czGood f S) :=
  hf.sub (Finset.measurable_fun_sum S (fun i _=>czBad_measurable hf i))

lemma czGood_in {f : ℝ→ℂ} {S : Finset CZInterval}
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j))
    {i : CZInterval} (hi : i∈S) {x : ℝ} (hx : x∈czInterval i) :
    czGood f S x=czAverage f i := by
  unfold czGood
  rw [Finset.sum_eq_single i]
  · rw [czBad,indicator_of_mem hx,sub_sub_cancel]
  · intro j hj hneq
    rw [czBad,indicator_of_notMem (fun h=>Set.disjoint_left.mp (hd j hj i hi hneq) h hx)]
  · exact fun hn=>False.elim (hn hi)

lemma czGood_out {f : ℝ→ℂ} {S : Finset CZInterval} {x : ℝ}
    (hx : ∀ i∈S,x∉czInterval i) : czGood f S x=f x := by
  unfold czGood
  rw [Finset.sum_eq_zero (fun i hi=> show czBad f i x=0 from indicator_of_notMem (hx i hi) _),sub_zero]

lemma czGood_mass_bound {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czLength i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    (∫ x,‖czGood f S x‖)≤3*(∫ x,‖f x‖) := by
  have H : Integrable (fun x=>‖f x‖+∑ i∈S,‖czBad f i x‖) :=
    hf.norm.add (integrable_finsetSum _ (fun i _=>(czBad_integrable hf i).norm))
  calc
    _ ≤ ∫ x,‖f x‖+∑ i∈S,‖czBad f i x‖ := by
      apply integral_mono (czGood_integrable hf S).norm H
      intro x
      unfold czGood
      dsimp only
      exact (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ = (∫ x,‖f x‖)+∑ i∈S,∫ x,‖czBad f i x‖ := by
      rw [integral_add hf.norm (integrable_finsetSum _ (fun i _=>(czBad_integrable hf i).norm)),
        integral_finsetSum _ (fun i _=>(czBad_integrable hf i).norm)]
    _ ≤ _ := by
      have H1 := Finset.sum_le_sum (fun i hi'=>czBad_mass_bound hf i (hi i hi'))
      rw [← Finset.mul_sum] at H1
      linarith [mul_le_mul_of_nonneg_left (czMass_sum_bound hf S hd) (by norm_num : (0:ℝ)≤2)]

lemma czLight_point_bound {f : ℝ→ℂ} (hf : Integrable f) {i : CZInterval} (hi : 0<czLength i)
    {α x : ℝ} (hMass : czMass f i≤α*czLength i)
    (hclose : ∀ y∈czInterval i,‖f x‖≤‖f y‖+α) : ‖f x‖≤2*α := by
  have H : (∫ y in czInterval i,‖f x‖-α)≤∫ y in czInterval i,‖f y‖ := by
    apply setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne) hf.norm.integrableOn (czInterval_measurable i)
    intro y hy
    linarith [hclose y hy]
  rw [setIntegral_const,smul_eq_mul,Measure.real,czVolumeReal i hi] at H
  change czLength i*(‖f x‖-α)≤czMass f i at H
  exact le_of_mul_le_mul_left (by nlinarith [H,hMass]) hi

/-- Uniform finite CZ decomposition for arbitrary continuous compactly
supported complex functions, no regularity of their level sets assumed. -/
theorem czCompactDecomposition {f : ℝ→ℂ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {α : ℝ} (hα : 0<α) :
    ∃ S : Finset CZInterval,
      (∀ i∈S,0<czHalf i) ∧
      (∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) ∧
      (∀ i∈S,α*czLength i<czMass f i ∧ czMass f i≤2*α*czLength i) ∧
      (∀ x,‖czGood f S x‖≤2*α) := by
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hcs
  obtain ⟨R,hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0:ℝ)
  have hmass : 0≤∫ x,‖f x‖ := integral_nonneg (fun x=>norm_nonneg (f x))
  let T := 1+|R|+(∫ x,‖f x‖)/α
  have hT : 0<T := by dsimp [T]; positivity
  have Hsupp (x : ℝ) (hx : x∉Ico (-T) T) : f x=0 := by
    apply Function.notMem_support.mp
    intro hh
    have H := hR (subset_tsupport _ hh)
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at H
    have HH : |x|<T := by
      dsimp [T]
      linarith [le_abs_self R,div_nonneg hmass hα.le]
    exact hx ⟨(abs_lt.mp HH).1.le,(abs_lt.mp HH).2⟩
  have hM : czMass f (-T,T)≤2*α*(T-(-T)) := by
    calc
      _ ≤ ∫ x,‖f x‖ := setIntegral_le_integral hfi.norm (by filter_upwards; exact fun _=>norm_nonneg _)
      _ ≤ _ := by
        have H : 0≤∫ x,‖f x‖ := integral_nonneg (fun _=>norm_nonneg _)
        have HH : α*T≥∫ x,‖f x‖ := by
          dsimp [T]
          field_simp [hα.ne']
          nlinarith [abs_nonneg R]
        nlinarith
  let U := Icc (-3*T) (3*T)
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hf.norm.continuousOn : ContinuousOn (fun x=>‖f x‖) U)
  obtain ⟨ε,hε,hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC α hα
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((2*T)/ε) (show 1<(2:ℝ) by norm_num)
  have hsmall : (2*T)/(2:ℝ)^J<ε := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have H := (div_lt_iff₀ hε).mp hJ
    simpa [mul_comm] using! H
  obtain ⟨D⟩ := czSelection_exists hfi hα J (-T) T (by linarith) hM
  refine ⟨D.S,fun i hi=>by unfold czHalf; linarith [(D.inside i hi).2.1],D.disjoint,D.heavy,?_⟩
  intro x
  by_cases hx : ∃ i∈D.S,x∈czInterval i
  · obtain ⟨i,hi,hxi⟩ := hx
    rw [czGood_in D.disjoint hi hxi]
    have hp : 0<czLength i := sub_pos.mpr (D.inside i hi).2.1
    exact (czAverage_norm i hp).trans ((div_le_iff₀ hp).mpr (D.heavy i hi).2)
  · have hx' (i : CZInterval) (hi : i∈D.S) : x∉czInterval i := fun h=>hx ⟨i,hi,h⟩
    rw [czGood_out hx']
    by_cases hroot : x∈Ico (-T) T
    · obtain ⟨i,hi,hpos,hsmall',hm⟩ := D.light x hroot hx'
      apply czLight_point_bound hfi hpos hm
      intro y hy
      have hxU : x∈U := ⟨by linarith [hroot.1],by linarith [hroot.2]⟩
      have Hdist : dist x y≤czLength i := by
        rw [Real.dist_eq,abs_le]
        unfold czLength
        exact ⟨by linarith [hi.1,hy.2],by linarith [hi.2,hy.1]⟩
      have hlen : czLength i≤2*T := by
        refine hsmall'.trans ?_
        rw [show T-(-T)=2*T by ring]
        exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      have hyU : y∈U := by
        have HH := Hdist.trans hlen
        rw [Real.dist_eq,abs_le] at HH
        exact ⟨by linarith [hroot.1,HH.2],by linarith [hroot.2,HH.1]⟩
      have hd : dist x y<ε := Hdist.trans_lt (hsmall'.trans_lt (by simpa [show T-(-T)=2*T by ring] using! hsmall))
      have H := hmod x hxU y hyU hd
      rw [Real.dist_eq] at H
      linarith [(abs_lt.mp H).2]
    · rw [Hsupp x hroot,norm_zero]
      positivity
end
end R411

end
