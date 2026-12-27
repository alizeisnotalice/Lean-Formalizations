module

public import Mathlib
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! ## R493.FourierCore -/

@[expose] public section
namespace R493
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
abbrev DVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev DInput (n : ℕ) := DVec n → ℂ

/-- Actual Fourier bilinear duality, directly via Mathlib's Fubini theorem. -/
lemma actual_fourier_bilinear {n : ℕ} {f g : DInput n} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  have he : (innerₗ (DVec n)).flip = innerₗ (DVec n) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ (DVec n)) Real.continuous_fourierChar continuous_inner hf hg
  simpa [FourierTransform.fourier, Real.instFourierTransform,he,smul_eq_mul] using h

lemma actual_fourier_conj_inverse {n : ℕ} (g : DInput n) (x : DVec n) :
    𝓕 (fun ξ => star (g ξ)) x = star (𝓕⁻ g x) := by
  rw [Real.fourier_eq', Real.fourierInv_eq']
  change (∫ ξ, Complex.exp (↑(-2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • star (g ξ)) =
    (starRingEnd ℂ) (∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • g ξ)
  rw [← integral_conj]
  congr 1
  funext ξ
  simp [smul_eq_mul, ← Complex.exp_conj, Complex.conj_I, map_ofNat]

/-- Parseval on the true Schwartz core, proved from actual Fubini and inversion. -/
theorem actual_schwartz_parseval {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    (∫ ξ, 𝓕 (⇑f) ξ * star (𝓕 (⇑f) ξ)) =
      ∫ x, f x * star (f x) := by
  let F : 𝓢(DVec n, ℂ) := SchwartzMap.fourierTransformCLM ℂ f
  have hF : Integrable (𝓕 (⇑f)) := F.integrable
  have hc : Integrable (fun x => star (𝓕 (⇑f) x)) :=
    (hF.norm).mono' (by exact (F.continuous.star).aestronglyMeasurable) (by filter_upwards; simp)
  rw [actual_fourier_bilinear f.integrable hc]
  congr 1
  funext x
  rw [actual_fourier_conj_inverse, Continuous.fourierInv_fourier_eq f.continuous f.integrable hF]

/-- The actual squared norm of Schwartz functions is integrable. -/
lemma actual_schwartz_norm_sq_integrable {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    Integrable (fun x => ‖f x‖^2) := by
  have hbd := SchwartzMap.norm_le_seminorm ℝ f
  apply (f.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f)).mono'
    ((f.continuous.norm.pow 2).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

/-- Actual Euclidean L² squared energy preservation on every Schwartz input.
This is not merely a stipulated unitary transform. -/
theorem actual_schwartz_energy {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    (∫⁻ ξ, ‖𝓕 (⇑f) ξ‖ₑ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let F : 𝓢(DVec n, ℂ) := SchwartzMap.fourierTransformCLM ℂ f
  have h1 := actual_schwartz_parseval f
  simp_rw [show ∀ z : ℂ, z * star z = ((‖z‖^2:ℝ):ℂ) by
    intro z; rw [Complex.ofReal_pow]; exact Complex.mul_conj' z] at h1
  have hr := congrArg Complex.re h1
  simp_rw [integral_complex_ofReal, Complex.ofReal_re] at hr
  have hE (g : 𝓢(DVec n, ℂ)) : (∫⁻ x, ‖g x‖ₑ ^ 2) =
      ENNReal.ofReal (∫ x, ‖g x‖^2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖g x‖)
      (actual_schwartz_norm_sq_integrable g).aestronglyMeasurable]
    have heq : (∫⁻ x, ENNReal.ofReal (‖g x‖^2)) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, ENNReal.ofReal_toReal]
    have hn := (hasFiniteIntegral_iff_enorm.mp (actual_schwartz_norm_sq_integrable g).2).ne
    have heq2 : (∫⁻ x, ‖(‖g x‖^2:ℝ)‖ₑ) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
      apply lintegral_congr
      intro x
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rwa [heq2] at hn
  change (∫⁻ x, ‖F x‖ₑ ^ 2) = _
  change (∫ x, ‖F x‖^2) = _ at hr
  rw [hE F,hE f,hr]


/-- Smooth compactly supported functions, genuinely embedded in Schwartz space. -/
def actualSchwartzOfCompact {n : ℕ} (f : DInput n)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcs : HasCompactSupport f) : 𝓢(DVec n, ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : DVec n → ℝ := fun x => ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖
    have hg : Continuous g :=
      (continuous_norm.pow k).mul ((hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j f) := hcs.iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ j f)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j f x = 0 :=
        Function.notMem_support.mp (fun hh => hx (subset_tsupport _ hh))
      simp [hzero]

abbrev ActualL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (DVec n))

/-- True Schwartz approximation in L²: compact-support regularity followed by
smooth uniform approximation and a compactly supported cutoff. -/
theorem actualSchwartz_dense {n : ℕ} :
    DenseRange (fun f : 𝓢(DVec n, ℂ) => f.toLp 2 volume) := by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨g,hgcs,hgdist,hgcont,hgmem⟩ := (Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  obtain ⟨R,hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : DVec n)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRsub : tsupport g ⊆ Metric.closedBall (0 : DVec n) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let φ : ContDiffBump (0 : DVec n) := ⟨R',R'+1,hR',by linarith⟩
  let K := Metric.closedBall (0 : DVec n) (R'+1)
  let C : ℝ≥0∞ := (volume K) ^ (1/2:ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((isCompact_closedBall (0 : DVec n) (R'+1)).measure_ne_top)
  let η := ε/(4*(1+C.toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h,hhsmooth,hhnear⟩ := (hgcs.uniformContinuous_of_continuous hgcont).exists_contDiff_dist_le hη
  let h' : DInput n := fun x => φ x • h x
  have hh'smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h' := φ.contDiff.smul hhsmooth
  have hh'cs : HasCompactSupport h' := φ.hasCompactSupport.smul_right
  let S := actualSchwartzOfCompact h' hh'smooth hh'cs
  have hS : (⇑S : DInput n) = h' := rfl
  have hbound : ∀ x, ‖h' x-g x‖ ≤ ‖K.indicator (fun _ => η) x‖ := by
    intro x
    have hfix : φ x • g x = g x := by
      by_cases hx : x ∈ Metric.closedBall (0:DVec n) R'
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · have hz : g x = 0 := Function.notMem_support.mp (fun hh => hx (hRsub (subset_tsupport _ hh)))
        simp [hz]
    have hhform : h' x-g x = φ x • (h x-g x) := by
      rw [smul_sub,hfix]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos hη,hhform,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
      have hdiff : ‖h x-g x‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hhnear x).le
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa using hdiff)
    · have hx' : R'+1 ≤ dist x 0 := by
        exact le_of_lt (lt_of_not_ge (fun h => hx h))
      have hφ : φ x = 0 := φ.zero_of_le_dist hx'
      rw [Set.indicator_of_notMem hx,hhform,hφ,zero_smul,norm_zero,norm_zero]
  have hclose : eLpNorm (h' - g) 2 volume ≤ ENNReal.ofReal (ε/4) := by
    calc eLpNorm (h'-g) 2 volume ≤ eLpNorm (K.indicator (fun _ => η)) 2 volume :=
        eLpNorm_mono (hh'smooth.continuous.aestronglyMeasurable.sub hgcont.aestronglyMeasurable) hbound
      _ = ENNReal.ofReal η * C := by
        rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet (by norm_num) (by norm_num)]
        simp [C,K,← ofReal_norm,Real.norm_eq_abs,abs_of_pos hη]
      _ ≤ ENNReal.ofReal (ε/4) := by
        rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hη.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp [η]
        have hden : 0 < 4*(1+C.toReal) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hgLp : edist X (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [← Lp.toLp_coeFn X (Lp.memLp X), Lp.edist_toLp_toLp]
    exact hgdist
  have hSLp : edist (S.toLp 2 volume) (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [SchwartzMap.toLp, dif_neg (by norm_num), Lp.edist_toLp_toLp,hS]
    exact hclose
  refine ⟨S,?_⟩
  have hlt : edist X (S.toLp 2 volume) < ENNReal.ofReal ε := calc
    edist X (S.toLp 2 volume) ≤ edist X (hgmem.toLp g) + edist (hgmem.toLp g) (S.toLp 2 volume) :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (ε/4)+ENNReal.ofReal (ε/4) := add_le_add hgLp (by simpa [edist_comm] using hSLp)
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε4.le hε4.le, ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt


/-- The actual Schwartz L² embedding and its range. -/
def schwartzEmbed (n : ℕ) : 𝓢(DVec n, ℂ) →L[ℂ] ActualL2 n :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

def schwartzRange (n : ℕ) : Submodule ℂ (ActualL2 n) := LinearMap.range (schwartzEmbed n).toLinearMap

def schwartzCoreEquiv (n : ℕ) : 𝓢(DVec n, ℂ) ≃ₗ[ℂ] schwartzRange n :=
  LinearEquiv.ofInjective (schwartzEmbed n).toLinearMap (SchwartzMap.injective_toLp (p := 2) (by norm_num) volume)

lemma actual_schwartz_fourier_norm {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    ‖schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f)‖ = ‖schwartzEmbed n f‖ := by
  exact SchwartzMap.norm_fourier_toL2_eq f

def actualCoreFourier (n : ℕ) : schwartzRange n →ₗᵢ[ℂ] ActualL2 n where
  toLinearMap := (schwartzEmbed n).toLinearMap.comp
    ((SchwartzMap.fourierTransformCLM ℂ).toLinearMap.comp (schwartzCoreEquiv n).symm.toLinearMap)
  norm_map' x := by
    let f := (schwartzCoreEquiv n).symm x
    have hx : schwartzEmbed n f = (x : ActualL2 n) := by
      change (schwartzEmbed n) ((schwartzCoreEquiv n).symm x) = _
      calc schwartzEmbed n ((schwartzCoreEquiv n).symm x)
          = ↑(schwartzCoreEquiv n ((schwartzCoreEquiv n).symm x)) := rfl
        _ = _ := by rw [LinearEquiv.apply_symm_apply]
    change ‖schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f)‖ = ‖x‖
    rw [actual_schwartz_fourier_norm, hx]
    rfl

lemma schwartzRange_dense (n : ℕ) :
    DenseRange (schwartzRange n).subtypeL := by
  have hr : Set.range (schwartzRange n).subtypeL = Set.range (schwartzEmbed n) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · rintro ⟨f,rfl⟩
      exact ⟨⟨schwartzEmbed n f,⟨f,rfl⟩⟩,rfl⟩
  change Dense (Set.range (schwartzRange n).subtypeL)
  rw [hr]
  exact actualSchwartz_dense

lemma schwartzRange_subtype_isometry (n : ℕ) :
    Isometry (schwartzRange n).subtypeL := fun _ _ => rfl

/-- The L² Fourier map is the genuine completion of the Schwartz Fourier
integral. There is no assumed unitary Fourier transform. -/
def actualFourierL2CLM (n : ℕ) : ActualL2 n →L[ℂ] ActualL2 n :=
  (actualCoreFourier n).toContinuousLinearMap.extend (schwartzRange n).subtypeL

lemma actualFourierL2CLM_eq_core (n : ℕ) (x : schwartzRange n) :
    actualFourierL2CLM n x = actualCoreFourier n x :=
  ContinuousLinearMap.extend_eq (actualCoreFourier n).toContinuousLinearMap
    (schwartzRange_dense n) (schwartzRange_subtype_isometry n).isUniformInducing x

def actualFourierL2Iso (n : ℕ) : ActualL2 n →ₗᵢ[ℂ] ActualL2 n where
  toLinearMap := (actualFourierL2CLM n).toLinearMap
  norm_map' x := by
    refine (schwartzRange_dense n).induction_on x
      (isClosed_eq ((actualFourierL2CLM n).continuous.norm) continuous_norm) ?_
    intro s
    change ‖actualFourierL2CLM n (s:ActualL2 n)‖ = ‖s‖
    rw [actualFourierL2CLM_eq_core]
    exact (actualCoreFourier n).norm_map s

lemma actualFourierL2Iso_eq_schwartz {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    actualFourierL2Iso n (schwartzEmbed n f) =
      schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f) := by
  let x := (schwartzCoreEquiv n) f
  have hx : (x : ActualL2 n) = schwartzEmbed n f := rfl
  rw [← hx]
  change actualFourierL2CLM n x = _
  rw [actualFourierL2CLM_eq_core]
  change schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ ((schwartzCoreEquiv n).symm x)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma actualFourierL2Iso_surjective (n : ℕ) : Function.Surjective (actualFourierL2Iso n) := by
  have hc : IsClosed (Set.range (actualFourierL2Iso n)) :=
    (actualFourierL2Iso n).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (schwartzEmbed n) ⊆ Set.range (actualFourierL2Iso n) := by
    rintro _ ⟨f,rfl⟩
    refine ⟨schwartzEmbed n (𝓕⁻ f),?_⟩
    rw [actualFourierL2Iso_eq_schwartz]
    congr 1
    exact FourierTransform.fourier_fourierInv_eq (F := 𝓢(DVec n, ℂ)) f
  have hd : DenseRange (schwartzEmbed n) := actualSchwartz_dense
  have hclosure := closure_mono hsub
  rw [hd.closure_range, hc.closure_eq] at hclosure
  intro x
  exact hclosure (Set.mem_univ x)

/-- Full L² unitary Fourier transform, with exact Schwartz restriction. -/
def actualFourierL2 (n : ℕ) : ActualL2 n ≃ₗᵢ[ℂ] ActualL2 n :=
  LinearIsometryEquiv.ofSurjective (actualFourierL2Iso n) (actualFourierL2Iso_surjective n)

theorem actualFourierL2_on_schwartz {n : ℕ} (f : 𝓢(DVec n, ℂ)) :
    actualFourierL2 n (schwartzEmbed n f) = schwartzEmbed n (SchwartzMap.fourierTransformCLM ℂ f) :=
  actualFourierL2Iso_eq_schwartz f



end
end R493

end

/-! ## R493.FourierInverse -/

@[expose] public section
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- All smooth compactly supported test functions belong to the actual
Schwartz core, by compactness of the support of each derivative. -/
def fupCompactSchwartz {n : ℕ} (h : DVec n→ℂ) (hD : ContDiff ℝ (↑(⊤ : ℕ∞)) h)
    (hS : HasCompactSupport h) : 𝓢(DVec n,ℂ) where
  toFun := h
  smooth' := hD
  decay' := by
    intro k j
    have hCS := hS.iteratedFDeriv (𝕜:=ℝ) j
    let F (x : DVec n) := ‖x‖^k*‖iteratedFDeriv ℝ j h x‖
    have hF : Continuous F := continuous_norm.pow k |>.mul
      ((hD.continuous_iteratedFDeriv (show (j:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) from by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).norm)
    obtain ⟨C,hC⟩ := hCS.isCompact.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨max C 0,?_⟩
    intro x
    change F x ≤ max C 0
    by_cases hx : x∈tsupport (iteratedFDeriv ℝ j h)
    · have H := hC x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity)] at H
      exact H.trans (le_max_left _ _)
    · have h0 : iteratedFDeriv ℝ j h x = 0 := by
        exact not_not.mp (fun hc=>hx (subset_closure (show x∈Function.support (iteratedFDeriv ℝ j h) from hc)))
      simp [F,h0]

lemma fupInverse_continuous {n : ℕ} {w : DInput n} (hw : Integrable w) :
    Continuous (𝓕⁻ w) := by
  have hc : Integrable (fun x=>star (w x)) :=
    hw.norm.mono' (continuous_star.comp_aestronglyMeasurable hw.1) (by filter_upwards; simp)
  have H : Continuous (𝓕 (fun x=>star (w x))) :=
    VectorFourier.fourierIntegral_continuous (L:=innerₗ (DVec n))
     Real.continuous_fourierChar continuous_inner hc
  have hE : (𝓕⁻ w) = fun x=>star (𝓕 (fun y=>star (w y)) x) := by
    funext x
    rw [actual_fourier_conj_inverse,star_star]
  rw [hE]
  exact H.star

/-- Strong compatibility of inverse Fourier pointwise integral with completed
L² for every integrable L² frequency input. No a priori L² bound for the
pointwise inverse is required. This uses distribution test uniqueness. -/
theorem fupInverse_ae {n : ℕ} {w : DInput n} (hw : Integrable w)
    (hw2 : MemLp w 2 volume) :
    (𝓕⁻ w) =ᵐ[volume] (actualFourierL2 n).symm (hw2.toLp w) := by
  let U := (actualFourierL2 n).symm (hw2.toLp w)
  apply ae_eq_of_integral_contDiff_smul_eq
     (fupInverse_continuous hw).locallyIntegrable ((Lp.memLp U).locallyIntegrable (by norm_num))
  intro g hg hs
  let gc : DVec n→ℂ := fun x=>(g x:ℂ)
  have hgc : ContDiff ℝ (↑(⊤ : ℕ∞)) gc := Complex.ofRealCLM.contDiff.comp hg
  have hgs : HasCompactSupport gc := HasCompactSupport.of_support_subset_isCompact hs.isCompact
    (fun x hx=>subset_closure (show x∈Function.support g from by
      intro h0; exact hx (by simp [gc,h0])))
  let G := fupCompactSchwartz gc hgc hgs
  have hGstar (x : DVec n) : star (G x) = (g x:ℂ) := by
    change star ((g x:ℂ)) = _
    simp
  have H := (actualFourierL2 n).inner_map_map (schwartzEmbed n G) U
  rw [LinearIsometryEquiv.apply_symm_apply,actualFourierL2_on_schwartz] at H
  simp only [L2.inner_def,RCLike.inner_apply] at H
  let GF := SchwartzMap.fourierTransformCLM ℂ G
  have hHfreq :
      (∫ ξ, hw2.toLp w ξ * star ((schwartzEmbed n GF) ξ)) =
      ∫ ξ, w ξ * star (𝓕 (⇑G) ξ) := by
    apply integral_congr_ae
    filter_upwards [hw2.coeFn_toLp,GF.coeFn_toLp (p := 2) (by norm_num) volume] with ξ h1 h2
    change hw2.toLp w ξ * star (GF.toLp 2 volume ξ)=_
    rw [h1,h2]
    rfl
  have hHphys :
      (∫ x,U x*star ((schwartzEmbed n G) x)) = ∫ x,g x•U x := by
    apply integral_congr_ae
    filter_upwards [G.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
    change U x * star (G.toLp 2 volume x)=_
    rw [hx,hGstar,Complex.real_smul,mul_comm]
  change (∫ ξ,hw2.toLp w ξ*star ((schwartzEmbed n GF) ξ)) =
    ∫ x,U x*star ((schwartzEmbed n G) x) at H
  rw [hHfreq,hHphys] at H
  rw [← H]
  have hwc : Integrable (fun x=>star (w x)) :=
    hw.norm.mono' (continuous_star.comp_aestronglyMeasurable hw.1) (by filter_upwards; simp)
  have hb := actual_fourier_bilinear hwc G.integrable
  have hConj := congrArg (starRingEnd ℂ) hb
  rw [← integral_conj, ← integral_conj] at hConj
  simp only [map_mul,star_star] at hConj
  simp only [actual_fourier_conj_inverse,star_star] at hConj
  change (∫ x,star (star (𝓕⁻ w x))*star (G x)) =
    ∫ x,star (star (w x))*star (𝓕 (⇑G) x) at hConj
  simp_rw [star_star,hGstar] at hConj
  simpa only [Complex.real_smul,mul_comm] using hConj

end
end R493

end
