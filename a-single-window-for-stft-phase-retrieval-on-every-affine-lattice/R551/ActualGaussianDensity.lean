module
public import R551.ActualGaussianTests
public import R551.ActualFourierUniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

theorem gaussian_integrable {d : ℕ} {c : ℝ} (hc : 0<c) :
    Integrable (fun t : Space d => Real.exp (-c*‖t‖^2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V:=Space d) (b:=(c:ℂ)) (by simpa using hc) 0 0
  convert h.norm using 1
  funext t
  simp [Complex.norm_exp,Complex.mul_re,pow_two]
  
theorem gaussian_memLp {d : ℕ} {c : ℝ} (hc : 0<c) :
    MemLp (fun t : Space d => Real.exp (-c*‖t‖^2)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  convert gaussian_integrable (d:=d) (c:=2*c) (by positivity) using 1
  funext t
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

theorem gaussian_weighted_integrable {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (c : ℝ) (hc : 0<c) : Integrable (fun t => ‖f t‖*Real.exp (-c*‖t‖^2)) :=
  hf.norm.integrable_mul (gaussian_memLp hc)

def gaussianDamped {d : ℕ} (f : Space d→ℂ) : Space d→ℂ :=
  fun t => f t * (realGaussian t:ℂ)

theorem gaussianDamped_measurable {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume) :
    AEStronglyMeasurable (gaussianDamped f) volume := by
  exact hf.aestronglyMeasurable.mul (show Continuous (fun t : Space d => (realGaussian t:ℂ)) by
    unfold realGaussian; fun_prop).aestronglyMeasurable

theorem gaussianDamped_moment {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (σ : ℝ) : exponentialMoment σ (gaussianDamped f) := by
  unfold exponentialMoment
  apply Integrable.mono' ((gaussian_weighted_integrable hf (1/2) (by norm_num)).const_mul
    (Real.exp (σ^2)))
  · exact (gaussianDamped_measurable hf).norm.mul (by fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),gaussianDamped,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,realGaussian,abs_of_nonneg (Real.exp_nonneg _),mul_assoc,←Real.exp_add]
  calc
    _ ≤ ‖f t‖*Real.exp (σ^2-(1/2)*‖t‖^2) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
      nlinarith [sq_nonneg (‖t‖-σ)]
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring_nf

def gaussianCorrelation {d : ℕ} (f : Space d→ℂ) (a : Space d) : ℂ :=
  ∫ t, f t*(gaussianTranslate a t:ℂ)

theorem gaussianCorrelation_continuous {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume) :
    Continuous (gaussianCorrelation f) := by
  rw [continuous_iff_continuousAt]
  intro a
  unfold gaussianCorrelation
  apply continuousAt_of_dominated (bound:=fun t =>
    Real.exp ((‖a‖+1)^2)*(‖f t‖*Real.exp (-(1/2)*‖t‖^2)))
  · exact Eventually.of_forall (fun b => hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp (gaussianTranslate b).continuous).aestronglyMeasurable)
  · filter_upwards [(continuous_norm.continuousAt.eventually (eventually_lt_nhds (show ‖a‖<‖a‖+1 by linarith)))] with b hb
    exact ae_of_all _ (fun t => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,gaussianTranslate_apply,
        abs_of_nonneg (Real.exp_nonneg _)]
      have htri : ‖t‖≤‖t-b‖+‖b‖ := by
        simpa using norm_add_le (t-b) b
      have hs : -(‖t-b‖^2) ≤ (‖a‖+1)^2-(1/2)*‖t‖^2 := by
        have ht : ‖t‖^2≤(‖t-b‖+‖b‖)^2 := by gcongr
        have hb' : ‖b‖^2≤(‖a‖+1)^2 := by gcongr
        nlinarith [sq_nonneg (‖t-b‖-‖b‖)]
      calc _ ≤ ‖f t‖*Real.exp ((‖a‖+1)^2-(1/2)*‖t‖^2) := by gcongr
        _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring_nf)
  · exact (gaussian_weighted_integrable hf (1/2) (by norm_num)).const_mul _
  · exact ae_of_all _ (fun t => by
      simp_rw [gaussianTranslate_apply]
      fun_prop)

theorem gaussianCorrelation_tilt {d : ℕ} (f : Space d→ℂ) (a : Space d) :
    gaussianCorrelation f a = (Real.exp (-‖a‖^2):ℂ) *
      fourierLaplace (gaussianDamped f) 0 (2 • a) := by
  rw [gaussianCorrelation,fourierLaplace,angularFourier,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [gaussianTranslate_apply,tiltedSignal,gaussianDamped,realGaussian]
  simp only [angularModulation,inner_zero_left,Complex.ofReal_zero,neg_zero,zero_mul,
    Complex.exp_zero,mul_one,real_inner_smul_left]
  have he : Real.exp (-‖t-a‖^2) =
      Real.exp (-‖a‖^2)*Real.exp (-‖t‖^2)*Real.exp (⟪(2:ℝ) • a,t⟫) := by
    rw [←Real.exp_add,←Real.exp_add,norm_sub_sq_real,real_inner_smul_left,real_inner_comm t a]
    congr 1
    ring
  change f t * ↑(Real.exp (-‖t-a‖^2)) = _
  rw [he]
  push_cast
  ring_nf <;> rw [←Nat.cast_smul_eq_nsmul ℝ] <;> norm_num

theorem gaussian_tests_total_complex {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (a : ℕ→Space d) (ha : DenseRange a)
    (h : ∀ n, gaussianCorrelation f (a n)=0) : f =ᵐ[volume] 0 := by
  have hzero : ∀ x, gaussianCorrelation f x=0 := by
    intro x
    apply (isClosed_eq (gaussianCorrelation_continuous hf) continuous_const).closure_subset_iff.mpr
      (show range a⊆{x | gaussianCorrelation f x=0} from by rintro _ ⟨n,rfl⟩; exact h n)
    exact ha x
  let F := gaussianDamped f
  have hM : ∀ σ, exponentialMoment σ F := gaussianDamped_moment hf
  have hFm := gaussianDamped_measurable hf
  have hlap (v : Space d) : fourierLaplace F 0 v=0 := by
    have hz := hzero ((1/2:ℝ) • v)
    rw [gaussianCorrelation_tilt,show (2:ℕ) • ((1/2:ℝ) • v)=v by
      rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]; norm_num, mul_eq_zero] at hz
    exact hz.resolve_left (by exact_mod_cast (Real.exp_ne_zero _))
  have hz : ∀ ξ, angularFourier F ξ=0 := by
    intro ξ
    let L := lineLaplace F 0 0 0 ξ
    have hd : Differentiable ℂ L := fun z =>
      lineLaplace_differentiableAt 0 0 0 ξ hFm
        (hM (‖lineWeight 0 0 0 ξ z‖+1)) (by linarith)
    have hr : ∀ x : ℝ, L (x:ℂ)=0 := by
      intro x
      dsimp only [L]
      rw [lineLaplace_eq]
      simpa [lineFrequency,lineWeight] using hlap (x • ξ)
    have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), L z=0 := by
      have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact Complex.continuous_ofReal.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simpa using hx
      by_contra! hn
      have hz := ht.eventually hn
      exact (hz.and (Eventually.of_forall hr)).exists.elim (fun x hx => hx.1 hx.2)
    have hAll := (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ 0) hfreq (mem_univ (-Complex.I))
    simpa [L,lineLaplace_eq,lineFrequency,lineWeight,fourierLaplace,tiltedSignal,angularFourier]
      using hAll
  have hF : Integrable F := by
    apply (integrable_norm_iff hFm).mp
    simpa [exponentialMoment] using hM 0
  filter_upwards [angularFourier_zero_ae hF hz] with t ht
  exact (mul_eq_zero.mp ht).resolve_right (by
    unfold realGaussian; exact_mod_cast Real.exp_ne_zero _)

end R551
