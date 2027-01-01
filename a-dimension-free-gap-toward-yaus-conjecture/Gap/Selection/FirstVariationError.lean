module

public import Gap.Selection.DensityKillingNorm

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat YauGap.Recovery

theorem integral_sqrt_mul_sqrt {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {f g : S → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hg₀ : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Integrable (fun x => Real.sqrt (f x)*Real.sqrt (g x)) μ ∧
    (∫ x, Real.sqrt (f x)*Real.sqrt (g x) ∂μ) ≤
      Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  let P x := Real.sqrt (f x)
  let Q x := Real.sqrt (g x)
  have hP : AEStronglyMeasurable P μ := Real.continuous_sqrt.comp_aestronglyMeasurable hf.1
  have hQ : AEStronglyMeasurable Q μ := Real.continuous_sqrt.comp_aestronglyMeasurable hg.1
  have heP : (fun x => (P x)^2) =ᵐ[μ] f := hf₀.mono fun _ hx => Real.sq_sqrt hx
  have heQ : (fun x => (Q x)^2) =ᵐ[μ] g := hg₀.mono fun _ hx => Real.sq_sqrt hx
  have hP₂ := (memLp_two_iff_integrable_sq hP).2 (hf.congr heP.symm)
  have hQ₂ := (memLp_two_iff_integrable_sq hQ).2 (hg.congr heQ.symm)
  have hi : Integrable (fun x => P x*Q x) μ := by
    apply ((hf.add hg).div_const 2).mono' (hP.mul hQ)
    filter_upwards [heP,heQ] with x hp hq
    change ‖P x*Q x‖ ≤ (f x+g x)/2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ ≤ (P x^2+Q x^2)/2 := by nlinarith only [sq_nonneg (P x-Q x)]
      _ = _ := congrArg (· / (2:ℝ)) (congrArg₂ (·+·) hp hq)
  refine ⟨hi,?_⟩
  have hP₂' : MemLp P (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hP₂
  have hQ₂' : MemLp Q (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hQ₂
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun x => Real.sqrt_nonneg (f x))
    (ae_of_all _ fun x => Real.sqrt_nonneg (g x)) hP₂' hQ₂'
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at h
  change (∫ x, P x*Q x ∂μ) ≤ Real.sqrt (∫ x, (P x)^2 ∂μ)*Real.sqrt (∫ x, (Q x)^2 ∂μ) at h
  rw [integral_congr_ae heP,integral_congr_ae heQ] at h
  exact h

variable {n : ℕ} {σ : Measure (Amb n)} {F : Amb n → Amb n}

/-- The tangent vector representing the first-variation error in the
Killing decomposition. -/
def firstVariationError (σ : Measure (Amb n)) (F : Amb n → Amb n) (t : ℝ) (x : Amb n) :=
  ∫ y, kernel n t x y • densityKillingAdjoint x y (F y) ∂σ

theorem firstVariationError_integrable_at [IsFiniteMeasure σ]
    (hn : 0 < n) (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) (hF : Integrable F σ)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Integrable (fun y => kernel n t x y • densityKillingAdjoint x y (F y)) σ := by
  let k := kernel n t x
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (kernel_slice hn ht x).continuous.continuousOn
  have hm : AEStronglyMeasurable (fun y => densityKillingAdjoint x y (F y)) σ := by
    have h := ((innerSL ℝ x).continuous.aestronglyMeasurable (μ := σ)).smul hF.1
    have h' : AEStronglyMeasurable (fun y => ⟪F y,x⟫_ℝ) σ :=
      hF.1.inner aestronglyMeasurable_const
    change AEStronglyMeasurable ((n : ℝ)⁻¹ • (fun y => ⟪x,y⟫_ℝ • F y - ⟪F y,x⟫_ℝ • y)) σ
    exact (h.sub (h'.smul aestronglyMeasurable_id)).const_smul (n : ℝ)⁻¹
  refine (hF.norm.const_mul M).mono'
    ((kernel_slice hn ht x).continuous.aestronglyMeasurable.smul hm) ?_
  filter_upwards [hσ] with y hy
  rw [norm_smul]
  exact mul_le_mul (hM y (mem_sphere_zero_iff_norm.mpr hy))
    (densityKillingAdjoint_norm_le hn hx hy (F y)) (norm_nonneg _) ((norm_nonneg _).trans (hM y
      (mem_sphere_zero_iff_norm.mpr hy)))

theorem firstVariationError_pairing [IsFiniteMeasure σ]
    (hn : 0 < n) (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) (hF : Integrable F σ)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (v : Amb n) :
    ⟪firstVariationError σ F t x,v⟫_ℝ =
      ∫ y, kernel n t x y*⟪F y,densityKilling x v y⟫_ℝ ∂σ := by
  let H (y : Amb n) := kernel n t x y • densityKillingAdjoint x y (F y)
  have hI : Integrable H σ := firstVariationError_integrable_at hn hσ hF ht hx
  let B : Amb n →L[ℝ] ℝ := innerSL ℝ v
  calc
    _ = B (∫ y, H y ∂σ) := real_inner_comm v _
    _ = ∫ y, B (H y) ∂σ := (B.integral_comp_comm (φ := H) hI).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun y => by
      change ⟪v,kernel n t x y • densityKillingAdjoint x y (F y)⟫_ℝ =
        kernel n t x y * ⟪F y,densityKilling x v y⟫_ℝ
      rw [real_inner_smul_right,real_inner_comm (densityKillingAdjoint x y (F y)) v,
        densityKillingAdjoint_pairing])

theorem firstVariationError_aeStronglyMeasurable [IsFiniteMeasure σ]
    (hn : 0 < n) (hF : AEStronglyMeasurable F σ) {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable (firstVariationError σ F t) (round n) := by
  let μ := (round n).prod σ
  have hF' : AEStronglyMeasurable (fun p : Amb n × Amb n => F p.2) μ := hF.comp_snd
  have hₓ : AEStronglyMeasurable (fun p : Amb n × Amb n => p.1) μ := measurable_fst.aestronglyMeasurable
  have hᵧ : AEStronglyMeasurable (fun p : Amb n × Amb n => p.2) μ := measurable_snd.aestronglyMeasurable
  have he : AEStronglyMeasurable (fun p : Amb n × Amb n => densityKillingAdjoint p.1 p.2 (F p.2)) μ := by
    have hXY : AEStronglyMeasurable (fun p : Amb n × Amb n => ⟪p.1,p.2⟫_ℝ) μ := hₓ.inner hᵧ
    have hFX : AEStronglyMeasurable (fun p : Amb n × Amb n => ⟪F p.2,p.1⟫_ℝ) μ := hF'.inner hₓ
    change AEStronglyMeasurable ((n : ℝ)⁻¹ • (fun p : Amb n × Amb n =>
      ⟪p.1,p.2⟫_ℝ • F p.2 - ⟪F p.2,p.1⟫_ℝ • p.2)) μ
    exact ((hXY.smul hF').sub (hFX.smul hᵧ)).const_smul (n : ℝ)⁻¹
  exact ((kernel_smooth hn ht).continuous.aestronglyMeasurable.smul he).integral_prod_right'

theorem weighted_kernel_normSq_integrable [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n)
    (hF₂ : Integrable (fun y => ‖F y‖^2) σ) {t : ℝ} (ht : 0 < t) (x : Amb n) :
    Integrable (fun y => kernel n t x y * ‖F y‖^2) σ := by
  have h := integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
    (hσ.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy) (kernel_slice hn ht x).continuous.continuousOn hF₂
  simpa only [smul_eq_mul,mul_comm] using h

theorem firstVariationError_square_le [IsFiniteMeasure σ]
    (hn : 0 < n) (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) (hMass : 0 < σ.real univ)
    (hF : Integrable F σ) (hF₂ : Integrable (fun y => ‖F y‖^2) σ)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ‖firstVariationError σ F t x‖^2 / firstVariationDensity σ t x ≤
      ∫ y, kernel n t x y * ‖F y‖^2 ∂σ := by
  let k := kernel n t x
  let H (y : Amb n) := k y • densityKillingAdjoint x y (F y)
  let T (y : Amb n) := k y * ‖F y‖^2
  have hI : Integrable H σ := firstVariationError_integrable_at hn hσ hF ht hx
  have hk : Integrable k σ := (finite_round_param hσ).integrable (kernel_slice hn ht x).continuous
  have hT : Integrable T σ := weighted_kernel_normSq_integrable hn hσ hF₂ ht x
  have hk₀ : ∀ᵐ y ∂σ, 0 ≤ k y := hσ.mono fun y hy => (kernel_positive hn ht hx hy).le
  have hT₀ : ∀ᵐ y ∂σ, 0 ≤ T y := hk₀.mono fun y hy => mul_nonneg hy (sq_nonneg _)
  obtain ⟨hSq,hBound⟩ := integral_sqrt_mul_sqrt σ hk hT hk₀ hT₀
  have hE : ‖∫ y, H y ∂σ‖ ≤ Real.sqrt (∫ y,k y ∂σ)*Real.sqrt (∫ y,T y ∂σ) := by
    apply (norm_integral_le_integral_norm _).trans
    apply le_trans _ hBound
    apply integral_mono_ae hI.norm hSq
    filter_upwards [hσ,hk₀] with y hy hy₀
    change ‖k y • densityKillingAdjoint x y (F y)‖ ≤ Real.sqrt (k y) * Real.sqrt (k y*‖F y‖^2)
    rw [norm_smul,Real.norm_of_nonneg hy₀,Real.sqrt_mul hy₀,
      Real.sqrt_sq (norm_nonneg _),← mul_assoc,Real.mul_self_sqrt hy₀]
    exact mul_le_mul_of_nonneg_left (densityKillingAdjoint_norm_le hn hx hy (F y)) hy₀
  have hSq' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hE
  have hPos := firstVariationDensity_positive hn hσ hMass ht hx
  change ‖∫ y,H y ∂σ‖^2 / (∫ y,k y ∂σ) ≤ ∫ y,T y ∂σ
  apply (div_le_iff₀ hPos).mpr
  rw [mul_pow,Real.sq_sqrt (integral_nonneg_of_ae hk₀),Real.sq_sqrt (integral_nonneg_of_ae hT₀)] at hSq'
  exact hSq'.trans_eq (mul_comm _ _)

end YauGap.Selection
