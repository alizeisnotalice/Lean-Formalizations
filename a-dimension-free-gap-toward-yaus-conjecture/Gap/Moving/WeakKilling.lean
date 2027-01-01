module

public import Gap.Angular.KillingBivectorIdentity
public import Gap.Moving.WeakQuartic

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection YauGap.Heat YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weak_Killing_IBP_smooth_outer (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (a b : Amb n) {K : Amb n → ℝ} (hK : ContDiff ℝ ∞ K)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (hφ₀ : ∀ z, |φ z| ≤ M) (hφ₁ : ∀ z, |deriv φ z| ≤ M) :
    (∫ y, φ (weightedH2Value p u y) * fderiv ℝ K y (A y (planeKilling a b y)) ∂weighted ρ) =
      -(∫ y, deriv φ (weightedH2Value p u y) *
          ⟪roundH2Gradient u y, K y • A y (planeKilling a b y)⟫_ℝ ∂weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let V := weightedH2Value p
  let D := weightedH2Gradient p
  let S := planeKilling a b
  let Y := fun y => A y (S y)
  let Z := fun y => K y • Y y
  let k := fun y => fderiv ℝ K y (Y y)
  have hY : Continuous Y := h.2.1.continuous.clm_apply S.continuous
  have hZ : Continuous Z := hK.continuous.smul hY
  have hk : Continuous k := (hK.continuous_fderiv (by simp)).clm_apply hY
  have hki : Integrable k τ := h.2.2.1.integrable hk
  obtain ⟨B,hB⟩ := norm_ae_bounded_round h.2.2.1.2.1 hZ.continuousOn
  have hZ2 : MemLp Z 2 τ := MemLp.of_bound hZ.aestronglyMeasurable B hB
  let Z₂ := hZ2.toLp Z
  have hZ₂ : Z₂ =ᵐ[τ] Z := hZ2.coeFn_toLp
  have hφd : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ (∞+1) φ by simpa using hφ).deriv'
  obtain ⟨f,hf,hfae⟩ := exists_smooth_graph_ae_approx p u
  let q := fun j => smoothRoundH2 (round n) (round_support n) (f j).val (SmoothSphereTests.smooth (f j))
  have hq : Tendsto q atTop (𝓝 u) := hf
  have hD := D.continuous.continuousAt.tendsto.comp hq
  let I₀ (v : RoundDomain n) := ∫ y, φ (V v y) * k y ∂τ
  let I₁ (v : RoundDomain n) := ∫ y, deriv φ (V v y) * ⟪D v y,Z₂ y⟫_ℝ ∂τ
  have h0 : Tendsto (fun j => I₀ (q j)) atTop (𝓝 (I₀ u)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => M * ‖k y‖)
      (fun j => (hφ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (V (q j)))).mul
        hki.aestronglyMeasurable) (hki.norm.const_mul M)
    · intro j
      apply ae_of_all
      intro y
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (φ (V (q j) y))]
      exact mul_le_mul_of_nonneg_right (hφ₀ _) (norm_nonneg _)
    · filter_upwards [hfae] with y hy
      exact (hφ.continuous.continuousAt.tendsto.comp hy).mul_const (k y)
  let idB := fun _ : Amb n => ContinuousLinearMap.id ℝ (Amb n)
  have hId : ∀ᵐ y ∂τ, ‖idB y‖ ≤ 1 := ae_of_all _ (fun _ => ContinuousLinearMap.norm_id_le)
  have h1 : Tendsto (fun j => I₁ (q j)) atTop (𝓝 (I₁ u)) :=
    tendsto_weighted_inner_coeff (fun j => Lp.aestronglyMeasurable (V (q j))) (Lp.aestronglyMeasurable (V u))
      hfae hφd.continuous hM hφ₁ idB aestronglyMeasurable_const zero_le_one hId hD
      (tendsto_const_nhds (x := Z₂))
  have hs (j : ℕ) : I₀ (q j) = - I₁ (q j) := by
    let z := (f j).val
    have hz : ContDiff ℝ ∞ z := SmoothSphereTests.smooth (f j)
    let F := φ ∘ z
    have hF : ContDiff ℝ ∞ F := hφ.comp hz
    have hFE : Integrable (fun y => K y * fderiv ℝ F y (Y y)) τ :=
      h.2.2.1.integrable (hK.continuous.mul ((hF.continuous_fderiv (by simp)).clm_apply hY))
    have hFK : Integrable (fun y => F y * fderiv ℝ K y (Y y)) τ :=
      h.2.2.1.integrable (hF.continuous.mul hk)
    have he := stationary_Killing_IBP h.2.2.1 a b hF hK hFE hFK
    have h0J : I₀ (q j) = ∫ y, F y * fderiv ℝ K y (Y y) ∂τ := by
      apply integral_congr_ae
      filter_upwards [weightedH2Value_smooth_ae p hz] with y hy
      change φ (V (q j) y) * k y = F y * k y
      rw [show V (q j) y = z y from hy]
      rfl
    have h1J : I₁ (q j) = ∫ y, K y * fderiv ℝ F y (Y y) ∂τ := by
      apply integral_congr_ae
      filter_upwards [weightedH2Value_smooth_ae p hz,weightedH2Gradient_smooth_ae p hz,
        hZ₂,h.2.2.1.2.2.2.1] with y hvy hdy hzy hAy
      change deriv φ (V (q j) y) * ⟪D (q j) y,Z₂ y⟫_ℝ = K y * fderiv ℝ F y (Y y)
      rw [show V (q j) y = z y from hvy,show D (q j) y = gradS z y from hdy,
        show Z₂ y = K y • Y y from hzy,real_inner_smul_right]
      have htan : ⟪y,Y y⟫_ℝ = 0 := by
        change ⟪y,A y (S y)⟫_ℝ = 0
        rw [← hAy.2.1,hAy.1,inner_zero_left]
      have hf' := ((hφ.differentiable (by simp) (z y)).hasDerivAt.comp_hasFDerivAt y
        (hz.differentiable (by simp) y).hasFDerivAt).fderiv
      change _ = K y * fderiv ℝ (φ ∘ z) y (Y y)
      rw [hf']
      change _ = K y * (deriv φ (z y) * fderiv ℝ z y (Y y))
      have hgrad : ⟪gradS z y, Y y⟫_ℝ = fderiv ℝ z y (Y y) := by
        calc
          _ = ⟪Y y,gradS z y⟫_ℝ := real_inner_comm _ _
          _ = _ := inner_gradS_tangent htan
      rw [hgrad]
      ring
    rwa [h0J,h1J]
  have he := tendsto_nhds_unique h0 (h1.neg.congr (fun j => (hs j).symm))
  have he' : I₁ u = ∫ y, deriv φ (V u y) * ⟪roundH2Gradient u y,Z y⟫_ℝ ∂τ := by
    apply integral_congr_ae
    filter_upwards [weightedH2Gradient_ae p u,hZ₂] with y hd hz
    change deriv φ (V u y) * ⟪D u y,Z₂ y⟫_ℝ = _
    rw [show D u y = roundH2Gradient u y from hd,hz]
  rwa [he'] at he

theorem weak_Killing_IBP_C2_outer (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (a b : Amb n) {K : Amb n → ℝ} (hK : ContDiff ℝ ∞ K)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφC : HasCompactSupport φ) :
    (∫ y, φ (weightedH2Value p u y) * fderiv ℝ K y (A y (planeKilling a b y)) ∂weighted ρ) =
      -(∫ y, deriv φ (weightedH2Value p u y) *
          ⟪roundH2Gradient u y, K y • A y (planeKilling a b y)⟫_ℝ ∂weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let V := weightedH2Value p u
  let D := weightedH2Gradient p u
  let Y := fun y => A y (planeKilling a b y)
  let Z := fun y => K y • Y y
  let k := fun y => fderiv ℝ K y (Y y)
  have hY : Continuous Y := h.2.1.continuous.clm_apply (planeKilling a b).continuous
  have hZ : Continuous Z := hK.continuous.smul hY
  have hk : Integrable k τ := h.2.2.1.integrable ((hK.continuous_fderiv (by simp)).clm_apply hY)
  obtain ⟨C,hC⟩ := norm_ae_bounded_round h.2.2.1.2.1 hZ.continuousOn
  have hZ2 : MemLp Z 2 τ := MemLp.of_bound hZ.aestronglyMeasurable C hC
  have hInner : Integrable (fun y => ⟪roundH2Gradient u y,Z y⟫_ℝ) τ := by
    apply (L2.integrable_inner (𝕜 := ℝ) D (hZ2.toLp Z)).congr
    filter_upwards [weightedH2Gradient_ae p u,hZ2.coeFn_toLp] with y hy hz
    change ⟪D y,hZ2.toLp Z y⟫_ℝ = _
    rw [show D y = roundH2Gradient u y from hy,hz]
  have hφd : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨C₀,h₀,hφ₀⟩ := exists_abs_bound_of_compact_support hφ.continuous hφC
  obtain ⟨C₁,_,hφ₁⟩ := exists_abs_bound_of_compact_support hφd.continuous hφC.deriv
  obtain ⟨C₂,_,hφ₂⟩ := exists_abs_bound_of_compact_support hφd.continuous_deriv_one hφC.deriv.deriv
  let M := max C₀ (max C₁ C₂)
  have hM : 0 ≤ M := h₀.trans (le_max_left _ _)
  obtain ⟨φs,hφs,hB,hL⟩ := exists_smooth_scalar_twojet_approx hφC hφ
    (fun y => (hφ₀ y).trans (le_max_left _ _))
    (fun y => (hφ₁ y).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun y => (hφ₂ y).trans ((le_max_right _ _).trans (le_max_right C₀ (max C₁ C₂))))
  have hf₀ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable V)
    (fun j => (hφs j).continuous) (fun j y => (hB j y).1) (fun y => (hL y).1) hk
  have hf₁ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable V)
    (fun j => (hφs j).continuous_deriv (by simp)) (fun j y => (hB j y).2.1) (fun y => (hL y).2.1) hInner
  exact tendsto_nhds_unique hf₀ (hf₁.neg.congr fun j =>
    (weak_Killing_IBP_smooth_outer p h u a b hK (hφs j) hM
      (fun y => (hB j y).1) (fun y => (hB j y).2.1)).symm)

theorem weak_Killing_IBP_quartic (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (b B : ℝ) (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ B)
    (v w : Amb n) {K : Amb n → ℝ} (hK : ContDiff ℝ ∞ K) :
    (∫ y, obstacleWeight b (weightedH2Value p u) y *
      fderiv ℝ K y (A y (planeKilling v w y)) ∂weighted ρ) =
      -(∫ y, K y * ⟪obstacleWeightedGrad b p u y,A y (planeKilling v w y)⟫_ℝ ∂weighted ρ) := by
  have he := weak_Killing_IBP_C2_outer p h u v w hK
    (cappedQuartic_contDiff b (B+1)) (cappedQuartic_support b (B+1))
  have h₁ : (∫ y, cappedQuartic b (B+1) (weightedH2Value p u y) *
      fderiv ℝ K y (A y (planeKilling v w y)) ∂weighted ρ) =
    ∫ y, obstacleWeight b (weightedH2Value p u) y *
      fderiv ℝ K y (A y (planeKilling v w y)) ∂weighted ρ := by
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [(cappedQuartic_jet_eq (hy.trans_lt (lt_add_one B))).1]
    rfl
  have h₂ : (∫ y, deriv (cappedQuartic b (B+1)) (weightedH2Value p u y) *
      ⟪roundH2Gradient u y,K y • A y (planeKilling v w y)⟫_ℝ ∂weighted ρ) =
    ∫ y, K y * ⟪obstacleWeightedGrad b p u y,A y (planeKilling v w y)⟫_ℝ ∂weighted ρ := by
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [(cappedQuartic_jet_eq (hy.trans_lt (lt_add_one B))).2.1,obstacleWeightedGrad,
      real_inner_smul_left,real_inner_smul_right,posPow]
    ring
  rwa [h₁,h₂] at he

end YauGap.Moving
