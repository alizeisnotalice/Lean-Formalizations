module

public import Gap.Moving.WeakCutoffKilling
public import Gap.Geometry.RoundCalculus

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private theorem weak_stress_first_chain_smooth (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (u : RoundDomain n) {K : Amb n → ℝ} (hK : ContDiff ℝ ∞ K)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {M : ℝ} (hM : 0 ≤ M)
    (hφ₀ : ∀ z, |φ z| ≤ M) (hφ₁ : ∀ z, |deriv φ z| ≤ M) :
    (∫ y, φ (weightedH2Value p u y)*Lop A K y ∂weighted ρ) =
      ∫ y, deriv φ (weightedH2Value p u y)*⟪roundH2Gradient u y,A y (gradS K y)⟫_ℝ ∂weighted ρ := by
  let : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let τ := weighted ρ
  let V := weightedH2Value p
  let D := weightedH2Gradient p
  let k := Lop A K
  let Y := fun y => A y (gradS K y)
  have hY : Continuous Y := pair.2.1.continuous.clm_apply (contDiff_gradS hK).continuous
  have hki : Integrable k τ := pair.2.2.1.integrable (continuous_Lop pair.2.1.continuous hK)
  obtain ⟨B,hB⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hY.continuousOn
  have hY₂ : MemLp Y 2 τ := MemLp.of_bound hY.aestronglyMeasurable B hB
  let Y₂ := hY₂.toLp Y
  have hYeq : Y₂ =ᵐ[τ] Y := hY₂.coeFn_toLp
  have hφd : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ (∞+1) φ by simpa using hφ).deriv'
  obtain ⟨f,hf,hfae⟩ := exists_smooth_graph_ae_approx p u
  let q := fun j => smoothRoundH2 (round n) (round_support n) (f j).val (SmoothSphereTests.smooth (f j))
  have hq : Tendsto q atTop (𝓝 u) := hf
  have hD := D.continuous.continuousAt.tendsto.comp hq
  let I₀ (v : RoundDomain n) := ∫ y, φ (V v y)*k y ∂τ
  let I₁ (v : RoundDomain n) := ∫ y, deriv φ (V v y)*⟪D v y,Y₂ y⟫_ℝ ∂τ
  have h₀ : Tendsto (fun j => I₀ (q j)) atTop (𝓝 (I₀ u)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => M*‖k y‖)
      (fun j => (hφ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (V (q j)))).mul
        hki.aestronglyMeasurable) (hki.norm.const_mul M)
    · intro j
      apply ae_of_all
      intro y
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (φ (V (q j) y))]
      exact mul_le_mul_of_nonneg_right (hφ₀ _) (norm_nonneg _)
    · filter_upwards [hfae] with y hy
      exact (hφ.continuous.continuousAt.tendsto.comp hy).mul_const (k y)
  let idB := fun _ : Amb n => ContinuousLinearMap.id ℝ (Amb n)
  have hId : ∀ᵐ y ∂τ, ‖idB y‖ ≤ 1 := ae_of_all _ (fun _ => ContinuousLinearMap.norm_id_le)
  have h₁ : Tendsto (fun j => I₁ (q j)) atTop (𝓝 (I₁ u)) :=
    tendsto_weighted_inner_coeff (fun j => Lp.aestronglyMeasurable (V (q j))) (Lp.aestronglyMeasurable (V u))
      hfae hφd.continuous hM hφ₁ idB aestronglyMeasurable_const zero_le_one hId hD
      (tendsto_const_nhds (x := Y₂))
  have hSmooth (j : ℕ) : I₀ (q j) = I₁ (q j) := by
    let z := (f j).val
    let F := φ ∘ z
    have hz : ContDiff ℝ ∞ z := SmoothSphereTests.smooth (f j)
    have hF : ContDiff ℝ ∞ F := hφ.comp hz
    have h0J : I₀ (q j) = ∫ y, F y * Lop A K y ∂τ := by
      apply integral_congr_ae
      filter_upwards [weightedH2Value_smooth_ae p hz] with y hy
      change φ (V (q j) y)*k y = F y*Lop A K y
      rw [show V (q j) y = z y from hy]
      rfl
    have h1J : I₁ (q j) = ∫ y, ⟪A y (gradS F y),gradS K y⟫_ℝ ∂τ := by
      apply integral_congr_ae
      filter_upwards [weightedH2Value_smooth_ae p hz,weightedH2Gradient_smooth_ae p hz,
        hYeq,pair.2.2.1.2.2.2.1] with y hv hy hd ha
      change deriv φ (V (q j) y)*⟪D (q j) y,Y₂ y⟫_ℝ = ⟪A y (gradS (φ ∘ z) y),gradS K y⟫_ℝ
      rw [show V (q j) y = z y from hv,show D (q j) y = gradS z y from hy,show Y₂ y = Y y from hd,
        round_gradient_chain (hz.differentiable (by simp)) (hφ.differentiable (by simp)),map_smul,
        real_inner_smul_left,ha.2.1]
    rw [h0J,h1J,← mixedEnergy_eq_integral_Lop hn pair hK hF]
    unfold mixedEnergy
    apply integral_congr_ae
    filter_upwards [pair.2.2.1.2.2.2.1] with y hy
    have hProj : ∀ f : Amb n → ℝ, A y (gradS f y) = A y (gradient f y) :=
      fun f => DFunLike.congr_fun (comp_proj_of_annihilates hy.1) (gradient f y)
    symm
    change ⟪A y (gradS F y),gradS K y⟫_ℝ = ⟪A y (gradient K y),gradient F y⟫_ℝ
    rw [hProj F,hy.2.1,hProj K,real_inner_comm]
  have he := tendsto_nhds_unique h₀ (h₁.congr fun j => (hSmooth j).symm)
  have he' : I₁ u = ∫ y, deriv φ (V u y)*⟪roundH2Gradient u y,Y y⟫_ℝ ∂τ := by
    apply integral_congr_ae
    filter_upwards [weightedH2Gradient_ae p u,hYeq] with y hd hy
    change deriv φ (V u y)*⟪D u y,Y₂ y⟫_ℝ = _
    rw [show D u y = roundH2Gradient u y from hd,hy]
  rwa [he'] at he

/-- First-order weak Green's formula for the actual Bellman quartic
with a common smooth test. -/
theorem weak_obstacle_first_green (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) (u : RoundDomain n) (b M : ℝ)
    (hu : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M)
    {K : Amb n → ℝ} (hK : ContDiff ℝ ∞ K) :
    (∫ y, ⟪obstacleWeightedGrad b p u y,A y (gradS K y)⟫_ℝ ∂weighted ρ) =
      ∫ y, obstacleStressExpression b p pair u y*K y ∂weighted ρ := by
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let D := obstacleWeightedGrad b p u
  let L := obstacleStressExpression b p pair u
  let φ := cappedQuartic b (M+1)
  let k := Lop A K
  let Y := fun y => A y (gradS K y)
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  have hki : Integrable k τ := pair.2.2.1.integrable (continuous_Lop pair.2.1.continuous hK)
  have hY : Continuous Y := pair.2.1.continuous.clm_apply (contDiff_gradS hK).continuous
  obtain ⟨B,hB⟩ := norm_ae_bounded_round pair.2.2.1.2.1 hY.continuousOn
  have hY₂ : MemLp Y 2 τ := MemLp.of_bound hY.aestronglyMeasurable B hB
  have hInner : Integrable (fun y => ⟪roundH2Gradient u y,Y y⟫_ℝ) τ := by
    apply (L2.integrable_inner (𝕜 := ℝ) (weightedH2Gradient p u) (hY₂.toLp Y)).congr
    filter_upwards [weightedH2Gradient_ae p u,hY₂.coeFn_toLp] with y hd hy
    rw [show weightedH2Gradient p u y = roundH2Gradient u y from hd,hy]
  have hφ := cappedQuartic_contDiff b (M+1)
  have hs := cappedQuartic_support b (M+1)
  have hφd : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1+1) φ from hφ).deriv'
  obtain ⟨U₀,hU₀,hφ₀⟩ := exists_abs_bound_of_compact_support hφ.continuous hs
  obtain ⟨U₁,_,hφ₁⟩ := exists_abs_bound_of_compact_support hφd.continuous hs.deriv
  obtain ⟨U₂,_,hφ₂⟩ := exists_abs_bound_of_compact_support hφd.continuous_deriv_one hs.deriv.deriv
  let U := max U₀ (max U₁ U₂)
  have hU : 0 ≤ U := hU₀.trans (le_max_left _ _)
  obtain ⟨φs,hφs,hB,hL⟩ := exists_smooth_scalar_twojet_approx hs hφ
    (fun y => (hφ₀ y).trans (le_max_left _ _))
    (fun y => (hφ₁ y).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun y => (hφ₂ y).trans ((le_max_right _ _).trans (le_max_right U₀ (max U₁ U₂))))
  have hf₀ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable (weightedH2Value p u))
    (fun j => (hφs j).continuous) (fun j y => (hB j y).1) (fun y => (hL y).1) hki
  have hf₁ := integral_bounded_multiplier_tendsto (Lp.aestronglyMeasurable (weightedH2Value p u))
    (fun j => (hφs j).continuous_deriv (by simp)) (fun j y => (hB j y).2.1) (fun y => (hL y).2.1) hInner
  have hh := tendsto_nhds_unique hf₀ (hf₁.congr fun j =>
    (weak_stress_first_chain_smooth hn p pair u hK (hφs j) hU
      (fun y => (hB j y).1) (fun y => (hB j y).2.1)).symm)
  have hLeft : (∫ y, W y*k y ∂τ) = ∫ y, φ (weightedH2Value p u y)*k y ∂τ := by
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    change W y*k y = cappedQuartic b (M+1) (weightedH2Value p u y)*k y
    rw [(cappedQuartic_jet_eq (hy.trans_lt (lt_add_one M))).1]
    rfl
  have hRight : (∫ y, ⟪D y,Y y⟫_ℝ ∂τ) =
      ∫ y, deriv φ (weightedH2Value p u y)*⟪roundH2Gradient u y,Y y⟫_ℝ ∂τ := by
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [(cappedQuartic_jet_eq (hy.trans_lt (lt_add_one M))).2.1]
    change ⟪(4*posPow 3 (weightedH2Value p u y-b)) • roundH2Gradient u y,Y y⟫_ℝ = _
    rw [real_inner_smul_left]
  exact (hRight.trans hh.symm).trans (hLeft.symm.trans
    (obstacleStressExpression_test hn p pair u b M hu hK))

end YauGap.Moving
