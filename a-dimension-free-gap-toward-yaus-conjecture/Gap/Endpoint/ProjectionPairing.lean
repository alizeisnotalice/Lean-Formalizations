module

public import Gap.Geometry.CorrectedDivergence
public import Gap.Selection.RoundRellich
public import Gap.Moving.SmoothGraph

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory InnerProductSpace Moving Selection
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

private theorem supported_integral_inner_abs_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f g : Amb n → V}
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hsupport : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt (n : ℝ)) (hf : Continuous f) (hg : Continuous g) :
    |∫ x, ⟪f x, g x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  let fL := (memLp_roundSupport hsupport hf).toLp f
  let gL := (memLp_roundSupport hsupport hg).toLp g
  have hfL : fL =ᵐ[μ] f := (memLp_roundSupport hsupport hf).coeFn_toLp
  have hgL : gL =ᵐ[μ] g := (memLp_roundSupport hsupport hg).coeFn_toLp
  have hPair : ⟪fL, gL⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfL, hgL] with x hx hy
    rw [hx, hy]
  rw [← hPair, ← lp_norm_sq_eq_of_ae fL f hfL, ← lp_norm_sq_eq_of_ae gL g hgL,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm fL gL

/-- The weak corrected divergence produces the first dual pairing of (P:25)
on the actual sphere, for the scaled amplitude and a genuinely tested
tangential field. -/
theorem first_projection_weak_pairing
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {y a : Amb n → ℝ} (hy : ContDiff ℝ ∞ y) (ha : ContDiff ℝ ∞ a)
    {s M : ℝ}
    (hCharge : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * a x = -s * lapS y x)
    {m : Amb n → ℝ} (hm : ContDiff ℝ ∞ m)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    let f := M⁻¹ • a
    (∫ x, ρ x * ⟪A x (gradS f x), m x • Y x⟫_ℝ ∂round n) =
      M⁻¹ * ((∫ x, ⟪Geometry.tensorCoordinates (Geometry.correctedTensor ρ A s y a x),
        Geometry.tensorCoordinates (covD (fun z => m z • Y z) x)⟫_ℝ ∂round n) +
      s * ∫ x, ⟪gradS y x, m x • Y x⟫_ℝ ∂round n) := by
  let f := M⁻¹ • a
  let test := fun x => m x • Y x
  have htest : ContDiff ℝ ∞ test := hm.smul hY
  have htestTan (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) : ⟪test x, x⟫_ℝ = 0 := by
    change ⟪m x • Y x, x⟫_ℝ = 0
    rw [real_inner_smul_left, hTan x hx, mul_zero]
  have hGreen := Geometry.corrected_divergence_weak hn hp hy ha hCharge htest htestTan
  have hPoint (x : Amb n) :
      ⟪s • gradS y x - ρ x • A x (gradS a x), test x⟫_ℝ =
        s * ⟪gradS y x, test x⟫_ℝ - ρ x * ⟪A x (gradS a x), test x⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hRound := Geometry.isotropic_round_stress hn
  have hi : Integrable (fun x => s * ⟪gradS y x, test x⟫_ℝ) (round n) :=
    (hRound.integrable ((Geometry.contDiff_gradS hy).continuous.inner htest.continuous)).const_mul _
  have hj : Integrable (fun x => ρ x * ⟪A x (gradS a x), test x⟫_ℝ) (round n) :=
    hRound.integrable (hp.1.continuous.mul
      ((hp.2.1.continuous.clm_apply (Geometry.contDiff_gradS ha).continuous).inner htest.continuous))
  simp_rw [hPoint] at hGreen
  rw [integral_sub hi hj, integral_const_mul] at hGreen
  change (∫ x, ρ x * ⟪A x (gradS (M⁻¹ • a) x), test x⟫_ℝ ∂round n) = _
  rw [gradS_smul M⁻¹ ha]
  have hScale (x : Amb n) : ρ x * ⟪A x ((M⁻¹ • gradS a) x), test x⟫_ℝ =
      M⁻¹ * (ρ x * ⟪A x (gradS a x), test x⟫_ℝ) := by
    rw [Pi.smul_apply, map_smul, real_inner_smul_left]
    ring
  simp_rw [hScale]
  rw [integral_const_mul, hGreen]
  ring

/-- The first dual pairing is bounded by the two genuine round
(L^2) products. Local multiplier estimates can be inserted in these two
factors with the same weight and actual tangential field. -/
theorem first_projection_weak_pairing_bound
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {y a : Amb n → ℝ} (hy : ContDiff ℝ ∞ y) (ha : ContDiff ℝ ∞ a)
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * a x = -s * lapS y x)
    {m : Amb n → ℝ} (hm : ContDiff ℝ ∞ m)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    let f := M⁻¹ • a
    let test := fun x => m x • Y x
    |∫ x, ρ x * ⟪A x (gradS f x), test x⟫_ℝ ∂round n| ≤
      M⁻¹ * (Real.sqrt (∫ x, Geometry.hsSq (Geometry.correctedTensor ρ A s y a x) ∂round n) *
        Real.sqrt (∫ x, Geometry.hsSq (covD test x) ∂round n) +
        s * Real.sqrt (∫ x, ‖gradS y x‖ ^ 2 ∂round n) *
          Real.sqrt (∫ x, ‖test x‖ ^ 2 ∂round n)) := by
  let test := fun x => m x • Y x
  let Z := fun x => Geometry.tensorCoordinates (Geometry.correctedTensor ρ A s y a x)
  let DY := fun x => Geometry.tensorCoordinates (covD test x)
  have htest : ContDiff ℝ ∞ test := hm.smul hY
  have hZ : Continuous Z :=
    (LinearMap.continuous_of_finiteDimensional _).comp
      ((Geometry.contDiff_covD (Geometry.contDiff_gradS hy)).const_smul s |>.add
        ((hp.1.mul ha).smul (Geometry.contDiff_proj.sub hp.2.1))).continuous
  have hDY : Continuous DY :=
    (LinearMap.continuous_of_finiteDimensional _).comp (Geometry.contDiff_covD htest).continuous
  have hPair := first_projection_weak_pairing hn hp hy ha (M := M) hCharge hm hY hTan
  dsimp only at hPair
  dsimp only
  rw [hPair, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact supported_integral_inner_abs_le (round n) (round_support n) hZ hDY
  · rw [abs_mul, abs_of_nonneg hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (supported_integral_inner_abs_le (round n) (round_support n)
        (Geometry.contDiff_gradS hy).continuous htest.continuous) hs

/-- The tensor in the multiplier error of (P:25) has genuine Hilbert–Schmidt
norm with no dimension factor. -/
theorem rank_one_hs_sq (u v : Amb n) :
    Geometry.hsSq ((innerSL ℝ v).smulRight u) = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  rw [Geometry.hsSq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ i, ∑ j, ‖⟪b j, ⟪v, b i⟫_ℝ • u⟫_ℝ‖ ^ 2) = _
  simp only [real_inner_smul_right, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
  rw [b.sum_sq_inner_right, ← Finset.sum_mul, b.sum_sq_inner_left]

/-- Pointwise product rule for the actual ambient representative of the
round covariant derivative. -/
theorem round_covariant_derivative_multiplier {m : Amb n → ℝ} {Y : Amb n → Amb n}
    (hm : ContDiff ℝ ∞ m) (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    covD (fun z => m z • Y z) x =
      (innerSL ℝ (gradS m x)).smulRight (proj x (Y x)) + m x • covD Y x := by
  unfold covD
  rw [fderiv_fun_smul (hm.differentiable (by simp) x) (hY.differentiable (by simp) x)]
  ext1 v
  change proj x (m x • (fderiv ℝ Y x (proj x v)) + (fderiv ℝ m x (proj x v)) • Y x) =
    ⟪gradS m x, v⟫_ℝ • proj x (Y x) + m x • proj x (fderiv ℝ Y x (proj x v))
  rw [map_add, map_smul, map_smul, ← inner_gradient_left,
    ← Geometry.proj_inner_swap x (gradient m x) v, add_comm]
  rfl

/-- The actual covariant multiplier bound in the squared dual estimate.
The tangency of the test field removes every dependence on the ambient
dimension. -/
theorem round_covariant_derivative_multiplier_bound {m : Amb n → ℝ} {Y : Amb n → Amb n}
    (hm : ContDiff ℝ ∞ m) (hY : ContDiff ℝ ∞ Y) {x : Amb n}
    (hTan : ⟪Y x, x⟫_ℝ = 0) :
    Geometry.hsSq (covD (fun z => m z • Y z) x) ≤
      2 * (‖gradS m x‖ ^ 2 * ‖Y x‖ ^ 2 + m x ^ 2 * Geometry.hsSq (covD Y x)) := by
  have hproj : proj x (Y x) = Y x := by
    change Y x - (n : ℝ)⁻¹ • (⟪x, Y x⟫_ℝ • x) = Y x
    rw [real_inner_comm (Y x) x, hTan, zero_smul, smul_zero, sub_zero]
  have hAdd (T U : End n) : Geometry.hsSq (T + U) ≤ 2 * (Geometry.hsSq T + Geometry.hsSq U) := by
    unfold Geometry.hsSq
    rw [map_add]
    let t := Geometry.tensorCoordinates T
    let u := Geometry.tensorCoordinates U
    have hTriangle : ‖t + u‖ ≤ ‖t‖ + ‖u‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hTriangle 2
    change ‖t + u‖ ^ 2 ≤ 2 * (‖t‖ ^ 2 + ‖u‖ ^ 2)
    nlinarith only [hsq, sq_nonneg (‖t‖ - ‖u‖)]
  rw [round_covariant_derivative_multiplier hm hY, hproj]
  refine (hAdd _ _).trans_eq ?_
  rw [rank_one_hs_sq, Geometry.hsSq_smul]

/-- The localized version of the first pairing in (P:25). Both source
norms are restricted to the support of the multiplier, where the ensuing
bounded-overlap sum can be applied. -/
theorem first_projection_weak_pairing_local_bound
    (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n} (hp : SmoothPair ρ A)
    {y a : Amb n → ℝ} (hy : ContDiff ℝ ∞ y) (ha : ContDiff ℝ ∞ a)
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ρ x * a x = -s * lapS y x)
    {m : Amb n → ℝ} (hm : ContDiff ℝ ∞ m)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    let f := M⁻¹ • a
    let test := fun x => m x • Y x
    |∫ x, ρ x * ⟪A x (gradS f x), test x⟫_ℝ ∂round n| ≤
      M⁻¹ * (Real.sqrt
          (∫ x in tsupport m, Geometry.hsSq (Geometry.correctedTensor ρ A s y a x) ∂round n) *
        Real.sqrt (∫ x in tsupport m, Geometry.hsSq (covD test x) ∂round n) +
        s * Real.sqrt (∫ x in tsupport m, ‖gradS y x‖ ^ 2 ∂round n) *
          Real.sqrt (∫ x in tsupport m, ‖test x‖ ^ 2 ∂round n)) := by
  let μ := (round n).restrict (tsupport m)
  let test := fun x => m x • Y x
  let Z := fun x => Geometry.tensorCoordinates (Geometry.correctedTensor ρ A s y a x)
  let DY := fun x => Geometry.tensorCoordinates (covD test x)
  have htest : ContDiff ℝ ∞ test := hm.smul hY
  have hZ : Continuous Z :=
    (LinearMap.continuous_of_finiteDimensional _).comp
      ((Geometry.contDiff_covD (Geometry.contDiff_gradS hy)).const_smul s |>.add
        ((hp.1.mul ha).smul (Geometry.contDiff_proj.sub hp.2.1))).continuous
  have hDY : Continuous DY :=
    (LinearMap.continuous_of_finiteDimensional _).comp (Geometry.contDiff_covD htest).continuous
  have hzeroTest (x : Amb n) (hx : x ∉ tsupport m) : test =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
    change m z • Y z = 0
    rw [show m z = 0 from hz, zero_smul]
  have hzeroDY (x : Amb n) (hx : x ∉ tsupport m) : DY x = 0 := by
    have hD : fderiv ℝ test x = 0 := by
      rw [(hzeroTest x hx).fderiv_eq]
      change fderiv ℝ (fun _ : Amb n => (0 : Amb n)) x = 0
      rw [fderiv_const_apply]
    have hd : covD test x = 0 := by
      unfold covD
      rw [hD]
      ext v
      simp
    change Geometry.tensorCoordinates (covD test x) = 0
    rw [hd, map_zero]
  have hZloc : (∫ x, ⟪Z x, DY x⟫_ℝ ∂μ) = ∫ x, ⟪Z x, DY x⟫_ℝ ∂round n :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzeroDY x hx, inner_zero_right])
  have hyLoc : (∫ x, ⟪gradS y x, test x⟫_ℝ ∂μ) = ∫ x, ⟪gradS y x, test x⟫_ℝ ∂round n :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [show test x = 0 from (hzeroTest x hx).eq_of_nhds, inner_zero_right])
  have hPair := first_projection_weak_pairing hn hp hy ha (M := M) hCharge hm hY hTan
  change (∫ x, ρ x * ⟪A x (gradS (M⁻¹ • a) x), test x⟫_ℝ ∂round n) =
    M⁻¹ * ((∫ x, ⟪Z x, DY x⟫_ℝ ∂round n) +
      s * ∫ x, ⟪gradS y x, test x⟫_ℝ ∂round n) at hPair
  rw [← hZloc, ← hyLoc] at hPair
  dsimp only
  rw [hPair, abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact supported_integral_inner_abs_le μ (ae_restrict_of_ae (round_support n)) hZ hDY
  · rw [abs_mul, abs_of_nonneg hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (supported_integral_inner_abs_le μ
      (ae_restrict_of_ae (round_support n)) (Geometry.contDiff_gradS hy).continuous htest.continuous) hs

end YauGap.Endpoint
