module

public import Gap.Geometry.RoundOneForm

/-! # Polarization of Bochner against a smooth tangent vector field -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem contDiff_covD {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (covD Y) :=
  contDiff_proj.clm_comp ((hY.fderiv_right (by simp)).clm_comp contDiff_proj)

theorem contDiff_divS {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (divS Y) := by
  change ContDiff ℝ ∞ (fun x => LinearMap.trace ℝ (Amb n) (covD Y x).toLinearMap)
  simp_rw [← Hodge.traceCLM_apply]
  exact (Hodge.traceCLM n).contDiff.comp (contDiff_covD hY)

theorem covD_add {Y W : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (hW : ContDiff ℝ ∞ W)
    (x : Amb n) : covD (Y + W) x = covD Y x + covD W x := by
  unfold covD
  rw [fderiv_add (hY.differentiable (by simp) x) (hW.differentiable (by simp) x)]
  ext1 z
  change proj x ((fderiv ℝ Y x (proj x z)) + (fderiv ℝ W x (proj x z))) =
    proj x (fderiv ℝ Y x (proj x z)) + proj x (fderiv ℝ W x (proj x z))
  exact map_add _ _ _

theorem divS_add {Y W : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (hW : ContDiff ℝ ∞ W)
    (x : Amb n) : divS (Y + W) x = divS Y x + divS W x := by
  rw [divS, covD_add hY hW, ContinuousLinearMap.toLinearMap_add, map_add]
  rfl

theorem alternating_add_symmetric (S T : End n)
    (hS : ∀ u v, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) :
    Hodge.alternatingNormSquared (S + T) = Hodge.alternatingNormSquared T := by
  unfold Hodge.alternatingNormSquared
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  let e := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  change (⟪e i, S (e j) + T (e j)⟫_ℝ - ⟪e j, S (e i) + T (e i)⟫_ℝ) ^ 2 = _
  simp only [inner_add_right]
  rw [← hS (e i) (e j), real_inner_comm (e j) (S (e i))]
  ring

private theorem integral_norm_add_sq_on_round {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hn : 0 < n) {f g : Amb n → V}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x, ‖f x + g x‖ ^ 2 ∂round n) =
      (∫ x, ‖f x‖ ^ 2 ∂round n) + (∫ x, ‖g x‖ ^ 2 ∂round n) +
        2 * ∫ x, ⟪f x, g x⟫_ℝ ∂round n := by
  have hRound := isotropic_round_stress hn
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (round n) := hRound.integrable (hf.norm.pow 2)
  have hj : Integrable (fun x => ‖g x‖ ^ 2) (round n) := hRound.integrable (hg.norm.pow 2)
  have hk : Integrable (fun x => ⟪f x, g x⟫_ℝ) (round n) := hRound.integrable (hf.inner hg)
  have hs : Integrable (fun x => ‖f x‖ ^ 2 + ‖g x‖ ^ 2) (round n) := hi.add hj
  have hp (x : Amb n) : ‖f x + g x‖ ^ 2 = ‖f x‖ ^ 2 + ‖g x‖ ^ 2 + 2 * ⟪f x, g x⟫_ℝ := by
    rw [norm_add_sq_real]
    ring
  simp_rw [hp]
  rw [integral_add hs (hk.const_mul 2), integral_add hi hj, integral_const_mul]

/-- The integrated Ricci commutator `div Hess f = d Δf + df` against each
smooth tangent test field. The curvature coefficient is exactly one. -/
theorem round_mixed_bochner (hn : 0 < n) {f : Amb n → ℝ} {Y : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, ⟪tensorCoordinates (hessS f x), tensorCoordinates (covD Y x)⟫_ℝ ∂round n) +
      (∫ x, ⟪gradS f x, Y x⟫_ℝ ∂round n) = ∫ x, lapS f x * divS Y x ∂round n := by
  let G := gradS f
  have hG : ContDiff ℝ ∞ G := contDiff_gradS hf
  have hSumTan (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
      ⟪(G + Y) x, x⟫_ℝ = 0 := by
    simp only [Pi.add_apply, inner_add_left, hTan x hx]
    change ⟪proj x (gradient f x), x⟫_ℝ + 0 = 0
    rw [proj_tangent hn hx, add_zero]
  have hB := round_oneForm_bochner (Y := G + Y) hn (hG.add hY) hSumTan
  have hYB := round_oneForm_bochner hn hY hTan
  have hFB := round_bochner hn hf
  have hCurl :
      (fun x => Hodge.alternatingNormSquared (covD (G + Y) x)) =ᵐ[round n]
        fun x => Hodge.alternatingNormSquared (covD Y x) := by
    filter_upwards [round_support n] with x hx
    rw [covD_add hG hY]
    exact alternating_add_symmetric _ _ (hessS_symmetric hn hx hf)
  rw [integral_congr_ae hCurl] at hB
  let F : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  have hF : Continuous F := LinearMap.continuous_of_finiteDimensional _
  have hCov : (∫ x, hsSq (covD (G + Y) x) ∂round n) =
      (∫ x, hsSq (hessS f x) ∂round n) + (∫ x, hsSq (covD Y x) ∂round n) +
        2 * ∫ x, ⟪F (hessS f x), F (covD Y x)⟫_ℝ ∂round n := by
    simp_rw [covD_add hG hY, hsSq, map_add]
    exact integral_norm_add_sq_on_round hn (hF.comp (contDiff_covD hG).continuous)
      (hF.comp (contDiff_covD hY).continuous)
  have hVec : (∫ x, ‖(G + Y) x‖ ^ 2 ∂round n) =
      (∫ x, ‖G x‖ ^ 2 ∂round n) + (∫ x, ‖Y x‖ ^ 2 ∂round n) +
        2 * ∫ x, ⟪G x, Y x⟫_ℝ ∂round n :=
    integral_norm_add_sq_on_round hn hG.continuous hY.continuous
  have hScalar : (∫ x, divS (G + Y) x ^ 2 ∂round n) =
      (∫ x, lapS f x ^ 2 ∂round n) + (∫ x, divS Y x ^ 2 ∂round n) +
        2 * ∫ x, lapS f x * divS Y x ∂round n := by
    simp_rw [divS_add hG hY]
    simpa only [lapS, G, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
      using integral_norm_add_sq_on_round hn (contDiff_divS hG).continuous (contDiff_divS hY).continuous
  rw [hCov, hVec, hScalar] at hB
  change (∫ x, ⟪F (hessS f x), F (covD Y x)⟫_ℝ ∂round n) +
      (∫ x, ⟪G x, Y x⟫_ℝ ∂round n) = _ 
  change (∫ x, hsSq (hessS f x) ∂round n) + (∫ x, ‖G x‖ ^ 2 ∂round n) = _ at hFB
  linarith

end YauGap.Geometry
