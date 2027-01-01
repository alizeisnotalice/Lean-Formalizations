module

public import Gap.Endpoint.LogMajorantTrace
public import Gap.Endpoint.ProjectionDual
public import Gap.Geometry.TensorHeatInfinitesimal

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory InnerProductSpace Geometry
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

theorem round_tangent_derivative_ambient_split (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (fderiv ℝ Y x).comp (proj x) =
      covD Y x - (n : ℝ)⁻¹ • (rankOne ℝ x (Y x)) := by
  have hO : ContDiff ℝ ∞ (fun y => ⟪Y y,y⟫_ℝ) := hY.inner ℝ contDiff_id
  have hO₀ (u : Amb n) : fderiv ℝ (fun y => ⟪Y y,y⟫_ℝ) x (proj x u) = 0 := by
    rw [fderiv_eqOn_round_tangent hn hO contDiff_const hTan hx (proj_tangent hn hx u),
      fderiv_const_apply]
    rfl
  ext1 u
  have hNe := hO₀ u
  change fderiv ℝ (fun y => ⟪Y y, id y⟫_ℝ) x (proj x u) = 0 at hNe
  rw [fderiv_inner_apply ℝ (hY.differentiable (by simp) x)
    (differentiableAt_id (𝕜 := ℝ)), fderiv_id, ContinuousLinearMap.id_apply] at hNe
  have hYS : ⟪Y x, proj x u⟫_ℝ = ⟪Y x,u⟫_ℝ := by
    rw [← proj_inner_swap, show proj x (Y x) = Y x by
      change Y x - (n : ℝ)⁻¹ • (⟪x,Y x⟫_ℝ • x) = Y x
      rw [real_inner_comm (Y x) x, hTan x hx, zero_smul, smul_zero, sub_zero]]
  simp only [id_eq] at hNe
  rw [hYS, real_inner_comm x (fderiv ℝ Y x (proj x u))] at hNe
  change fderiv ℝ Y x (proj x u) =
    proj x (fderiv ℝ Y x (proj x u)) - (n : ℝ)⁻¹ • (⟪Y x,u⟫_ℝ • x)
  let v := fderiv ℝ Y x (proj x u)
  change v = proj x v - (n : ℝ)⁻¹ • (⟪Y x,u⟫_ℝ • x)
  rw [proj_apply, show ⟪x, v⟫_ℝ = -⟪Y x,u⟫_ℝ by linarith only [hNe],
    neg_smul, smul_neg, sub_neg_eq_add, add_sub_cancel_right]

theorem round_coordinate_gradient_energy (Y : Amb n → Amb n) (hY : ContDiff ℝ ∞ Y)
    (x : Amb n) :
    let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    (∑ i, ‖gradS (fun y => ⟪b i,Y y⟫_ℝ) x‖^2) =
      hsSq ((fderiv ℝ Y x).comp (proj x)) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let H := (fderiv ℝ Y x).comp (proj x)
  have hm (i j : Fin (n+2)) :
      ⟪b j, gradS (fun y => ⟪b i,Y y⟫_ℝ) x⟫_ℝ = ⟪b i, H (b j)⟫_ℝ := by
    rw [real_inner_comm (gradS (fun y => ⟪b i,Y y⟫_ℝ) x) (b j),gradS,proj_inner_swap,
      inner_gradient_left]
    change fderiv ℝ (fun y => ⟪(fun _ : Amb n => b i) y, Y y⟫_ℝ) x (proj x (b j)) =
      ⟪b i, fderiv ℝ Y x (proj x (b j))⟫_ℝ
    rw [fderiv_inner_apply ℝ (differentiableAt_const (b i)) (hY.differentiable (by simp) x),
      fderiv_const_apply]
    simp
  change (∑ i, ‖gradS (fun y => ⟪b i,Y y⟫_ℝ) x‖^2) = hsSq H
  rw [hsSq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  trans ∑ i, ∑ j, ‖⟪b i,H (b j)⟫_ℝ‖^2
  · apply Finset.sum_congr rfl
    intro i hi
    simp_rw [← hm i]
    simpa only [Real.norm_eq_abs,sq_abs] using (b.sum_sq_inner_right (gradS (fun y => ⟪b i,Y y⟫_ℝ) x)).symm
  · rw [Finset.sum_comm]
    rfl

/-- Every scalar round multiplier estimate with the scale (t) lifts to
actual tangent fields. The ambient coordinate derivatives have exactly
the normal term from the round second fundamental form. -/
theorem round_integrable_multiplier_to_tangent (hn : 0 < n) {t C : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hC : 0 ≤ C) {F : Amb n → ℝ} (hF : Integrable F (round n))
    (hScalar : ∀ q : Amb n → ℝ, ContDiff ℝ ∞ q →
      (∫ x, F x * q x^2 ∂round n) ≤ C * ∫ x, t⁻¹*q x^2+‖gradS q x‖^2 ∂round n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, F x * ‖Y x‖^2 ∂round n) ≤ 3*C*roundFieldCost n t Y := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let q (i : Fin (n+2)) (x : Amb n) := ⟪b i,Y x⟫_ℝ
  let D := fun x => hsSq (covD Y x)
  let V := fun x => ‖Y x‖^2
  let S := fun x => ∑ i, ‖gradS (q i) x‖^2
  have hq (i : Fin (n+2)) : ContDiff ℝ ∞ (q i) := contDiff_const.inner ℝ hY
  have hV (x : Amb n) : (∑ i, q i x^2) = V x := by
    simpa only [q, Real.norm_eq_abs, sq_abs] using b.sum_sq_inner_right (Y x)
  let hRound := isotropic_round_stress hn
  have hLeft :
      (∫ x, F x*V x ∂round n) = ∑ i, ∫ x, F x*q i x^2 ∂round n := by
    have hi (i : Fin (n+2)) : Integrable (fun x => F x*q i x^2) (round n) := by
      obtain ⟨M,hM⟩ := Moving.norm_ae_bounded_round (round_support n) ((hq i).continuous.pow 2).continuousOn
      exact hF.mul_bdd ((hq i).continuous.pow 2).aestronglyMeasurable hM
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp only [← Finset.mul_sum,hV]
  have hRight :
      (∑ i, (∫ x, t⁻¹*q i x^2+‖gradS (q i) x‖^2 ∂round n)) =
        ∫ x, t⁻¹*V x+S x ∂round n := by
    have hi (i : Fin (n+2)) : Integrable (fun x => t⁻¹*q i x^2+‖gradS (q i) x‖^2) (round n) :=
      hRound.integrable ((((hq i).continuous.pow 2).const_mul _).add
        ((contDiff_gradS (hq i)).continuous.norm.pow 2))
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,hV]
    rfl
  have hSum := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin (n+2)) _ => hScalar (q i) (hq i))
  rw [← hLeft, ← Finset.mul_sum, hRight] at hSum
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hP (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      t⁻¹*V x+S x ≤ 3*(t⁻¹*V x+D x) := by
    have hSplit := round_tangent_derivative_ambient_split hn hY hTan hx
    have hRank : hsSq ((n : ℝ)⁻¹ • rankOne ℝ x (Y x)) ≤ V x := by
      rw [Geometry.hsSq_smul]
      have hRank' := rank_one_hs_sq (n := n) x (Y x)
      change hsSq (rankOne ℝ x (Y x)) = _ at hRank'
      rw [hRank',hx,Real.sq_sqrt (by positivity)]
      change ((n : ℝ)⁻¹)^2 * (V x * n) ≤ _
      have hn' : 0 < (n : ℝ) := by positivity
      calc
        _ = (n : ℝ)⁻¹ * V x := by field_simp [hn'.ne']
        _ ≤ 1 * V x := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hN) (sq_nonneg _)
        _ = _ := one_mul _
    have hSplitBound : S x ≤ 2 * (D x + V x) := by
      change (∑ i, ‖gradS (fun y => ⟪b i,Y y⟫_ℝ) x‖^2) ≤ _
      rw [round_coordinate_gradient_energy Y hY x,hSplit]
      change ‖Geometry.tensorCoordinates (covD Y x - (n : ℝ)⁻¹ • rankOne ℝ x (Y x))‖^2 ≤
        2 * (‖Geometry.tensorCoordinates (covD Y x)‖^2 + V x)
      rw [map_sub]
      change ‖Geometry.tensorCoordinates ((n : ℝ)⁻¹ • rankOne ℝ x (Y x))‖^2 ≤ V x at hRank
      have hTriangle := norm_sub_le (Geometry.tensorCoordinates (covD Y x))
        (Geometry.tensorCoordinates ((n : ℝ)⁻¹ • rankOne ℝ x (Y x)))
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hTriangle 2
      nlinarith only [hSq,hRank,sq_nonneg
        (‖Geometry.tensorCoordinates (covD Y x)‖ - ‖Geometry.tensorCoordinates ((n : ℝ)⁻¹ • rankOne ℝ x (Y x))‖)]
    have hInv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht₁
    have hVV := mul_le_mul_of_nonneg_right hInv (sq_nonneg ‖Y x‖)
    have hDx : 0 ≤ D x := sq_nonneg _
    change 1 * V x ≤ t⁻¹ * V x at hVV
    linarith only [hVV,hDx,hSplitBound]
  have hS : Continuous S := continuous_finsetSum _ fun i _ => (contDiff_gradS (hq i)).continuous.norm.pow 2
  have hD : Continuous D := (((LinearMap.continuous_of_finiteDimensional
    (Geometry.tensorCoordinates (n := n))).comp (contDiff_covD hY).continuous).norm.pow 2)
  have hT := integral_mono_ae
    (hRound.integrable (((hY.continuous.norm.pow 2).const_mul t⁻¹).add hS))
    (hRound.integrable ((((hY.continuous.norm.pow 2).const_mul t⁻¹).add hD).const_mul 3))
    ((round_support n).mono hP)
  change (∫ x, t⁻¹*V x+S x ∂round n) ≤ (∫ x, 3*(t⁻¹*V x+D x) ∂round n) at hT
  rw [integral_const_mul] at hT
  exact hSum.trans ((mul_le_mul_of_nonneg_left hT hC).trans_eq (by unfold roundFieldCost; ring))

theorem round_scalar_multiplier_to_tangent (hn : 0 < n) {t C : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (hC : 0 ≤ C) {F : Amb n → ℝ} (hF : Continuous F)
    (hScalar : ∀ q : Amb n → ℝ, ContDiff ℝ ∞ q →
      (∫ x, F x * q x^2 ∂round n) ≤ C * ∫ x, t⁻¹*q x^2+‖gradS q x‖^2 ∂round n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    (∫ x, F x * ‖Y x‖^2 ∂round n) ≤ 3*C*roundFieldCost n t Y :=
  round_integrable_multiplier_to_tangent hn ht ht₁ hC ((isotropic_round_stress hn).integrable hF) hScalar hY hTan

end YauGap.Endpoint
