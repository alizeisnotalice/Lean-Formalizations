module

public import Gap.Recovery.HilbertDisplacementEnergy
public import Gap.Angular.KillingBivectorIdentity
public import Gap.Angular.TensorColumnEnergy

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

abbrev AnnulusBivector (n : ℕ) := Amb n ⊗[ℝ] Amb n

def bivectorBilinear (n : ℕ) : Amb n →L[ℝ] Amb n →L[ℝ] AnnulusBivector n :=
  (Real.sqrt 2)⁻¹ • ((TensorProduct.mkL ℝ (Amb n) (Amb n)) -
    (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)

theorem bivectorBilinear_apply (x w : Amb n) : bivectorBilinear n x w = bivector x w := rfl

/-- The adjoint of the normalized Killing map, genuinely bilinear
in the ambient position and the fixed-bivector test. -/
def normalizedKillingAdjoint (n : ℕ) : Amb n →L[ℝ] AnnulusBivector n →L[ℝ] Amb n :=
  (Real.sqrt (n:ℝ))⁻¹ •
    ((ContinuousLinearMap.adjoint : (Amb n →L[ℝ] AnnulusBivector n) ≃ₗᵢ[ℝ]
      (AnnulusBivector n →L[ℝ] Amb n)).toContinuousLinearMap.comp (bivectorBilinear n))

theorem normalizedKillingAdjoint_apply (x : Amb n) :
    normalizedKillingAdjoint n x =
      (bivectorBilinear n ((Real.sqrt (n:ℝ))⁻¹ • x)).adjoint := by
  change (Real.sqrt (n:ℝ))⁻¹ • (bivectorBilinear n x).adjoint = _
  rw [map_smul]
  exact ((ContinuousLinearMap.adjoint : (Amb n →L[ℝ] AnnulusBivector n) ≃ₗᵢ[ℝ]
    (AnnulusBivector n →L[ℝ] Amb n)).map_smul _ _).symm

theorem normalizedKillingAdjoint_pair (x w : Amb n) (Z : AnnulusBivector n) :
    ⟪w, normalizedKillingAdjoint n x Z⟫_ℝ = ⟪sphereBivector n x w,Z⟫_ℝ := by
  rw [normalizedKillingAdjoint_apply,ContinuousLinearMap.adjoint_inner_right,bivectorBilinear_apply]
  rfl

theorem normalizedKillingAdjoint_tangent (x : Amb n) (Z : AnnulusBivector n) :
    ⟪normalizedKillingAdjoint n x Z,x⟫_ℝ = 0 := by
  rw [real_inner_comm, normalizedKillingAdjoint_pair,sphereBivector,bivector_smul_left]
  simp [bivector]

theorem normalizedKillingAdjoint_norm (x : Amb n) (Z : AnnulusBivector n) :
    ‖normalizedKillingAdjoint n x Z‖ ≤ (Real.sqrt (n:ℝ))⁻¹ * ‖x‖ * ‖Z‖ := by
  let T := bivectorBilinear n ((Real.sqrt (n:ℝ))⁻¹ • x)
  have hs : ‖(Real.sqrt (n:ℝ))⁻¹ • x‖ = (Real.sqrt (n:ℝ))⁻¹ * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hOp : ‖T‖ ≤ (Real.sqrt (n:ℝ))⁻¹ * ‖x‖ := by
    apply T.opNorm_le_bound (by positivity)
    intro w
    change ‖bivector ((Real.sqrt (n:ℝ))⁻¹ • x) w‖ ≤ _
    exact (norm_bivector_le _ _).trans_eq (by rw [hs])
  rw [normalizedKillingAdjoint_apply]
  change ‖T.adjoint Z‖ ≤ _
  exact (T.adjoint.le_opNorm Z).trans (mul_le_mul_of_nonneg_right
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hOp) (norm_nonneg _))

theorem normalizedKillingAdjoint_canonical_norm (hn : 0 < n)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (Z : AnnulusBivector n) :
    ‖normalizedKillingAdjoint n x Z‖ ≤ ‖Z‖ := by
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  simpa only [hx,inv_mul_cancel₀ (Real.sqrt_pos.mpr hn₀).ne',one_mul] using
    normalizedKillingAdjoint_norm x Z

theorem normalizedKillingAdjoint_covD_sq (hn : 2 ≤ n) {Z : Amb n → AnnulusBivector n}
    (hZ : ContDiff ℝ ∞ Z) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    hsSq (covD (fun x => normalizedKillingAdjoint n x (Z x)) x) ≤
      4*‖Z x‖^2+2*fixedSpaceGradientEnergy Z x := by
  let B := normalizedKillingAdjoint n
  let Y := fun x => B x (Z x)
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let D := fderiv ℝ Z x
  have hF (w : Amb n) : fderiv ℝ Y x w = B w (Z x)+B x (D w) := by
    have hf := B.hasFDerivAt.clm_apply (hZ.differentiable (by simp) x).hasFDerivAt
    simpa [Y,D,add_comm] using congrArg (fun T : Amb n →L[ℝ] Amb n => T w) hf.fderiv
  have h' (i : Fin (n+2)) :
      ‖covD Y x (e i)‖^2 ≤ 2*(1/(n:ℝ)*‖Z x‖^2 + ‖D (proj x (e i))‖^2) := by
    let w := proj x (e i)
    have hproj (v : Amb n) : ‖proj x v‖ ≤ ‖v‖ := by
      have h := abs_real_inner_le_norm (proj x v) v
      rw [inner_proj_norm (by omega : 0 < n) hx,abs_of_nonneg (sq_nonneg _)] at h
      nlinarith only [h,norm_nonneg (proj x v),norm_nonneg v]
    have hw : ‖w‖ ≤ 1 :=
      (hproj (e i)).trans_eq (e.norm_eq_one i)
    have h₁ := (normalizedKillingAdjoint_norm w (Z x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) (norm_nonneg _))
    have h₂ := normalizedKillingAdjoint_canonical_norm (by omega : 0 < n) hx (D w)
    have hCov : covD Y x (e i) = proj x (fderiv ℝ Y x w) := rfl
    rw [hCov,hF]
    have hN := (hproj (B w (Z x)+B x (D w))).trans
      ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hN 2
    have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hR : ((Real.sqrt (n:ℝ))⁻¹ * 1 * ‖Z x‖)^2 = 1/(n:ℝ)*‖Z x‖^2 := by
      rw [mul_one,mul_pow,inv_pow,Real.sq_sqrt hn₀,one_div]
    refine hSq.trans ?_
    nlinarith only [hR,sq_nonneg (((Real.sqrt (n:ℝ))⁻¹ * 1 * ‖Z x‖) - ‖D w‖)]
  rw [hsSq_eq_sum_columns]
  change (∑ i, ‖covD Y x (e i)‖^2) ≤ _
  refine (Finset.sum_le_sum fun i _ => h' i).trans ?_
  simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 2*(1/(n:ℝ)*(((n+2:ℕ):ℝ)*‖Z x‖^2))+2*fixedSpaceGradientEnergy Z x ≤ _
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : ((n:ℝ)+2)/(n:ℝ) ≤ 2 := (div_le_iff₀ hn₀).mpr (by linarith)
  have hh : 2*(1/(n:ℝ)*(((n+2:ℕ):ℝ)*‖Z x‖^2)) ≤ 4*‖Z x‖^2 := by
    calc
      _ = (2*(((n:ℝ)+2)/(n:ℝ)))*‖Z x‖^2 := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact add_le_add hh le_rfl

end YauGap.Recovery
