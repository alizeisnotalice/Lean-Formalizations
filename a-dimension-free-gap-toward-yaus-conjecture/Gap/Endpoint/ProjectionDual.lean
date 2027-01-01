module

public import Gap.Endpoint.ProjectionPairing

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set InnerProductSpace Geometry
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-- The physical first-order round norm squared at the heat scale (t). -/
def roundFieldCost (n : ℕ) (t : ℝ) (Y : Amb n → Amb n) : ℝ :=
  ∫ x, t⁻¹ * ‖Y x‖ ^ 2 + hsSq (covD Y x) ∂round n

/-- The dual norm of a volume source tested against genuine smooth round
tangent vector fields at scale (t). -/
def roundTangentDualNorm (n : ℕ) (t : ℝ) (X : Amb n → Amb n) : ℝ :=
  sSup {v | ∃ Y : Amb n → Amb n, ContDiff ℝ ∞ Y ∧
    (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) ∧
    roundFieldCost n t Y ≤ 1 ∧ v = |∫ x, ⟪X x, Y x⟫_ℝ ∂round n|}

theorem roundTangentDualNorm_nonneg (n : ℕ) (t : ℝ) (X : Amb n → Amb n) :
    0 ≤ roundTangentDualNorm n t X := by
  unfold roundTangentDualNorm
  exact Real.sSup_nonneg (fun v hv => by obtain ⟨_, _, _, _, rfl⟩ := hv; positivity)

set_option maxHeartbeats 500000 in
/-- The squared first dual estimate of (P:25) on the physical sphere.
The only auxiliary inequality is the integrated multiplier budget
for (dm), with the same tested first-order norm. -/
theorem actual_first_projection_dual_bound (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    {y a m : Amb n → ℝ} (hy : ContDiff ℝ ∞ y) (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    {s t M B Cdm : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hM : 0 < M) (hB : 0 ≤ B)
    (hCdm : 0 ≤ Cdm)
    (hCharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * a x = -s * lapS y x)
    (hBound : ∀ x, ‖x‖ = Real.sqrt n → |m x| ≤ B)
    (hMultiplier : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) →
      (∫ x, ‖gradS m x‖ ^ 2 * ‖Y x‖ ^ 2 ∂round n) ≤ Cdm * roundFieldCost n t Y) :
    let X := fun x => (ρ x * m x) • A x (gradS (M⁻¹ • a) x)
    let Z := fun x => hsSq (correctedTensor ρ A s y a x)
    (roundTangentDualNorm n t X) ^ 2 ≤
      (M⁻¹)^2 * (4 * (Cdm+B^2) * (∫ x in tsupport m, Z x ∂round n) +
      2 * s^2 * B^2 * t * (∫ x in tsupport m, ‖gradS y x‖ ^ 2 ∂round n)) := by
  let X := fun x => (ρ x * m x) • A x (gradS (M⁻¹ • a) x)
  let Z := fun x => hsSq (correctedTensor ρ A s y a x)
  let LZ := ∫ x in tsupport m, Z x ∂round n
  let LY := ∫ x in tsupport m, ‖gradS y x‖ ^ 2 ∂round n
  let K := (M⁻¹)^2 * (4 * (Cdm+B^2) * LZ + 2 * s^2 * B^2 * t * LY)
  have hLZ : 0 ≤ LZ := integral_nonneg fun _ => sq_nonneg _
  have hLY : 0 ≤ LY := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hSqrt : roundTangentDualNorm n t X ≤ Real.sqrt K := by
    apply Real.sSup_le
    · rintro v ⟨Y, hY, hTan, hCost, rfl⟩
      let W := fun x => m x • Y x
      let LD := ∫ x in tsupport m, hsSq (covD W x) ∂round n
      let LW := ∫ x in tsupport m, ‖W x‖ ^ 2 ∂round n
      let VG := ∫ x, ‖Y x‖ ^ 2 ∂round n
      let DG := ∫ x, hsSq (covD Y x) ∂round n
      let hRound := isotropic_round_stress hn
      have hVG : 0 ≤ VG := integral_nonneg fun _ => sq_nonneg _
      have hDG : 0 ≤ DG := integral_nonneg fun _ => sq_nonneg _
      have hLD : 0 ≤ LD := integral_nonneg fun _ => sq_nonneg _
      have hLW : 0 ≤ LW := integral_nonneg fun _ => sq_nonneg _
      have hW : ContDiff ℝ ∞ W := hm.smul hY
      have hG : Integrable (fun x => ‖Y x‖ ^ 2) (round n) := hRound.integrable (hY.continuous.norm.pow 2)
      have hDV : Continuous (fun x => hsSq (covD Y x)) :=
        ((LinearMap.continuous_of_finiteDimensional _).comp
          (Geometry.contDiff_covD hY).continuous).norm.pow 2
      have hDW : Continuous (fun x => hsSq (covD W x)) :=
        ((LinearMap.continuous_of_finiteDimensional _).comp
          (Geometry.contDiff_covD hW).continuous).norm.pow 2
      have hCostEq : roundFieldCost n t Y = t⁻¹ * VG + DG := by
        rw [roundFieldCost, integral_add (hG.const_mul t⁻¹) (hRound.integrable hDV), integral_const_mul]
      have hVGT : VG ≤ t := by
        have ht' : t⁻¹ * VG ≤ 1 := le_trans (le_add_of_nonneg_right hDG) (hCostEq ▸ hCost)
        have hInv : 0 < t⁻¹ := inv_pos.mpr ht
        exact le_of_mul_le_mul_left (ht' |>.trans_eq (inv_mul_cancel₀ ht.ne').symm) hInv
      have hDGT : DG ≤ 1 :=
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) hVG)).trans (hCostEq ▸ hCost)
      have hBoundSquared (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : m x ^ 2 ≤ B^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBound x hx) _
      have hLW' : LW ≤ B^2 * t := by
        have h₁ : LW ≤ ∫ x, ‖W x‖^2 ∂round n := by
          apply setIntegral_le_integral (hRound.integrable (hW.continuous.norm.pow 2))
          exact ae_of_all _ fun _ => sq_nonneg _
        have h₂ : (∫ x, ‖W x‖^2 ∂round n) ≤ B^2 * VG := by
          rw [← integral_const_mul]
          apply integral_mono_ae (hRound.integrable (hW.continuous.norm.pow 2)) (hG.const_mul _)
          filter_upwards [round_support n] with x hx
          change ‖m x • Y x‖ ^ 2 ≤ B^2 * ‖Y x‖ ^ 2
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_right (hBoundSquared x hx) (sq_nonneg _)
        exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left hVGT (sq_nonneg _)))
      have hLD' : LD ≤ 2 * (Cdm+B^2) := by
        let F := fun x => ‖gradS m x‖ ^ 2 * ‖Y x‖ ^ 2
        let E := fun x => hsSq (covD Y x)
        have hF : Integrable F (round n) := hRound.integrable
          (((Geometry.contDiff_gradS hm).continuous.norm.pow 2).mul (hY.continuous.norm.pow 2))
        have hE : Integrable E (round n) := hRound.integrable hDV
        have h₁ : LD ≤ ∫ x, hsSq (covD W x) ∂round n := by
          apply setIntegral_le_integral (hRound.integrable hDW)
          exact ae_of_all _ fun _ => sq_nonneg _
        have h₂ : (∫ x, hsSq (covD W x) ∂round n) ≤
            2 * (∫ x, F x ∂round n) + (2*B^2) * DG := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hF.const_mul 2) (hE.const_mul _)]
          apply integral_mono_ae (hRound.integrable hDW) ((hF.const_mul 2).add (hE.const_mul _))
          filter_upwards [round_support n] with x hx
          have hstep := round_covariant_derivative_multiplier_bound hm hY (hTan x hx)
          have hmul : m x ^ 2 * E x ≤ B ^ 2 * E x :=
            mul_le_mul_of_nonneg_right (hBoundSquared x hx) (sq_nonneg _)
          change hsSq (covD W x) ≤ 2 * F x + (2*B^2) * E x
          change hsSq (covD W x) ≤ 2 * (F x + m x ^ 2 * E x) at hstep
          linarith only [hstep, hmul]
        have h₃ := (hMultiplier Y hY hTan).trans (mul_le_of_le_one_right hCdm hCost)
        have h₄ := mul_le_mul_of_nonneg_left hDGT (show 0 ≤ 2*B^2 by positivity)
        exact h₁.trans (h₂.trans (by linarith only [h₃,h₄]))
      have hpair := first_projection_weak_pairing_local_bound hn h hy ha hs hM hCharge hm hY hTan
      have heq (x : Amb n) : ⟪X x, Y x⟫_ℝ = ρ x * ⟪A x (gradS (M⁻¹ • a) x), W x⟫_ℝ := by
        simp only [X,W,real_inner_smul_left,real_inner_smul_right]
        ring
      simp_rw [heq]
      change |∫ x, ρ x * ⟪A x (gradS (M⁻¹ • a) x), W x⟫_ℝ ∂round n| ≤ Real.sqrt K
      have hpair' : |∫ x, ρ x * ⟪A x (gradS (M⁻¹ • a) x), W x⟫_ℝ ∂round n| ≤
          M⁻¹ * (Real.sqrt LZ * Real.sqrt LD + s * Real.sqrt LY * Real.sqrt LW) := hpair
      apply hpair'.trans
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hK, mul_pow]
      have hsq₁ : (Real.sqrt LZ * Real.sqrt LD)^2 = LZ * LD := by
        rw [mul_pow,Real.sq_sqrt hLZ,Real.sq_sqrt hLD]
      have hsq₂ : (s * Real.sqrt LY * Real.sqrt LW)^2 = s^2 * LY * LW := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hLY,Real.sq_sqrt hLW]
      have hcomp :
          (Real.sqrt LZ * Real.sqrt LD + s * Real.sqrt LY * Real.sqrt LW)^2 ≤
            2 * ((Real.sqrt LZ * Real.sqrt LD)^2 + (s * Real.sqrt LY * Real.sqrt LW)^2) := by
        nlinarith only [sq_nonneg (Real.sqrt LZ * Real.sqrt LD - s * Real.sqrt LY * Real.sqrt LW)]
      rw [hsq₁, hsq₂] at hcomp
      apply (mul_le_mul_of_nonneg_left hcomp (sq_nonneg M⁻¹)).trans
      have hlim : 2 * (LZ * LD + s^2 * LY * LW) ≤
          4 * (Cdm+B^2) * LZ + 2 * s^2 * B^2 * t * LY := by
        nlinarith only [mul_le_mul_of_nonneg_left hLD' hLZ,
          mul_le_mul_of_nonneg_left hLW' (mul_nonneg (sq_nonneg s) hLY)]
      simpa only [K, inv_pow] using
        mul_le_mul_of_nonneg_left hlim (sq_nonneg M⁻¹)
    · exact Real.sqrt_nonneg _
  exact ((sq_le_sq₀ (roundTangentDualNorm_nonneg n t X) (Real.sqrt_nonneg _)).mpr hSqrt)
    |>.trans_eq (Real.sq_sqrt hK)
 
end YauGap.Endpoint
