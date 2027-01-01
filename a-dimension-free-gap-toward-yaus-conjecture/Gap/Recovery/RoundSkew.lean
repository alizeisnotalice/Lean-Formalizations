module

public import Gap.Recovery.Skew
public import Gap.Recovery.RoundPositiveTrace
public import Gap.Geometry.RoundOneForm
public import Gap.Geometry.TensorDivergence
public import Mathlib.Topology.Instances.Matrix

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry
open scoped ContDiff InnerProductSpace

def orthonormalMatrix {n : ℕ} (T : End n) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  fun i j => ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ

theorem orthonormalMatrix_symm {n : ℕ} (T : End n)
    (hT : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) : (orthonormalMatrix T).IsSymm := by
  ext i j
  change ⟪coordinateVector i, T (coordinateVector j)⟫_ℝ =
    ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ
  rw [← hT]
  exact real_inner_comm (coordinateVector j) (T (coordinateVector i))

theorem tensorPair_orthonormalMatrix {n : ℕ} (S T : End n) :
    tensorPair (orthonormalMatrix S) (orthonormalMatrix T) =
      ⟪tensorCoordinates S, tensorCoordinates T⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  unfold tensorPair
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  change ⟪coordinateVector j, S (coordinateVector i)⟫_ℝ * ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ =
      ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ * ⟪coordinateVector j, S (coordinateVector i)⟫_ℝ
  exact mul_comm _ _

theorem tensorSq_orthonormalMatrix {n : ℕ} (T : End n) :
    tensorSq (orthonormalMatrix T) = hsSq T :=
  (tensorPair_orthonormalMatrix T T).trans (real_inner_self_eq_norm_sq _)

theorem continuous_orthonormalMatrix {n : ℕ} :
    Continuous (orthonormalMatrix : End n → Matrix (Fin (n+2)) (Fin (n+2)) ℝ) := by
  apply continuous_matrix
  intro i j
  exact continuous_const.inner (continuous_id.clm_apply continuous_const)

theorem continuous_tensorPair {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    {A B : X → Matrix ι ι ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => tensorPair (A x) (B x)) := by
  unfold tensorPair
  apply continuous_finsetSum _ fun i _ => ?_
  apply continuous_finsetSum _ fun j _ => ?_
  exact (hA.matrix_elem i j).mul (hB.matrix_elem i j)

theorem continuous_symPart_matrix {ι : Type*} :
    Continuous (symPart : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  apply continuous_matrix
  intro i j
  have h₁ : Continuous (fun A : Matrix ι ι ℝ => A i j) := continuous_id.matrix_elem i j
  have h₂ : Continuous (fun A : Matrix ι ι ℝ => A j i) := continuous_id.matrix_elem j i
  exact (h₁.add h₂).div_const 2

theorem continuous_skewPart_matrix {ι : Type*} :
    Continuous (skewPart : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  apply continuous_matrix
  intro i j
  have h₁ : Continuous (fun A : Matrix ι ι ℝ => A i j) := continuous_id.matrix_elem i j
  have h₂ : Continuous (fun A : Matrix ι ι ℝ => A j i) := continuous_id.matrix_elem j i
  exact (h₁.sub h₂).div_const 2

theorem tensorPair_transpose_eq_hsSq_sub_alternating {n : ℕ} (T : End n) :
    tensorPair (orthonormalMatrix T) (orthonormalMatrix T).transpose =
      hsSq T - Hodge.alternatingNormSquared T := by
  rw [← tensorSq_orthonormalMatrix]
  simp only [tensorSq, tensorPair, orthonormalMatrix, Matrix.transpose_apply, Hodge.alternatingNormSquared]
  let V (i j : Fin (n + 2)) := ⟪coordinateVector j, T (coordinateVector i)⟫_ℝ
  have hA : (∑ i, ∑ j, V i j * V i j) = (((1 / 2 : ℝ) * ∑ i, ∑ j, V i j * V i j) +
    ((1 / 2 : ℝ) * ∑ i, ∑ j, V j i * V j i)) := by
    rw [Finset.sum_comm (f := fun i j => V j i * V j i)]
    ring
  change (∑ i, ∑ j, V i j * V j i) =
    (∑ i, ∑ j, V i j * V i j) - 1/2 * ∑ i, ∑ j, (V j i - V i j) ^ 2
  rw [hA]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem round_skewRicci_integral {n : ℕ} (hn : 0 < n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0) :
    (∫ x, tensorPair (orthonormalMatrix (covD Y x)) (orthonormalMatrix (covD Y x)).transpose
      ∂round n) = (∫ x, divS Y x ^ 2 ∂round n) - ∫ x, ‖Y x‖ ^ 2 ∂round n := by
  have hM := continuous_orthonormalMatrix.comp (contDiff_covD hY).continuous
  have hs : Integrable (fun x => hsSq (covD Y x)) (round n) := by
    simp_rw [← tensorSq_orthonormalMatrix]
    exact round_integrable_of_continuous (continuous_tensorPair hM hM)
  have ha : Integrable (fun x => Hodge.alternatingNormSquared (covD Y x)) (round n) := by
    unfold Hodge.alternatingNormSquared
    apply round_integrable_of_continuous
    apply Continuous.const_mul
    apply continuous_finsetSum _ fun i _ => ?_
    apply continuous_finsetSum _ fun j _ => ?_
    have h (k l : Fin (n+2)) : Continuous (fun x => ⟪coordinateVector k, covD Y x (coordinateVector l)⟫_ℝ) :=
      continuous_const.inner ((contDiff_covD hY).continuous.clm_apply continuous_const)
    exact ((h i j).sub (h j i)).pow 2
  simp_rw [tensorPair_transpose_eq_hsSq_sub_alternating]
  rw [integral_sub hs ha]
  linarith only [round_oneForm_bochner hn hY hTan]

theorem tensorPair_proj_covD {n : ℕ} (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (Y : Amb n → Amb n) :
    ⟪tensorCoordinates (proj x), tensorCoordinates (covD Y x)⟫_ℝ = divS Y x := by
  rw [real_inner_comm (tensorCoordinates (covD Y x)) (tensorCoordinates (proj x)),
    tensor_inner_eq_trace _ _ (proj_inner_swap x)]
  have hProj : (proj x).comp (covD Y x) = covD Y x := by
    ext1 v
    exact proj_idempotent hn hx _
  rw [hProj]
  rfl

set_option maxHeartbeats 600000 in
/-- The skew-gradient identity (M.2) on the radius-√n sphere, with full
Hilbert contractions and its actual classical covariant divergence. -/
theorem round_skew_gradient {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : s ≠ 0)
    {Y : Amb n → Amb n} {piTensor : Amb n → End n} {q : Amb n → ℝ}
    (hY : ContDiff ℝ ∞ Y) (hPi : ContDiff ℝ ∞ piTensor) (hq : ContDiff ℝ ∞ q)
    (hYTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x, x⟫_ℝ = 0)
    (hPiTan : ∀ x, ‖x‖ = Real.sqrt n → ∀ v, ⟪piTensor x v, x⟫_ℝ = 0)
    (hPiRad : ∀ x, ‖x‖ = Real.sqrt n → piTensor x x = 0)
    (hPiSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪piTensor x u, v⟫_ℝ = ⟪u, piTensor x v⟫_ℝ)
    (hQ : ∀ x, ‖x‖ = Real.sqrt n →
      LinearMap.trace ℝ (Amb n) (piTensor x).toLinearMap = q x ∧ q x = -s * divS Y x) :
    let G := fun x => orthonormalMatrix (covD Y x)
    let P := fun x => orthonormalMatrix (piTensor x)
    let T : Amb n → End n := fun x => q x • proj x - piTensor x
    s ^ 2 * (∫ x, tensorSq (skewPart (G x)) ∂round n) =
      (∫ x, tensorSq (s • symPart (G x) + P x) ∂round n) +
      (∫ x, q x ^ 2 - tensorSq (P x) ∂round n) +
      s ^ 2 * (∫ x, ‖Y x‖ ^ 2 ∂round n) -
      2 * s * ∫ x, ⟪divTensor T x, Y x⟫_ℝ ∂round n := by
  let G := fun x => orthonormalMatrix (covD Y x)
  let P := fun x => orthonormalMatrix (piTensor x)
  let T : Amb n → End n := fun x => q x • proj x - piTensor x
  have hG : Continuous G := continuous_orthonormalMatrix.comp (contDiff_covD hY).continuous
  have hP : Continuous P := continuous_orthonormalMatrix.comp hPi.continuous
  have hSym : Continuous (fun x => symPart (G x)) := continuous_symPart_matrix.comp hG
  have hSkew : Continuous (fun x => skewPart (G x)) := continuous_skewPart_matrix.comp hG
  have hT : ContDiff ℝ ∞ T := (hq.smul contDiff_proj).sub hPi
  have hTTan (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (v : Amb n) : ⟪T x v, x⟫_ℝ = 0 := by
    change ⟪q x • proj x v - piTensor x v, x⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, proj_tangent hn hx, hPiTan x hx, mul_zero, sub_zero]
  have hTRad (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : T x x = 0 := by
    change q x • proj x x - piTensor x x = 0
    rw [proj_position_zero hn hx, hPiRad x hx, smul_zero, sub_zero]
  have hTSym (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (u v : Amb n) :
      ⟪T x u, v⟫_ℝ = ⟪u, T x v⟫_ℝ := by
    change ⟪q x • proj x u - piTensor x u, v⟫_ℝ = ⟪u, q x • proj x v - piTensor x v⟫_ℝ
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      proj_inner_swap, hPiSym x hx]
  have hQsq : (∫ x, q x ^ 2 ∂round n) = s ^ 2 * ∫ x, divS Y x ^ 2 ∂round n := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact (round_support n).mono fun x hx => by
      change q x ^ 2 = s ^ 2 * divS Y x ^ 2
      rw [(hQ x hx).2]
      ring
  have hRicci : (∫ x, tensorPair (G x) (G x).transpose ∂round n) =
      s⁻¹ ^ 2 * (∫ x, q x ^ 2 ∂round n) - ∫ x, ‖Y x‖ ^ 2 ∂round n := by
    rw [hQsq, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, one_mul]
    exact round_skewRicci_integral hn hY hYTan
  have hCross :
      (∫ x, tensorPair (symPart (G x)) (P x) ∂round n) =
      (∫ x, q x * divS Y x ∂round n) + ∫ x, ⟪divTensor T x, Y x⟫_ℝ ∂round n := by
    let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
    have hJ := J.continuous_of_finiteDimensional
    have hEq : (fun x => tensorPair (symPart (G x)) (P x)) =ᵐ[round n]
        fun x => q x * divS Y x - ⟪J (T x), J (covD Y x)⟫_ℝ := by
      apply (round_support n).mono
      intro x hx
      change tensorPair (symPart (G x)) (P x) = q x * divS Y x - ⟪J (T x), J (covD Y x)⟫_ℝ
      have hSymm : (P x).IsSymm := orthonormalMatrix_symm (piTensor x) (hPiSym x hx)
      rw [tensorPair_symPart_of_symm _ _ hSymm]
      rw [show tensorPair (G x) (P x) = ⟪J (covD Y x), J (piTensor x)⟫_ℝ from
        tensorPair_orthonormalMatrix (covD Y x) (piTensor x)]
      rw [show J (T x) = q x • J (proj x) - J (piTensor x) by simp [T, map_sub, map_smul],
        inner_sub_left, real_inner_smul_left, tensorPair_proj_covD hn hx,
        real_inner_comm (J (piTensor x)) (J (covD Y x))]
      ring
    rw [integral_congr_ae hEq, integral_sub, divTensor_green hn hT hY hYTan hTTan hTRad hTSym, sub_neg_eq_add]
    · exact round_integrable_of_continuous (hq.continuous.mul (contDiff_divS hY).continuous)
    · exact round_integrable_of_continuous ((hJ.comp hT.continuous).inner
        (hJ.comp (contDiff_covD hY).continuous))
  have hGreen : s * (∫ x, tensorPair (symPart (G x)) (P x) ∂round n) =
      -(∫ x, q x ^ 2 ∂round n) + s * ∫ x, ⟪divTensor T x, Y x⟫_ℝ ∂round n := by
    rw [hCross, mul_add, ← integral_const_mul, ← integral_neg]
    congr 1
    apply integral_congr_ae
    exact (round_support n).mono fun x hx => by
      change s * (q x * divS Y x) = -(q x ^ 2)
      rw [(hQ x hx).2]
      ring
  exact skewGradient_from_ricci_and_green (round n) s G P q (fun x => ‖Y x‖ ^ 2)
    (fun x => ⟪divTensor T x, Y x⟫_ℝ)
    (round_integrable_of_continuous (continuous_tensorPair hSym hSym))
    (round_integrable_of_continuous (continuous_tensorPair hSkew hSkew))
    (round_integrable_of_continuous (continuous_tensorPair hSym hP))
    (round_integrable_of_continuous (continuous_tensorPair hP hP))
    (round_integrable_of_continuous (hq.continuous.pow 2)) hRicci hGreen hs

end YauGap.Recovery
