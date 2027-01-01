module
public import Gap.Core.Smoothing.Testing

/-! # The trace weight peaks strictly at the identity -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace YauGap.Smoothing
variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem score_sum (U : Orth n) (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    score 1 (op U) = ∑ i, (1 + ⟪b i, op U (b i)⟫_ℝ) := by
  rw [Finset.sum_add_distrib, score, mul_one]
  have he : tr n (op U) = _ := Geometry.trace_in_orthonormal_basis b (op U)
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem score_nonneg (U : Orth n) : 0 ≤ score 1 (op U) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [score_sum U b]
  apply Finset.sum_nonneg
  intro i _
  have h := abs_le.mp (abs_real_inner_le_norm (b i) (op U (b i)))
  rw [op_norm, b.orthonormal.norm_eq_one] at h
  linarith

theorem score_identity (n : ℕ) : score 1 (op (1 : Orth n)) = ((n+2:ℕ) : ℝ) * 2 := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [score_sum _ b]
  simp only [op_one, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_add_one_eq_two]

theorem score_lt {U : Orth n} (hu : U ≠ 1) : score 1 (op U) < score 1 (op (1 : Orth n)) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have h : ∃ i, b i ≠ op U (b i) := by
    by_contra! he
    apply hu
    apply op_inj
    rw [op_one]
    have he' : (op U).toLinearMap = (ContinuousLinearMap.id ℝ (Amb n)).toLinearMap :=
      b.toBasis.ext (fun i => (he i).symm)
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun he' x
  rw [score_sum U b, score_sum 1 b]
  simp only [op_one, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one, one_pow]
  apply Finset.sum_lt_sum
  · intro i _
    have h1 := (abs_le.mp (abs_real_inner_le_norm (b i) (op U (b i)))).2
    rw [op_norm, b.orthonormal.norm_eq_one, one_mul] at h1
    exact add_le_add_right h1 _
  · obtain ⟨i,hi⟩ := h
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have h2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))
    rw [norm_sub_sq_real, op_norm, b.orthonormal.norm_eq_one] at h2
    linarith

theorem peak_nonneg (U : Orth n) : 0 ≤ peak U := sq_nonneg _

theorem peak_one_pos (n : ℕ) : 0 < peak (1 : Orth n) := by
  rw [peak, score_identity]
  positivity

theorem peak_lt {U : Orth n} (hu : U ≠ 1) : peak U < peak (1 : Orth n) :=
  pow_lt_pow_left₀ (score_lt hu) (score_nonneg _) (by decide : 2 ≠ 0)

def peakMass (n k : ℕ) : ℝ := ∫ U, peak U ^ k ∂H n

theorem peakMass_pos (n k : ℕ) : 0 < peakMass n k :=
  integral_pos_of_integrable_nonneg_ne_zero (x := (1 : Orth n)) ((continuous_peak n).pow k)
    (integrate_compact ((continuous_peak n).pow k)) (fun U => pow_nonneg (peak_nonneg U) _)
    (pow_ne_zero k (peak_one_pos n).ne')

def total (n k : ℕ) := orbitMass n (2*k+2) * peakMass n k

theorem total_pos (hn : 0 < n) (k : ℕ) : 0 < total n k :=
  mul_pos (orbitMass_pos hn _) (peakMass_pos _ _)

theorem integral_rawMass (hn : 0 < n) (h : IsStress τ A) (k : ℕ) :
    (∫ y, rawMass τ k y ∂round n) = total n k := by
  have := h.1
  simpa only [alongMass, integral_const, probReal_univ, one_smul, mul_one, total, peakMass] using
    rawMass_test hn h k (continuous_const (y := (1:ℝ)))

end YauGap.Smoothing
