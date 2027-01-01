module

public import Gap.Angular.NormalColumns
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

open InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A real square root factorization column obtained by positive semidefinite
elimination. Division by zero gives the zero column. -/
noncomputable def positivePivot (T : H →L[ℝ] H) (e : H) : H :=
  (Real.sqrt ⟪T e, e⟫)⁻¹ • T e

noncomputable def afterPivot (T : H →L[ℝ] H) (e : H) : H →L[ℝ] H :=
  T - rankOne ℝ (positivePivot T e) (positivePivot T e)

theorem positive_cauchy_schwarz {T : H →L[ℝ] H} (hT : T.IsPositive) (e z : H) :
    ⟪T e, z⟫ ^ 2 ≤ ⟪T e, e⟫ * ⟪T z, z⟫ := by
  have hsym : ⟪T z, e⟫ = ⟪T e, z⟫ := (hT.isSymmetric z e).trans (real_inner_comm _ _).symm
  have hq (t : ℝ) : 0 ≤ ⟪T e, e⟫ * (t*t) + (2 * ⟪T e, z⟫) * t + ⟪T z, z⟫ := by
    have h := hT.inner_nonneg_left (t • e + z)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym] at h
    linarith only [show ⟪T e, e⟫ * (t*t) + (2 * ⟪T e, z⟫) * t + ⟪T z, z⟫ =
      t * (t * ⟪T e, e⟫) + t * ⟪T e, z⟫ + (t * ⟪T e, z⟫ + ⟪T z, z⟫) by ring, h]
  have hh := discrim_le_zero hq
  unfold discrim at hh
  nlinarith only [hh]

theorem positive_apply_zero_of_inner_zero {T : H →L[ℝ] H} (hT : T.IsPositive)
    {e : H} (he : ⟪T e, e⟫ = 0) : T e = 0 := by
  apply ext_inner_right ℝ
  intro z
  have h := positive_cauchy_schwarz hT e z
  rw [he, zero_mul] at h
  rw [inner_zero_left]
  nlinarith

theorem afterPivot_positive {T : H →L[ℝ] H} (hT : T.IsPositive) (e : H) :
    (afterPivot T e).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).2 ⟨
    hT.isSymmetric.sub (isSymmetric_rankOne_self _), ?_⟩
  intro z
  change 0 ≤ ⟪T z - rankOne ℝ (positivePivot T e) (positivePivot T e) z, z⟫
  rw [inner_sub_left, rankOne_apply, real_inner_smul_left, ← pow_two]
  have hd := hT.inner_nonneg_left e
  rcases eq_or_lt_of_le hd with hd | hd
  · have hz := positive_apply_zero_of_inner_zero hT hd.symm
    simpa [positivePivot, hz] using hT.inner_nonneg_left z
  have hs := Real.sqrt_pos.2 hd
  have hcs := positive_cauchy_schwarz hT e z
  have hb :
      ⟪positivePivot T e, z⟫^2 = ⟪T e, z⟫^2 / ⟪T e, e⟫ := by
    simp only [positivePivot, real_inner_smul_left, mul_pow, inv_pow, Real.sq_sqrt hd.le,
      div_eq_inv_mul]
  rw [hb]
  exact sub_nonneg.mpr ((div_le_iff₀ hd).2 (by simpa only [mul_comm] using hcs))

theorem afterPivot_axis {T : H →L[ℝ] H} (hT : T.IsPositive) (e : H) : afterPivot T e e = 0 := by
  have h := hT.inner_nonneg_left e
  rcases eq_or_lt_of_le h with hd | hd
  · have hz := positive_apply_zero_of_inner_zero hT hd.symm
    simp [afterPivot, positivePivot, hz]
  change T e - rankOne ℝ (positivePivot T e) (positivePivot T e) e = 0
  simp only [rankOne_apply, positivePivot, real_inner_smul_left, smul_smul]
  have he : ((Real.sqrt ⟪T e, e⟫)⁻¹ * ⟪T e, e⟫) * (Real.sqrt ⟪T e, e⟫)⁻¹ = 1 := by
    calc
      _ = ((Real.sqrt ⟪T e, e⟫)^2)⁻¹ * ⟪T e, e⟫ := by rw [← inv_pow]; ring
      _ = _ := by rw [Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  rw [he, one_smul, sub_self]

theorem afterPivot_preserves_kernel {T : H →L[ℝ] H} (hT : T.IsPositive) (e : H)
    {w : H} (hw : T w = 0) : afterPivot T e w = 0 := by
  have hsym : ⟪T e, w⟫ = ⟪e, T w⟫ := hT.isSymmetric e w
  have hz : ⟪T e, w⟫ = 0 := by rw [hsym, hw, inner_zero_right]
  change T w - rankOne ℝ (positivePivot T e) (positivePivot T e) w = 0
  rw [hw, rankOne_apply, positivePivot, real_inner_smul_left, hz, mul_zero, zero_smul,
    sub_zero]

noncomputable def pivotResidual (e : ℕ → H) (T : H →L[ℝ] H) : ℕ → H →L[ℝ] H
  | 0 => T
  | k + 1 => afterPivot (pivotResidual e T k) (e k)

theorem pivotResidual_positive (e : ℕ → H) {T : H →L[ℝ] H} (hT : T.IsPositive) (k : ℕ) :
    (pivotResidual e T k).IsPositive := by
  induction k with
  | zero => exact hT
  | succ k ih => exact afterPivot_positive ih _

theorem pivotResidual_zero_previous (e : ℕ → H) {T : H →L[ℝ] H}
    (hT : T.IsPositive) {j k : ℕ} (hj : j < k) : pivotResidual e T k (e j) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact afterPivot_preserves_kernel (pivotResidual_positive e hT k) (e k) (ih h)
    · exact afterPivot_axis (pivotResidual_positive e hT j) (e j)

noncomputable def numberedBasis {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H) (i : ℕ) : H :=
  if hi : i < d then b ⟨i, hi⟩ else 0

/-- A deterministic finite measurable factorization can use the Cholesky
columns in the fixed ambient orthonormal basis. -/
noncomputable def choleskyColumn {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H)
    (T : H →L[ℝ] H) (i : Fin d) : H :=
  positivePivot (pivotResidual (numberedBasis b) T i) (b i)

theorem choleskyColumn_factorization {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H)
    {T : H →L[ℝ] H} (hT : T.IsPositive) :
    T = ∑ i, rankOne ℝ (choleskyColumn b T i) (choleskyColumn b T i) := by
  let e := numberedBasis b
  let col := fun i ↦ positivePivot (pivotResidual e T i) (e i)
  have hzero : pivotResidual e T d = 0 := by
    apply ContinuousLinearMap.coe_inj.mp
    apply b.toBasis.ext
    intro i
    have hi : e i = b i := by simp [e, numberedBasis, i.isLt]
    change pivotResidual e T d (b i) = 0
    rw [← hi]
    exact pivotResidual_zero_previous e hT i.isLt
  have hsum (k : ℕ) :
      T = (∑ i ∈ Finset.range k, rankOne ℝ (col i) (col i)) + pivotResidual e T k := by
    induction k with
    | zero => simp [pivotResidual]
    | succ k hk =>
        rw [Finset.sum_range_succ, pivotResidual]
        change T = (∑ i ∈ Finset.range k, rankOne ℝ (col i) (col i)) +
          rankOne ℝ (col k) (col k) + (pivotResidual e T k - rankOne ℝ (col k) (col k))
        exact hk.trans (by abel)
  calc
    T = (∑ i ∈ Finset.range d, rankOne ℝ (col i) (col i)) + pivotResidual e T d := hsum d
    _ = _ := by
      rw [hzero, add_zero, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [col, choleskyColumn, e, numberedBasis, i.isLt]

variable {X : Type*} [MeasurableSpace X]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [SecondCountableTopology (H →L[ℝ] H)]

omit [SecondCountableTopology (H →L[ℝ] H)] in
theorem measurable_positivePivot {T : X → H →L[ℝ] H} (hT : Measurable T) (e : H) :
    Measurable (fun x ↦ positivePivot (T x) e) := by
  have he := (ContinuousLinearMap.apply ℝ H e).continuous.measurable.comp hT
  have hpair : Measurable (fun x ↦ ⟪T x e, e⟫) := by
    simp only [real_inner_comm e, ← innerSL_apply_apply]
    exact (innerSL ℝ e).continuous.measurable.comp he
  exact ((Real.continuous_sqrt.measurable.comp hpair).inv).smul he

theorem measurable_pivotResidual (e : ℕ → H) {T : X → H →L[ℝ] H}
    (hT : Measurable T) (k : ℕ) : Measurable (fun x ↦ pivotResidual e (T x) k) := by
  induction k with
  | zero => exact hT
  | succ k hk =>
      have hp := measurable_positivePivot hk (e k)
      have hrank : Continuous (fun u : H ↦ rankOne ℝ u u) :=
        (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := H) (F := H)).continuous.comp
          ((innerSL ℝ (E := H)).continuous.prodMk continuous_id)
      exact hk.sub (hrank.measurable.comp hp)

theorem measurable_choleskyColumn {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H)
    {T : X → H →L[ℝ] H} (hT : Measurable T) (i : Fin d) :
    Measurable (fun x ↦ choleskyColumn b (T x) i) :=
  measurable_positivePivot (measurable_pivotResidual (numberedBasis b) hT _) (b i)

end YauGap
