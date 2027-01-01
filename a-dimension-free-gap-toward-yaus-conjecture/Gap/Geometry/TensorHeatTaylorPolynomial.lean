module

public import Gap.Geometry.TensorHeatQuadraticMatch
public import Gap.Geometry.QuadraticTaylorBound
public import Gap.Recovery.PositiveTraceVector

/-! # Taylor probes in the coordinate polynomial domain of the rotation heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator

namespace YauGap.Geometry

variable {n : ℕ}

abbrev ambientBasis (n : ℕ) := EuclideanSpace.basisFun (Fin (n+2)) ℝ

abbrev ambientRotationPolynomial (n : ℕ) := RotationPolynomial (ambientBasis n)

theorem rotationPolynomial_constant (c : ℝ) :
    (fun _ : TensorRotationGroup n => c) ∈ ambientRotationPolynomial n := by
  let e := ambientBasis n
  have h := rotationPolynomial_coeff e 0 (matrixEntryCLM (fun i => Fin.elim0 i) (fun i => Fin.elim0 i))
  have he : (fun g => (rotationMomentRepresentation e 0) g (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)) = (1 : TensorRotationGroup n → ℝ) := by
    funext g
    change (∏ i : Fin 0, rotationMatrixHom e g (Fin.elim0 i) (Fin.elim0 i)) = 1
    simp
  rw [show (fun _ : TensorRotationGroup n => c) = c • (1 : TensorRotationGroup n → ℝ) from by
    funext g
    change c = c * 1
    rw [mul_one]]
  exact (RotationPolynomial e).smul_mem c (he ▸ h)

theorem rotationPolynomial_shifted_entry (i j : Fin (n+2)) :
    (fun g : TensorRotationGroup n => ⟪ambientBasis n i, ((g : End n) - 1) (ambientBasis n j)⟫_ℝ) ∈
      ambientRotationPolynomial n := by
  let e := ambientBasis n
  have h := rotationPolynomial_coeff e 1 (matrixEntryCLM (fun _ => i) (fun _ => j))
  have he : (fun g => (rotationMomentRepresentation e 1) g (fun _ => i) (fun _ => j)) =
      (fun g => rotationMatrixHom e g i j) := by
    funext g
    change (∏ k : Fin 1, rotationMatrixHom e g i j) = _
    simp
  have hEq : (fun g : TensorRotationGroup n => ⟪e i, ((g : End n)-1) (e j)⟫_ℝ) =
      (fun g => rotationMatrixHom e g i j) - (fun _ => ⟪e i,e j⟫_ℝ) := by
    funext g
    change ⟪e i, (g : End n) (e j)-e j⟫_ℝ = rotationMatrixHom e g i j - ⟪e i,e j⟫_ℝ
    rw [rotationMatrixHom_apply]
    rw [inner_sub_right]
  change (fun g : TensorRotationGroup n => ⟪e i, ((g : End n)-1) (e j)⟫_ℝ) ∈ RotationPolynomial e
  rw [hEq]
  exact (RotationPolynomial e).sub_mem (he ▸ h) (rotationPolynomial_constant _)

theorem ambient_end_rankOne_resolution (A : End n) :
    let e := ambientBasis n
    A = ∑ i, ∑ j, ⟪e i,A (e j)⟫_ℝ • rankOne ℝ (e i) (e j) := by
  let e := ambientBasis n
  dsimp only
  apply ContinuousLinearMap.ext
  intro v
  let L := ContinuousLinearMap.apply ℝ (Amb n) v
  change A v = L (∑ i, ∑ j, ⟪e i,A (e j)⟫_ℝ • rankOne ℝ (e i) (e j))
  simp only [map_sum,map_smul]
  change A v = ∑ i, ∑ j, ⟪e i,A (e j)⟫_ℝ • (⟪e j,v⟫_ℝ • e i)
  rw [Finset.sum_comm]
  have h (j : Fin (n+2)) :
      (∑ i, ⟪e i,A (e j)⟫_ℝ • (⟪e j,v⟫_ℝ • e i)) = ⟪e j,v⟫_ℝ • A (e j) := by
    simp_rw [smul_comm (⟪e _ ,A (e j)⟫_ℝ) (⟪e j,v⟫_ℝ), ← Finset.smul_sum, e.sum_repr']
  simp_rw [h,← map_smul,← map_sum,e.sum_repr']

theorem rotationPolynomial_shifted_linear (L : End n →L[ℝ] ℝ) :
    (fun g : TensorRotationGroup n => L ((g : End n)-1)) ∈ ambientRotationPolynomial n := by
  let e := ambientBasis n
  have he : (fun g : TensorRotationGroup n => L ((g : End n)-1)) =
      ∑ i, ∑ j, (L (rankOne ℝ (e i) (e j))) • (fun g : TensorRotationGroup n =>
         ⟪e i, ((g : End n)-1) (e j)⟫_ℝ) := by
    funext g
    have h := congrArg L (ambient_end_rankOne_resolution ((g : End n)-1))
    simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.smul_apply] at h ⊢
    simp_rw [mul_comm (L (rankOne ℝ (e _) (e _)))]
    exact h
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    (ambientRotationPolynomial n).smul_mem _ (rotationPolynomial_shifted_entry i j)

theorem rotationPolynomial_shifted_quadratic (B : End n →L[ℝ] End n →L[ℝ] ℝ) :
    (fun g : TensorRotationGroup n => B ((g : End n)-1) ((g : End n)-1)) ∈ ambientRotationPolynomial n := by
  let e := ambientBasis n
  have he : (fun g : TensorRotationGroup n => B ((g : End n)-1) ((g : End n)-1)) =
      ∑ i, ∑ j, (fun g : TensorRotationGroup n => ⟪e i, ((g : End n)-1) (e j)⟫_ℝ) *
        (fun g : TensorRotationGroup n => B (rankOne ℝ (e i) (e j)) ((g : End n)-1)) := by
    funext g
    let A := (g : End n)-1
    let L := (ContinuousLinearMap.apply ℝ ℝ A).comp B
    have h := congrArg L (ambient_end_rankOne_resolution A)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    change B A A = ∑ i, ∑ j, ⟪e i, A (e j)⟫_ℝ * B (rankOne ℝ (e i) (e j)) A at h
    simpa only [Finset.sum_apply,Pi.mul_apply] using h
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    rotationPolynomial_mul_closed e (rotationPolynomial_shifted_entry i j) (rotationPolynomial_shifted_linear _)

theorem rotationPolynomial_quadraticJet (f : End n → ℝ) :
    (fun g : TensorRotationGroup n => quadraticJet f 1 (g : End n)) ∈ ambientRotationPolynomial n := by
  let S := ambientRotationPolynomial n
  have h1 := rotationPolynomial_constant (n := n) (f 1)
  have h2 := rotationPolynomial_shifted_linear (n := n) (fderiv ℝ f 1)
  have h3 := rotationPolynomial_shifted_quadratic (n := n) (fderiv ℝ (fderiv ℝ f) 1)
  exact S.add_mem (S.add_mem h1 h2) (S.smul_mem (1/2 : ℝ) h3)

theorem rotationDisplacementSquared_eq_hsSq (g : TensorRotationGroup n) :
    rotationDisplacementSquared n g = hsSq ((g : End n)-1) := by
  let e := ambientBasis n
  rw [← tensorNormSquared_eq_hsSq]
  unfold Hodge.tensorNormSquared rotationDisplacementSquared
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h1 : (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) i j =
      ⟪e i, (e j : Amb n)⟫_ℝ := by
    have h := rotationMatrixHom_apply e (1 : TensorRotationGroup n) i j
    rw [map_one] at h
    exact h
  rw [rotationMatrixHom_apply,h1]
  change (⟪e i,(g : End n) (e j)⟫_ℝ - ⟪e i,e j⟫_ℝ)^2 =
    ⟪e i,(g : End n) (e j)-e j⟫_ℝ^2
  rw [inner_sub_right]

theorem quadraticJet_matches_rotation (f : End n → ℝ) (hf : ContDiff ℝ 2 f) :
    ∀ ε > 0, ∃ δ > 0, ∀ g : TensorRotationGroup n, rotationDisplacementSquared n g < δ →
      |f ((g : End n)) - quadraticJet f 1 (g : End n)| ≤ ε * rotationDisplacementSquared n g := by
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := quadraticJet_remainder hf 1 hε
  refine ⟨δ^2,by positivity,?_⟩
  intro g hg
  have hb := (YauGap.Recovery.round_opNorm_sq_le_hsSq ((g : End n)-1)).trans_eq
    (rotationDisplacementSquared_eq_hsSq g).symm
  have hlt := (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp (hb.trans_lt hg)
  exact (hδ' (g : End n) hlt).trans (mul_le_mul_of_nonneg_left hb hε.le)

end YauGap.Geometry
