module

public import Gap.Geometry.TensorRotationProbeGenerator

/-! # Polynomial probes for the compact rotation probability -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator

namespace YauGap.Geometry

section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Γ" => unitary (H →L[ℝ] H)

private def rotationMonomials (b : OrthonormalBasis ι ℝ H) : Set (Γ → ℝ) :=
  Set.range (fun f : Σ k : ℕ, (Fin k → ι) × (Fin k → ι) =>
    fun g => rotationMomentRepresentation b f.1 g f.2.1 f.2.2)

omit [FiniteDimensional ℝ H] [Nonempty ι] in
private theorem mul_rotation_monomial {b : OrthonormalBasis ι ℝ H} {f g : Γ → ℝ}
    (hf : f ∈ rotationMonomials b) (hg : g ∈ rotationMonomials b) :
    f*g ∈ rotationMonomials b := by
  obtain ⟨⟨k,a,c⟩,rfl⟩ := hf
  obtain ⟨⟨l,d,e⟩,rfl⟩ := hg
  refine ⟨⟨k+l,Fin.append a d,Fin.append c e⟩,?_⟩
  funext U
  change (∏ i : Fin (k+l), rotationMatrixHom b U (Fin.append a d i) (Fin.append c e i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

private theorem rotationPolynomial_eq_monomial_span (b : OrthonormalBasis ι ℝ H) :
    RotationPolynomial b = Submodule.span ℝ (rotationMonomials b) := by
  apply le_antisymm
  · unfold RotationPolynomial
    apply Submodule.span_le.mpr
    rintro f ⟨⟨k,L⟩,rfl⟩
    let S := Submodule.span ℝ (rotationMonomials b)
    let M := rotationMomentRepresentation b k
    have hEq : (fun g => L (M g)) =
        ∑ i, ∑ j, L (Matrix.single i j 1) • (fun g => M g i j) := by
      funext g
      have hEntry (i j : Fin k → ι) :
          Matrix.single i j (M g i j) = (M g i j) • Matrix.single i j 1 := by
        ext p q
        by_cases hp : p = i <;> by_cases hq : q = j <;>
          simp [Matrix.single_apply,hp,hq]
      have hMg : (∑ i, ∑ j, Matrix.single i j (M g i j)) = M g :=
        Matrix.sum_sum_single (M g)
      calc
        _ = L (∑ i, ∑ j, Matrix.single i j (M g i j)) := congrArg L hMg.symm
        _ = _ := by
          simp only [map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          rw [hEntry,map_smul,smul_eq_mul,mul_comm]
    change (fun g => L (M g)) ∈ S
    rw [hEq]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    exact S.smul_mem _ (Submodule.subset_span ⟨⟨k,i,j⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro f ⟨⟨k,i,j⟩,rfl⟩
    exact rotationPolynomial_coeff b k (matrixEntryCLM i j)

/-- Products of polynomial matrix probes stay in the same coordinate
polynomial domain of the true rotation heat semigroup. -/
theorem rotationPolynomial_mul_closed (b : OrthonormalBasis ι ℝ H) {f g : Γ → ℝ}
    (hf : f ∈ RotationPolynomial b) (hg : g ∈ RotationPolynomial b) :
    f*g ∈ RotationPolynomial b := by
  rw [rotationPolynomial_eq_monomial_span] at hf hg ⊢
  let S := Submodule.span ℝ (rotationMonomials b)
  have hM (a : Γ → ℝ) (ha : a ∈ rotationMonomials b) : a*g ∈ S := by
    induction hg using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span (mul_rotation_monomial ha hb)
    | zero => simpa only [mul_zero] using S.zero_mem
    | add b c hb hc hb' hc' => rw [mul_add]; exact S.add_mem hb' hc'
    | smul d b hb hf' => rw [mul_smul_comm]; exact S.smul_mem d hf'
  induction hf using Submodule.span_induction with
  | mem a ha => exact hM a ha
  | zero => simpa only [zero_mul] using S.zero_mem
  | add a b ha hb ha' hb' => rw [add_mul]; exact S.add_mem ha' hb'
  | smul d a ha hf' => rw [smul_mul_assoc]; exact S.smul_mem d hf'

end

end YauGap.Geometry
