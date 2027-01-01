module

public import Gap.Geometry.TensorHeatGeneratorSplit

/-! # The rotation generator is independent of the ambient orthonormal basis -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

section

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommMonoid F] [Module ℝ F] [Fintype ι] [Fintype κ]

/-- Contracting two slots of a bilinear map over an orthonormal basis
depends only on the real inner product. -/
theorem sum_bilinear_diagonal_basis_eq (b : OrthonormalBasis ι ℝ E)
    (c : OrthonormalBasis κ ℝ E) (L : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    (∑ i, L (b i) (b i)) = ∑ j, L (c j) (c j) := by
  have h1 (i : ι) : L (b i) (b i) = ∑ j, ⟪c j,b i⟫_ℝ • L (c j) (b i) := by
    calc
      _ = L (∑ j, ⟪c j,b i⟫_ℝ • c j) (b i) :=
        congrArg (fun v => L v (b i)) (c.sum_repr' (b i)).symm
      _ = _ := by simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]

  calc
    _ = ∑ i, ∑ j, ⟪c j,b i⟫_ℝ • L (c j) (b i) := Finset.sum_congr rfl fun i _ => h1 i
    _ = ∑ j, ∑ i, ⟪c j,b i⟫_ℝ • L (c j) (b i) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      simp_rw [real_inner_comm (b _) (c j), ← map_smul, ← map_sum, b.sum_repr']

end

variable {n : ℕ}

private def planeKillingLinearFirst (v : Amb n) : Amb n →ₗ[ℝ] End n where
  toFun u := planeKilling u v
  map_add' := by
    intro u w
    apply ContinuousLinearMap.ext
    intro x
    change planeKilling (u+w) v x = planeKilling u v x + planeKilling w v x
    simp only [planeKilling_apply, inner_add_left, add_smul, smul_add]
    abel
  map_smul' := by
    intro a u
    exact planeKilling_smul_first a u v

private theorem planeKillingLinearFirst_apply (v u : Amb n) :
    planeKillingLinearFirst v u = planeKilling u v := rfl

private def planeKillingLinearSecond (u : Amb n) : Amb n →ₗ[ℝ] End n :=
  -(planeKillingLinearFirst u)

private theorem planeKillingLinearSecond_apply (u v : Amb n) :
    planeKillingLinearSecond u v = planeKilling u v :=
  (planeKilling_swap u v).symm

/-- The Casimir contraction of an arbitrary linear representation of the
ambient skew generators is unchanged by replacing one orthonormal basis by
another. The formula counts each unoriented plane twice. -/
theorem plane_generator_bilinear_basis_eq
    {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (A : End n →ₗ[ℝ] E) (J : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (b c : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    (∑ i, ∑ j, J (A (planeKilling (b i) (b j))) (A (planeKilling (b i) (b j)))) =
      ∑ i, ∑ j, J (A (planeKilling (c i) (c j))) (A (planeKilling (c i) (c j))) := by
  let B := fun v : Amb n => A.comp (planeKillingLinearFirst v)
  let C := fun u : Amb n => A.comp (planeKillingLinearSecond u)
  let prod := fun (L : Amb n →ₗ[ℝ] E) => LinearMap.mk₂ ℝ
    (fun x y => J (L x) (L y))
    (by intro x y z; simp only [map_add,LinearMap.add_apply])
    (by intro a x y; simp only [map_smul,LinearMap.smul_apply])
    (by intro x y z; simp only [map_add])
    (by intro a x y; simp only [map_smul])
  have hB (v : Amb n) : (∑ i, J (A (planeKilling (b i) v)) (A (planeKilling (b i) v))) =
      ∑ j, J (A (planeKilling (c j) v)) (A (planeKilling (c j) v)) := by
    simpa only [prod,B,LinearMap.mk₂_apply,LinearMap.comp_apply,planeKillingLinearFirst_apply]
      using sum_bilinear_diagonal_basis_eq b c (prod (B v))
  have hC (u : Amb n) : (∑ i, J (A (planeKilling u (b i))) (A (planeKilling u (b i)))) =
      ∑ j, J (A (planeKilling u (c j))) (A (planeKilling u (c j))) := by
    simpa only [prod,C,LinearMap.mk₂_apply,LinearMap.comp_apply,planeKillingLinearSecond_apply]
      using sum_bilinear_diagonal_basis_eq b c (prod (C u))
  calc
    _ = ∑ j, ∑ i, J (A (planeKilling (b i) (b j))) (A (planeKilling (b i) (b j))) :=
      Finset.sum_comm
    _ = ∑ j, ∑ i, J (A (planeKilling (c i) (b j))) (A (planeKilling (c i) (b j))) :=
      Finset.sum_congr rfl fun j _ => hB _
    _ = ∑ i, ∑ j, J (A (planeKilling (c i) (b j))) (A (planeKilling (c i) (b j))) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => hC _

end YauGap.Geometry
