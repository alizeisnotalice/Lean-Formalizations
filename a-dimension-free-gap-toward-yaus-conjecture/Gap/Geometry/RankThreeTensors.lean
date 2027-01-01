module

public import Gap.Geometry.TensorLieGreen

/-! # Coordinates and evaluation for genuine covariant three-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

abbrev RankThree (n : ℕ) := EuclideanSpace ℝ (Fin (n+2) × Fin (n+2) × Fin (n+2))

variable {n : ℕ}

/-- The three slots are orthonormal coordinates of an actual covariant
tensor in the ambient Euclidean space. -/
def rankThreePair (T : RankThree n) (a b c : Amb n) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  ∑ i, ∑ j, ∑ k, T.ofLp (i,j,k)*⟪e i,a⟫_ℝ*⟪e j,b⟫_ℝ*⟪e k,c⟫_ℝ

def rankThreeOfForm (f : Amb n → Amb n → Amb n → ℝ) : RankThree n :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  WithLp.toLp _ (fun p => f (e p.1) (e p.2.1) (e p.2.2))

theorem rankThreePair_e (T : RankThree n) (i j k : Fin (n+2)) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    rankThreePair T (e i) (e j) (e k) = T.ofLp (i,j,k) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change (∑ x, ∑ y, ∑ z, T.ofLp (x,y,z) * ⟪e x,e i⟫_ℝ * ⟪e y,e j⟫_ℝ * ⟪e z,e k⟫_ℝ) = _
  have he (i j : Fin (n+2)) : ⟪e i,e j⟫_ℝ = if i=j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal i j
  simp only [he,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem rankThree_ext {A B : RankThree n} (h : ∀ a b c, rankThreePair A a b c = rankThreePair B a b c) :
    A = B := by
  ext ⟨i,j,k⟩
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hh := h (e i) (e j) (e k)
  have hA : rankThreePair A (e i) (e j) (e k) = A.ofLp (i,j,k) := rankThreePair_e A i j k
  have hB : rankThreePair B (e i) (e j) (e k) = B.ofLp (i,j,k) := rankThreePair_e B i j k
  exact hA.symm.trans (hh.trans hB)

/-- A genuine covariant tensor is zero on insertions of the radial vector
in each of the three slots. -/
def TangentRankThree (V : Amb n → RankThree n) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    (∀ b c, rankThreePair (V x) x b c = 0) ∧
    (∀ a c, rankThreePair (V x) a x c = 0) ∧ (∀ a b, rankThreePair (V x) a b x = 0)

def rankThreeForm (T : RankThree n) : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b =>
    { toFun := fun c => rankThreePair T a b c
      map_add' := by intro u v; simp only [rankThreePair,inner_add_right,mul_add,Finset.sum_add_distrib]
      map_smul' := by intro r u; simp only [rankThreePair,real_inner_smul_right,
        smul_eq_mul,mul_left_comm,← Finset.mul_sum,RingHom.id_apply] })
    (by
      intro u v b
      ext1 c
      change rankThreePair T (u+v) b c = rankThreePair T u b c + rankThreePair T v b c
      simp only [rankThreePair,inner_add_right,mul_add,add_mul,Finset.sum_add_distrib])
    (by
      intro r u b
      ext1 c
      change rankThreePair T (r • u) b c = r*rankThreePair T u b c
      simp only [rankThreePair,real_inner_smul_right,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring)
    (by
      intro a u v
      ext1 c
      change rankThreePair T a (u+v) c = rankThreePair T a u c + rankThreePair T a v c
      simp only [rankThreePair,inner_add_right,mul_add,add_mul,Finset.sum_add_distrib])
    (by
      intro r a u
      ext1 c
      change rankThreePair T a (r • u) c = r*rankThreePair T a u c
      simp only [rankThreePair,real_inner_smul_right,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring)

theorem rankThreeForm_apply (T : RankThree n) (a b c : Amb n) :
    rankThreeForm T a b c = rankThreePair T a b c := rfl

theorem rankThreePair_ofForm (F : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ) (a b c : Amb n) :
    rankThreePair (rankThreeOfForm fun u v w => F u v w) a b c = F a b c := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change (∑ i, ∑ j, ∑ k, F (e i) (e j) (e k)*⟪e i,a⟫_ℝ*⟪e j,b⟫_ℝ*⟪e k,c⟫_ℝ) = _
  have hA (v w : Amb n) : F a v w = ∑ i, ⟪e i,a⟫_ℝ * F (e i) v w := by
    have h := congrArg (fun u => F u v w) (e.sum_repr' a)
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using h.symm
  have hB (u w : Amb n) : F u b w = ∑ j, ⟪e j,b⟫_ℝ * F u (e j) w := by
    have h := congrArg (fun v => F u v w) (e.sum_repr' b)
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using h.symm
  have hC (u v : Amb n) : F u v c = ∑ k, ⟪e k,c⟫_ℝ * F u v (e k) := by
    have h := congrArg (fun w => F u v w) (e.sum_repr' c)
    simpa only [map_sum,map_smul,smul_eq_mul] using h.symm
  rw [hA]
  simp_rw [hB,hC,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem rankThreePair_linear_const (a b c : Amb n) :
    ∃ L : RankThree n →L[ℝ] ℝ, ∀ T, L T = rankThreePair T a b c := by
  let L : RankThree n →ₗ[ℝ] ℝ :=
    { toFun := fun T => rankThreePair T a b c
      map_add' := by intro U V; simp only [rankThreePair,WithLp.ofLp_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by intro r U; simp only [rankThreePair,WithLp.ofLp_smul,Pi.smul_apply,
        smul_eq_mul,mul_assoc,← Finset.mul_sum,RingHom.id_apply] }
  exact ⟨L.toContinuousLinearMap,fun _ => rfl⟩

end YauGap.Geometry
