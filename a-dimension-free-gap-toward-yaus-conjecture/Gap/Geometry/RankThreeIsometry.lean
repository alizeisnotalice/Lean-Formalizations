module

public import Gap.Geometry.RankThreeRotationHeat
public import Gap.Geometry.TensorHeatBasis

/-! # The genuine invariant Hilbert norm on covariant three-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private def squareBilinear (l : Amb n →ₗ[ℝ] ℝ) : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => l u * l v)
    (by intro u v w; rw [map_add,add_mul])
    (by intro r u v; rw [map_smul,smul_eq_mul,smul_eq_mul,mul_assoc])
    (by intro u v w; rw [map_add,mul_add])
    (by intro r u v; rw [map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm])

theorem sum_square_linear_basis (l : Amb n →ₗ[ℝ] ℝ)
    (b c : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    (∑ i, (l (b i))^2) = ∑ i, (l (c i))^2 := by
  simpa only [pow_two,squareBilinear,LinearMap.mk₂_apply] using
    sum_bilinear_diagonal_basis_eq b c (squareBilinear l)

theorem rankThreeSq_eq_basis (T : RankThree n)
    (a b c : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    ‖T‖^2 = ∑ i, ∑ j, ∑ k, (rankThreePair T (a i) (b j) (c k))^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have h (u v : Amb n) :
      (∑ k, (rankThreePair T u v (e k))^2) = ∑ k, (rankThreePair T u v (c k))^2 :=
    sum_square_linear_basis (rankThreeForm T u v) e c
  have hj (u w : Amb n) :
      (∑ j, (rankThreePair T u (e j) w)^2) = ∑ j, (rankThreePair T u (b j) w)^2 :=
    sum_square_linear_basis ((rankThreeForm T u).flip w) e b
  have hi (v w : Amb n) :
      (∑ i, (rankThreePair T (e i) v w)^2) = ∑ i, (rankThreePair T (a i) v w)^2 :=
    sum_square_linear_basis (((rankThreeForm T).flip v).flip w) e a
  calc
    _ = ∑ i, ∑ j, ∑ k, (rankThreePair T (e i) (e j) (e k))^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (fun r : ℝ => r^2) (rankThreePair_e T i j k).symm
    _ = ∑ i, ∑ j, ∑ k, (rankThreePair T (e i) (e j) (c k))^2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h _ _
    _ = ∑ i, ∑ k, ∑ j, (rankThreePair T (e i) (e j) (c k))^2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, (rankThreePair T (e i) (b j) (c k))^2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hj _ _
    _ = ∑ k, ∑ i, ∑ j, (rankThreePair T (e i) (b j) (c k))^2 :=
      Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, (rankThreePair T (e i) (b j) (c k))^2 :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, (rankThreePair T (a i) (b j) (c k))^2 :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => hi _ _
    _ = ∑ k, ∑ i, ∑ j, (rankThreePair T (a i) (b j) (c k))^2 :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, (rankThreePair T (a i) (b j) (c k))^2 :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem rankThreePullback_norm (g : TensorRotationGroup n) (T : RankThree n) :
    ‖rankThreePullback (g : End n) T‖ = ‖T‖ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let G := Unitary.linearIsometryEquiv g
  have h₁ := rankThreeSq_eq_basis (rankThreePullback (g : End n) T) e e e
  have h₂ := rankThreeSq_eq_basis T (e.map G) (e.map G) (e.map G)
  simp_rw [rankThreePair_pullback] at h₁
  rw [OrthonormalBasis.coe_map] at h₂
  have he : ‖rankThreePullback (g : End n) T‖^2 = ‖T‖^2 := h₁.trans h₂.symm
  nlinarith only [he,norm_nonneg (rankThreePullback (g : End n) T),norm_nonneg T]

theorem rankThreePullback_inner (g : TensorRotationGroup n) (T U : RankThree n) :
    ⟪rankThreePullback (g : End n) T,rankThreePullback (g : End n) U⟫_ℝ = ⟪T,U⟫_ℝ := by
  let I : RankThree n →ₗᵢ[ℝ] RankThree n :=
    ⟨(rankThreePullback (g : End n)).toLinearMap,rankThreePullback_norm g⟩
  exact I.inner_map_map T U

theorem rankThreeRotationHeat_tangent (hn : 0 < n) (t : NNReal)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V) :
    TangentRankThree (rankThreeRotationHeat hn t V) := by
  intro x hx
  let μ := tensorHeatLaw n hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have hi : Integrable (fun g : TensorRotationGroup n => rotateRankThree g V x) μ :=
    (rotateRankThree_continuous hV x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht (g : TensorRotationGroup n) := hT ((g : End n) x) ((Unitary.norm_map g x).trans hx)
  have h (a b c : Amb n) : rankThreePair (rankThreeRotationHeat hn t V x) a b c =
      ∫ g : TensorRotationGroup n, rankThreePair (rotateRankThree g V x) a b c ∂μ := by
    obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
    simp_rw [← hL]
    exact (L.integral_comp_comm hi).symm
  refine ⟨?_,?_,?_⟩
  · intro b c
    rw [h]
    simp_rw [rankThreePair_rotate,fun g : TensorRotationGroup n => (ht g).1 ((g : End n) b) ((g : End n) c)]
    simp
  · intro a c
    rw [h]
    simp_rw [rankThreePair_rotate,fun g : TensorRotationGroup n => (ht g).2.1 ((g : End n) a) ((g : End n) c)]
    simp
  · intro a b
    rw [h]
    simp_rw [rankThreePair_rotate,fun g : TensorRotationGroup n => (ht g).2.2 ((g : End n) a) ((g : End n) b)]
    simp

end YauGap.Geometry
