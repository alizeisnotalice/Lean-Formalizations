module

public import Gap.Geometry.RankThreeEnergySplit
public import Gap.Geometry.TensorLieEnergyBound
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The dimension-free rank-three stabilizer bound -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem stabilizer_sum_scalar_slot (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x))
    (e : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) (l : Amb n →ₗ[ℝ] ℝ) (hl : l x = 0) :
    (∑ p : Fin (n+1) × Fin (n+1), ∑ k,
      l (planeKilling (b p.1 : Amb n) (b p.2 : Amb n) (e k))^2) =
      (2*(n : ℝ)) * ∑ k, l (e k)^2 := by
  let u : Amb n := (InnerProductSpace.toDual ℝ (Amb n)).symm l.toContinuousLinearMap
  have hU (v : Amb n) : ⟪u,v⟫_ℝ = l v := InnerProductSpace.toDual_symm_apply
  have hu : ⟪u,x⟫_ℝ = 0 := (hU x).trans hl
  let K := fun p : Fin (n+1) × Fin (n+1) => planeKilling (b p.1 : Amb n) (b p.2 : Amb n)
  have hL (p : Fin (n+1) × Fin (n+1)) (v : Amb n) : l (K p v) = -⟪K p u,v⟫_ℝ := by
    rw [← hU,← ContinuousLinearMap.adjoint_inner_left]
    have hJ : (K p).adjoint = -K p := Rotation.star_planarGenerator _ _
    rw [hJ]
    exact inner_neg_left _ _
  change (∑ p, ∑ k, l (K p (e k))^2) = _
  simp_rw [hL,neg_sq,e.sum_sq_inner_left,← hU]
  rw [Fintype.sum_prod_type,e.sum_sq_inner_left]
  exact stabilizer_sum_apply_square hn hx b u hu

private theorem triple_sum_reindex {I : Type*} [Fintype I] {J : Type*} [Fintype J]
    (f : I → J → J → J → ℝ) :
    (∑ p, ∑ i, ∑ j, ∑ k, f p i j k) = ∑ j, ∑ k, ∑ p, ∑ i, f p i j k := by
  calc
    _ = ∑ p, ∑ j, ∑ i, ∑ k, f p i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ j, ∑ k, ∑ i, f p i j k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ p, ∑ k, ∑ i, f p i j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 600000 in
theorem rankThreeSlot_stabilizer_bound (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x))
    (T : RankThree n) (h₁ : ∀ b c, rankThreePair T x b c = 0)
    (h₂ : ∀ a c, rankThreePair T a x c = 0) (h₃ : ∀ a b, rankThreePair T a b x = 0) :
    (∑ i, ∑ j, ‖rankThreeSlot (planeKilling (b i : Amb n) (b j : Amb n)) T‖^2) ≤
      9 * (2*(n : ℝ)) * ‖T‖^2 := by
  let I := Fin (n+1) × Fin (n+1)
  let H := Fin (n+2)
  let e := EuclideanSpace.basisFun H ℝ
  let K (p : I) := planeKilling (b p.1 : Amb n) (b p.2 : Amb n)
  let A (p : I) (i j k : H) := rankThreePair T (K p (e i)) (e j) (e k)
  let B (p : I) (i j k : H) := rankThreePair T (e i) (K p (e j)) (e k)
  let C (p : I) (i j k : H) := rankThreePair T (e i) (e j) (K p (e k))
  let U (i j k : H) := (rankThreePair T (e i) (e j) (e k))^2
  have hS₁ (j k : H) : (∑ p, ∑ i, A p i j k ^ 2) = (2*(n : ℝ))*∑ i,U i j k :=
    stabilizer_sum_scalar_slot hn hx b e (((rankThreeForm T).flip (e j)).flip (e k)) (h₁ (e j) (e k))
  have hS₂ (i k : H) : (∑ p, ∑ j, B p i j k ^ 2) = (2*(n : ℝ))*∑ j,U i j k :=
    stabilizer_sum_scalar_slot hn hx b e ((rankThreeForm T (e i)).flip (e k)) (h₂ (e i) (e k))
  have hS₃ (i j : H) : (∑ p, ∑ k, C p i j k ^ 2) = (2*(n : ℝ))*∑ k,U i j k :=
    stabilizer_sum_scalar_slot hn hx b e (rankThreeForm T (e i) (e j)) (h₃ (e i) (e j))
  have hU : (∑ i, ∑ j, ∑ k, U i j k) = ‖T‖^2 := (rankThreeSq_eq_basis T e e e).symm
  have hUA : (∑ j, ∑ k, ∑ i, U i j k) = ‖T‖^2 := by
    rw [← hU]
    calc
      _ = ∑ j, ∑ i, ∑ k, U i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hUB : (∑ i, ∑ k, ∑ j, U i j k) = ‖T‖^2 := by
    rw [← hU]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hA : (∑ p, ∑ i, ∑ j, ∑ k, A p i j k ^ 2) = (2*(n : ℝ))*‖T‖^2 := by
    rw [triple_sum_reindex]
    simp only [hS₁,← Finset.mul_sum,hUA]
  have hB : (∑ p, ∑ i, ∑ j, ∑ k, B p i j k ^ 2) = (2*(n : ℝ))*‖T‖^2 := by
    calc
      _ = ∑ p, ∑ j, ∑ i, ∑ k, B p i j k ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by rw [triple_sum_reindex]; simp only [hS₂,← Finset.mul_sum,hUB]
  have hC : (∑ p, ∑ i, ∑ j, ∑ k, C p i j k ^ 2) = (2*(n : ℝ))*‖T‖^2 := by
    calc
      _ = ∑ p, ∑ i, ∑ k, ∑ j, C p i j k ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p, ∑ k, ∑ i, ∑ j, C p i j k ^ 2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by rw [triple_sum_reindex]; simp only [hS₃,← Finset.mul_sum,hU]
  have hsq (p : I) : ‖rankThreeSlot (K p) T‖^2 =
      ∑ i, ∑ j, ∑ k, (A p i j k + B p i j k + C p i j k)^2 := by
    rw [rankThreeSq_eq_basis (rankThreeSlot (K p) T) e e e]
    simp only [rankThreeSlot_pair,A,B,C]
    rfl
  have hpoint (p : I) (i j k : H) : (A p i j k+B p i j k+C p i j k)^2 ≤
      3*(A p i j k^2+B p i j k^2+C p i j k^2) := by
    nlinarith only [sq_nonneg (A p i j k-B p i j k),sq_nonneg (A p i j k-C p i j k),
      sq_nonneg (B p i j k-C p i j k)]
  have hsum : (∑ p, ‖rankThreeSlot (K p) T‖^2) ≤ (9*(2*(n : ℝ)))*‖T‖^2 := by
    simp_rw [hsq]
    calc
      _ ≤ ∑ p, ∑ i, ∑ j, ∑ k, 3 * (A p i j k^2+B p i j k^2+C p i j k^2) := by
        exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hpoint p i j k
      _ = _ := by simp_rw [← Finset.mul_sum,Finset.sum_add_distrib,hA,hB,hC]; ring
  rw [Fintype.sum_prod_type] at hsum
  exact hsum

theorem rankThreeLieEnergy_upper (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    rankThreeLieEnergy V x ≤ rankThreeGradientSq V x + 9*‖V x‖^2 := by
  obtain ⟨b,hb⟩ := rankThreeLieEnergy_split hn hV hT hx
  obtain ⟨h₁,h₂,h₃⟩ := hT x hx
  rw [hb]
  have h := rankThreeSlot_stabilizer_bound hn hx b (V x) h₁ h₂ h₃
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2*(n : ℝ)))
  have he : (1/(2*(n : ℝ)))*(9*(2*(n : ℝ))*‖V x‖^2) = 9*‖V x‖^2 := by
    field_simp
  rw [he] at hh
  linarith only [hh]

end YauGap.Geometry
