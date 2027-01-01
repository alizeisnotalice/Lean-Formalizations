module

public import Gap.Angular.SampledCurlSource
public import Gap.Angular.MeasurableNormalLaw
public import Gap.Geometry.RankThreeIsometry

/-! # The true rank-three wedge multiplier on a sampled normal line -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Finset Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

def wedgeRankThree (d : Amb n) (B : End n) : RankThree n :=
  rankThreeOfForm (wedgeTensor d B)

private theorem weighted_normSq_sum_le {κ V : Type*} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i,p i = 1) (F : κ → V) :
    ‖∑ i,p i • F i‖^2 ≤ ∑ i,p i*‖F i‖^2 := by
  have hT : ‖∑ i,p i • F i‖ ≤ ∑ i,p i*‖F i‖ := by
    have h := norm_sum_le Finset.univ (fun i => p i • F i)
    simpa only [norm_smul,Real.norm_of_nonneg (hp _)] using h
  have hS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*‖F i‖)
  have he (i : κ) : Real.sqrt (p i)*(Real.sqrt (p i)*‖F i‖) = p i*‖F i‖ := by
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (hp i)]
  simp only [he,mul_pow,Real.sq_sqrt (hp _),hm,one_mul] at hS
  exact (pow_le_pow_left₀ (norm_nonneg _) hT 2).trans hS

private theorem sum_wedge_sq {κ : Type*} [Fintype κ] (a b : κ → ℝ) :
    (∑ i,∑ j,(a i*b j-a j*b i)^2) =
      2*((∑ i,a i^2)*(∑ j,b j^2)-(∑ i,a i*b i)^2) := by
  have he (i j : κ) :
      (a i*b j-a j*b i)^2 = a i^2*b j^2+a j^2*b i^2-2*((a i*b i)*(a j*b j)) := by ring
  have h₁ : (∑ i,∑ j,a i^2*b j^2) = (∑ i,a i^2)*(∑ j,b j^2) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  have h₂ : (∑ i,∑ j,a j^2*b i^2) = (∑ i,a i^2)*(∑ j,b j^2) :=
    Finset.sum_comm.trans h₁
  have h₃ : (∑ i,∑ j,2*((a i*b i)*(a j*b j))) = 2*(∑ i,a i*b i)^2 := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,h₁,h₂,h₃]
  ring

private theorem wedgeRankThree_rankOne_normSq (d v : Amb n) (hv : ‖v‖ = 1) :
    ‖wedgeRankThree d (rankOne ℝ v v)‖^2 = 2*(‖d‖^2-⟪d,v⟫_ℝ^2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let a := fun i => ⟪d,e i⟫_ℝ
  let b := fun i => ⟪v,e i⟫_ℝ
  have ha : (∑ i,a i^2) = ‖d‖^2 := by
    simpa only [a,Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_left d
  have hb : (∑ i,b i^2) = 1 := by
    have hh : (∑ i,b i^2) = ‖v‖^2 := by
      simpa only [b,Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_left v
    simpa only [hv,one_pow] using hh
  have hdv : (∑ i,a i*b i) = ⟪d,v⟫_ℝ := by
    have he : (∑ i,a i*b i) = ∑ i,⟪d,e i⟫_ℝ*⟪e i,v⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [a,b]
      rw [real_inner_comm (e i) v]
    exact he.trans (e.sum_inner_mul_inner d v)
  have hform (i j k : Fin (n+2)) :
      rankThreePair (wedgeRankThree d (rankOne ℝ v v)) (e i) (e j) (e k) =
        (a i*b j-a j*b i)*b k := by
    rw [rankThreePair_e]
    change wedgeTensor d (rankOne ℝ v v) (e i) (e j) (e k) = _
    simp only [wedgeTensor,rankOne_apply,real_inner_smul_right,a,b]
    rw [real_inner_comm v (e j),real_inner_comm v (e i)]
    ring
  rw [rankThreeSq_eq_basis _ e e e]
  simp only [hform,mul_pow,← Finset.mul_sum,hb,mul_one,sum_wedge_sq,ha,hdv]

/-- Actual tensor Hilbert norm of the normal-charge curl multiplier. The
rank-one cancellation and the trace-one normal law yield precisely the
intrinsic stress energy. -/
theorem wedgeRankThree_complement_normSq_le (hn : 0 < n) {x d : Amb n} {A : Amb n → End n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hd : ⟪d,x⟫_ℝ = 0)
    (hA : Admissible x (A x)) :
    ‖wedgeRankThree d (complement A x)‖^2 ≤ 2*⟪A x d,d⟫_ℝ := by
  let B := complement A x
  have hB : B.IsPositive := complement_positive_of_admissible hn hx hA
  have hBx : B x = 0 := by
    change proj x x-A x x = 0
    rw [proj_position_zero hn hx,hA.1,sub_zero]
  have hTr : LinearMap.trace ℝ (Amb n) B.toLinearMap = 1 := trace_complement_of_admissible hn hx hA
  obtain ⟨k,p,v,hp,hm,hv,hRep⟩ := finite_normal_sampling hB hBx hTr
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let T := fun i => wedgeRankThree d (rankOne ℝ (v i) (v i))
  have hEq : wedgeRankThree d B = ∑ i,p i • T i := by
    apply PiLp.ext
    rintro ⟨a,b,c⟩
    change wedgeTensor d B (e a) (e b) (e c) =
      (∑ i,p i • T i).ofLp (a,b,c)
    have hSum (i : Fin k) : (p i • T i).ofLp (a,b,c) = p i*wedgeTensor d (rankOne ℝ (v i) (v i)) (e a) (e b) (e c) := rfl
    let J : RankThree n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (n+2) × Fin (n+2) × Fin (n+2) => ℝ) (a,b,c)
    have hS : (∑ i,p i • T i).ofLp (a,b,c) = ∑ i,(p i • T i).ofLp (a,b,c) := map_sum J _ _
    rw [hS]
    simp only [hSum]
    let K := fun i => rankOne ℝ (v i) (v i)
    have he (i : Fin k) : wedgeTensor (d-K i d) (K i) (e a) (e b) (e c) =
        wedgeTensor d (K i) (e a) (e b) (e c) := by
      have hz := wedgeTensor_line_annihilation d (v i) (e a) (e b) (e c)
      change wedgeTensor (K i d) (K i) (e a) (e b) (e c) = 0 at hz
      unfold wedgeTensor at *
      rw [inner_sub_left,inner_sub_left]
      linarith only [hz]
    have hz := wedgeTensor_sampled_complement p v d (e a) (e b) (e c)
    change (∑ i,p i*wedgeTensor (d-K i d) (K i) (e a) (e b) (e c)) =
      wedgeTensor d (∑ i,p i • K i) (e a) (e b) (e c) at hz
    have hKr : (∑ i,p i • K i) = B := hRep
    rw [hKr] at hz
    simpa only [he,K] using hz.symm
  have hP : proj x d = d := by
    rw [proj_apply,real_inner_comm d x,hd,zero_smul,smul_zero,sub_zero]
  rw [hEq]
  refine (weighted_normSq_sum_le hp hm T).trans_eq ?_
  have hi (i : Fin k) : ‖T i‖^2 = 2*(‖d‖^2-⟪d,v i⟫_ℝ^2) :=
    wedgeRankThree_rankOne_normSq d (v i) (hv i).1
  have hB' : ⟪B d,d⟫_ℝ = ∑ i,p i*⟪d,v i⟫_ℝ^2 := by
    rw [← hRep,_root_.sum_apply,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    change ⟪p i • (rankOne ℝ (v i) (v i)) d,d⟫_ℝ = _
    rw [rankOne_apply,real_inner_smul_left,real_inner_smul_left,real_inner_comm d (v i)]
    ring
  have hT : (∑ i,p i*‖T i‖^2) = 2*(‖d‖^2-⟪B d,d⟫_ℝ) := by
    simp only [hi, hB']
    have hRow (i : Fin k) : p i * (2*(‖d‖^2-⟪d,v i⟫_ℝ^2)) =
        2*(p i*‖d‖^2-p i*⟪d,v i⟫_ℝ^2) := by ring
    simp only [hRow,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,hm,one_mul]
  rw [hT]
  change 2*(‖d‖^2-⟪proj x d-A x d,d⟫_ℝ) = _
  rw [hP,inner_sub_left,real_inner_self_eq_norm_sq]
  ring

end YauGap.Recovery
