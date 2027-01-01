module

public import Gap.Angular.LocalWedgeEnergy

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem norm_sub_unit_rankOne_sq (d ν : Amb n) (hν : ‖ν‖ = 1) :
    ‖d-(rankOne ℝ ν ν) d‖^2 = ‖d‖^2 - ⟪d,(rankOne ℝ ν ν) d⟫_ℝ := by
  rw [norm_sub_sq_real]
  simp only [rankOne_apply,norm_smul,Real.norm_eq_abs,sq_abs,hν,mul_one,real_inner_smul_right]
  rw [real_inner_comm d ν]
  ring

theorem projected_sampled_normal_energy {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (ν : κ → Amb n) (hν : ∀ k, ‖ν k‖ = 1) (hP : ∑ k, p k = 1)
    (d : Amb n) (A : End n) {x : Amb n} (hd : ⟪d,x⟫_ℝ = 0)
    (hB : (∑ k, p k • rankOne ℝ (ν k) (ν k)) = proj x - A) :
    (∑ k, p k*‖d-(rankOne ℝ (ν k) (ν k)) d‖^2) = ⟪d,A d⟫_ℝ := by
  let J k := rankOne ℝ (ν k) (ν k)
  have hPoint : (∑ k, p k*⟪d,J k d⟫_ℝ) = ⟪d,(proj x-A) d⟫_ℝ := by
    rw [← hB,_root_.sum_apply,inner_sum]
    apply Finset.sum_congr rfl
    intro k _
    change p k*⟪d,J k d⟫_ℝ = ⟪d,p k • J k d⟫_ℝ
    rw [real_inner_smul_right]
  change (∑ k,p k*‖d-J k d‖^2) = _
  have hNorm (k : κ) : ‖d-J k d‖^2 = ‖d‖^2-⟪d,J k d⟫_ℝ :=
    norm_sub_unit_rankOne_sq d (ν k) (hν k)
  simp only [hNorm,mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul,hP,one_mul,hPoint]
  change ‖d‖^2-⟪d,proj x d-A d⟫_ℝ = _
  have hProj : proj x d = d := by
    rw [proj_apply,(real_inner_comm d x).trans hd,zero_smul,smul_zero,sub_zero]
  rw [inner_sub_right,hProj,real_inner_self_eq_norm_sq]
  ring

private theorem sum_weighted_sq_dominate {κ : Type*} [Fintype κ] (p a : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : (∑ i,p i) = 1) :
    (∑ i,p i*a i)^2 ≤ ∑ i,p i*(a i)^2 := by
  let u i := Real.sqrt (p i)
  let v i := u i*a i
  have hu (i : κ) : u i^2 = p i := Real.sq_sqrt (hp _)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h₁ (i : κ) : u i*v i = p i*a i := by
    change u i*(u i*a i) = p i*a i
    rw [← mul_assoc,← pow_two,hu]
  have h₂ (i : κ) : v i^2 = p i*(a i)^2 := by
    change (u i*a i)^2 = _
    rw [mul_pow,hu]
  simpa only [h₁,h₂,hu,hs,one_mul] using h

/-- Averaging the genuine sampled rank-one wedges costs precisely the
quadratic form of the given stress, uniformly in the ambient dimension. -/
theorem sampled_wedge_energy_bound {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (ν : κ → Amb n) (hp : ∀ k, 0 ≤ p k)
    (hν : ∀ k, ‖ν k‖ = 1) (hP : ∑ k, p k = 1)
    (d : Amb n) (A : End n) {x : Amb n} (hd : ⟪d,x⟫_ℝ = 0)
    (hB : (∑ k, p k • rankOne ℝ (ν k) (ν k)) = proj x - A) :
    let J k := rankOne ℝ (ν k) (ν k)
    ‖∑ k, p k • wedgeRankThree (d-J k d) (J k)‖^2 ≤ 4*⟪d,A d⟫_ℝ := by
  let J k := rankOne ℝ (ν k) (ν k)
  let U k := wedgeRankThree (d-J k d) (J k)
  let T := ∑ k, p k • U k
  let a k := ‖d-J k d‖
  have hTri : ‖T‖ ≤ 2*(∑ k,p k*a k) := by
    have hN := norm_sum_le (s := (Finset.univ : Finset κ)) (fun k ↦ p k • U k)
    calc
      _ ≤ ∑ k, p k*‖U k‖ := by simpa only [T,norm_smul,Real.norm_of_nonneg (hp _)] using hN
      _ ≤ ∑ k,p k*(2*a k) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp _)
        have hi := wedgeRankThree_norm_le (d-J i d) (J i)
        rw [show hsSq (J i)=1 from hsSq_rankOne_unit (ν i) (hν i),Real.sqrt_one,mul_one] at hi
        exact hi
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hCS := sum_weighted_sq_dominate p a hp hP
  have hPj := projected_sampled_normal_energy p ν hν hP d A hd hB
  change (∑ k,p k*(a k)^2) = _ at hPj
  rw [hPj] at hCS
  change ‖T‖^2 ≤ _
  calc
    _ ≤ (2*(∑ k,p k*a k))^2 := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    _ ≤ _ := by
      rw [mul_pow,show (2:ℝ)^2=4 by norm_num]
      exact mul_le_mul_of_nonneg_left hCS (by norm_num : (0:ℝ) ≤ 4)

end YauGap.Geometry
