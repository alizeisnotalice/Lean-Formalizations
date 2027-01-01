module

public import Gap.Endpoint.TransferScoreSplit

@[expose] public noncomputable section

namespace YauGap.Endpoint

open InnerProductSpace YauGap.Geometry
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- The measured normal sampling recovers the actual quadratic stress
energy of the projected derivative at a carrying point. -/
theorem sampled_normal_projection_energy
    {ι : Type*} [Fintype ι] {x v : Amb n} (hv : ⟪v,x⟫_ℝ = 0)
    {A : Amb n → End n} (p : ι → ℝ) (ν : ι → Amb n)
    (hp : (∑ i, p i) = 1) (hν : ∀ i, ‖ν i‖ = 1)
    (hB : (∑ i, p i • rankOne ℝ (ν i) (ν i)) = complement A x) :
    (∑ i, p i * ‖(lineComplement (ν i)) v‖^2) = ⟪A x v,v⟫_ℝ := by
  have hNorm (i : ι) : ‖lineComplement (ν i) v‖^2 =
      ‖v‖^2 - ⟪ν i,v⟫_ℝ^2 := by
    rw [lineComplement_apply,norm_sub_sq_real,real_inner_smul_right,norm_smul,hν i,
      Real.norm_eq_abs,mul_one,sq_abs,show ⟪v,ν i⟫_ℝ = ⟪ν i,v⟫_ℝ from real_inner_comm _ _]
    ring
  simp_rw [hNorm,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
  have hSum : (∑ i, p i * ⟪ν i,v⟫_ℝ^2) = ⟪complement A x v,v⟫_ℝ := by
    rw [← hB,_root_.sum_apply,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    change p i * ⟪ν i,v⟫_ℝ^2 = ⟪p i • (rankOne ℝ (ν i) (ν i) v),v⟫_ℝ
    rw [real_inner_smul_left,rankOne_apply,real_inner_smul_left,pow_two]
  rw [hSum]
  have hP : proj x v = v := by
    change v - (n : ℝ)⁻¹ • (⟪x,v⟫_ℝ • x) = v
    rw [show ⟪x,v⟫_ℝ = 0 from (real_inner_comm _ _).trans hv,zero_smul,smul_zero,sub_zero]
  unfold complement
  change ‖v‖^2 - ⟪proj x v-A x v,v⟫_ℝ = _
  rw [hP,inner_sub_left,real_inner_self_eq_norm_sq]
  ring

/-- The actual vector, averaged over the same projected normal law, is
the stress applied to the tangential derivative. -/
theorem sampled_normal_projection_mean
    {ι : Type*} [Fintype ι] {x v : Amb n} (hv : ⟪v,x⟫_ℝ = 0)
    {A : Amb n → End n} (p : ι → ℝ) (ν : ι → Amb n)
    (hp : (∑ i, p i) = 1)
    (hB : (∑ i, p i • rankOne ℝ (ν i) (ν i)) = complement A x) :
    (∑ i, p i • lineComplement (ν i) v) = A x v := by
  have hBv := congrArg (fun A : End n => A v) hB
  have hProj : proj x v = v := by
    change v - (n : ℝ)⁻¹ • (⟪x,v⟫_ℝ • x) = v
    rw [show ⟪x,v⟫_ℝ = 0 from (real_inner_comm _ _).trans hv,zero_smul,smul_zero,sub_zero]
  have hh : (∑ i, (p i * ⟪ν i,v⟫_ℝ) • ν i) = v - A x v := by
    rw [_root_.sum_apply] at hBv
    change (∑ i, (p i • rankOne ℝ (ν i) (ν i)) v) = proj x v - A x v at hBv
    rw [hProj] at hBv
    refine Eq.trans ?_ hBv
    apply Finset.sum_congr rfl
    intro i hi
    change (p i*⟪ν i,v⟫_ℝ) • ν i = p i • (rankOne ℝ (ν i) (ν i) v)
    rw [rankOne_apply,smul_smul]
  simp_rw [lineComplement_apply, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul,
    hp,one_smul,hh,sub_sub_cancel]

end YauGap.Endpoint
