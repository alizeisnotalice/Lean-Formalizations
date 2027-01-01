module

public import Gap.Selection.LocalizedHeatGaussian

@[expose] public noncomputable section

namespace YauGap.Selection

theorem davies_choose_exponent {A d L l t : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hL : 0 < L) (hl : 0 < l) (ht : 0 < t) :
    let α := d*L/(4*A^2*l)
    let Λ := α*A/Real.sqrt L
    (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l)*Real.exp (-α*d) ≤
      6*(1/t+1/l)*Real.exp (-(1/(16*A^2))*d^2*(L/l)) := by
  let α := d*L/(4*A^2*l)
  let Λ := α*A/Real.sqrt L
  let x := d^2*L/(8*A^2*l)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx₂ : 2*Λ^2 = x/l := by
    unfold Λ α x
    rw [div_pow,Real.sq_sqrt hL.le]
    field_simp [hL.ne',hA.ne',hl.ne']
    <;> ring
  have he : 2*Λ^2*l+ -α*d = -x := by
    rw [show 2*Λ^2*l = (2*Λ^2)*l by ring,hx₂]
    unfold α x
    field_simp [hA.ne',hl.ne']
    <;> ring
  have hh : -(1/(16*A^2))*d^2*(L/l) = -x/2 := by unfold x; ring
  change (t⁻¹+4/l+2*Λ^2)*Real.exp (2*Λ^2*l)*Real.exp (-α*d) ≤
    6*(1/t+1/l)*Real.exp (-(1/(16*A^2))*d^2*(L/l))
  rw [mul_assoc (t⁻¹+4/l+2*Λ^2),← Real.exp_add,he,hx₂,hh]
  have hE : Real.exp (-x) ≤ Real.exp (-x/2) := Real.exp_le_exp.mpr (by linarith only [hx])
  have hXE : x*Real.exp (-x) ≤ 2*Real.exp (-x/2) := by
    have hh₁ := (le_add_of_nonneg_right zero_le_one : x/2 ≤ x/2+1).trans (Real.add_one_le_exp (x/2))
    have hh₂ := mul_le_mul_of_nonneg_right hh₁ (Real.exp_nonneg (-x))
    rw [← Real.exp_add,show x/2 + -x = -x/2 by ring] at hh₂
    linarith only [hh₂]
  have h' := mul_le_mul_of_nonneg_left hE (show 0 ≤ t⁻¹+4/l by positivity)
  have h'' := mul_le_mul_of_nonneg_right hXE (inv_nonneg.mpr hl.le)
  rw [show t⁻¹ = 1/t by simp [one_div]] at h' ⊢
  rw [show (x*Real.exp (-x))*l⁻¹ = (x/l)*Real.exp (-x) by rw [div_eq_mul_inv]; ring,
    show (2*Real.exp (-x/2))*l⁻¹ = (2/l)*Real.exp (-x/2) by rw [div_eq_mul_inv]; ring] at h''
  rw [add_mul]
  refine (add_le_add h' h'').trans ?_
  calc
    _ = (1/t+6/l)*Real.exp (-x/2) := by ring
    _ ≤ (6*(1/t)+6/l)*Real.exp (-x/2) :=
      mul_le_mul_of_nonneg_right
        (add_le_add_left (le_mul_of_one_le_left (by positivity : 0 ≤ 1/t) (by norm_num : (1:ℝ) ≤ 6)) _)
        (Real.exp_nonneg _)
    _ = _ := by ring

end YauGap.Selection
