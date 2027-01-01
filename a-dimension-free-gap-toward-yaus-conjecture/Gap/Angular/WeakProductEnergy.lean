module

public import Gap.Angular.WeakSobolevProduct

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

theorem round_sobolev_product_grad_sq_le {u v Q : Amb n → ℝ} {du dv : Amb n → Amb n}
    (hu : VolumeHOne u du) (hv : VolumeHOne v dv)
    {B C M : ℝ} (hB : ∀ᵐ x ∂round n, |u x| ≤ B)
    (hC : ∀ᵐ x ∂round n, |v x| ≤ C)
    (hQ : AEStronglyMeasurable Q (round n)) (hM : ∀ᵐ x ∂round n, |Q x| ≤ M) :
    (∫ x, (Q x)^2*‖v x • du x+u x • dv x‖^2 ∂round n) ≤
      M^2*(2*(∫ x,(v x)^2*‖du x‖^2 ∂round n)+
        2*B^2*(∫ x,‖dv x‖^2 ∂round n)) := by
  let μ := round n
  let F x := v x • du x
  let G x := u x • dv x
  have hF : MemLp F 2 μ := memLp_round_bdd_smul hv.1.aestronglyMeasurable hu.2.1 hC
  have hG : MemLp G 2 μ := memLp_round_bdd_smul hu.1.aestronglyMeasurable hv.2.1 hB
  have hFG : MemLp (fun x ↦ Q x • (F x+G x)) 2 μ :=
    memLp_round_bdd_smul hQ (hF.add hG) hM
  have hL : Integrable (fun x ↦ (Q x)^2*‖F x+G x‖^2) μ := by
    simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using hFG.integrable_norm_pow (by norm_num)
  have hR₁ : Integrable (fun x ↦ (v x)^2*‖du x‖^2) μ := by
    simpa only [F,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using hF.integrable_norm_pow (by norm_num)
  have hR₂ : Integrable (fun x ↦ ‖dv x‖^2) μ := hv.2.1.integrable_norm_pow (by norm_num)
  rw [← integral_const_mul,← integral_const_mul (r := 2*B^2),← integral_add (hR₁.const_mul 2) (hR₂.const_mul (2*B^2)),← integral_const_mul]
  apply integral_mono_ae hL (((hR₁.const_mul 2).add (hR₂.const_mul (2*B^2))).const_mul _)
  filter_upwards [hB,hM] with x hx hy
  have hN := sq_nonneg ‖F x-G x‖
  rw [norm_sub_sq_real] at hN
  have hSum : ‖F x+G x‖^2 ≤ 2*‖F x‖^2+2*‖G x‖^2 := by
    rw [norm_add_sq_real]
    linarith only [hN]
  have hU : (u x)^2 ≤ B^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hV : (Q x)^2 ≤ M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hGnorm : ‖G x‖^2 ≤ B^2*‖dv x‖^2 := by
    simp only [G,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right hU (sq_nonneg _)
  have hFnorm : ‖F x‖^2 = (v x)^2*‖du x‖^2 := by
    simp only [F,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  change (Q x)^2*‖F x+G x‖^2 ≤ M^2*(2*((v x)^2*‖du x‖^2)+2*B^2*‖dv x‖^2)
  refine (mul_le_mul_of_nonneg_right hV (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [hFnorm] at hSum
  exact hSum.trans (by linarith only [hGnorm])

end YauGap.Geometry
