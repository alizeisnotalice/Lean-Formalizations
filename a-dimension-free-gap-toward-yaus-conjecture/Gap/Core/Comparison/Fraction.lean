module
public import Gap.Core.Comparison.LogTime

/-! # Fractional displacement bound down to arbitrarily small heat times -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {r t l H a : ℝ}

def firstExponent : ℝ := 51/100
def gainExponent : ℝ := 49/100

theorem fraction_eq (hr : 0 < r) (ht : 0 < t) :
    (t/(r*t))^firstExponent = r^(-firstExponent) ∧
    (t/(r*t/2))^firstExponent ≤ 2*r^(-firstExponent) ∧
    r*r^(-firstExponent) = r^gainExponent := by
  have he : t/(r*t) = r⁻¹ := by field_simp
  have he' : t/(r*t/2) = 2*r⁻¹ := by field_simp
  rw [he,he',Real.rpow_neg_eq_inv_rpow,Real.mul_rpow (by norm_num) (by positivity)]
  refine ⟨rfl,mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
    (by unfold firstExponent; norm_num)) (by positivity),?_⟩
  rw [← Real.rpow_neg_eq_inv_rpow]
  have hc := Real.rpow_add hr 1 (-firstExponent)
  rw [Real.rpow_one,show (1:ℝ)+(-firstExponent) = gainExponent by unfold firstExponent gainExponent; ring] at hc
  exact hc.symm

theorem at_half (hr : 0 < r) (ht : 0 < t) (hH : 0 ≤ H) {u b : ℝ}
    (hu : u ≤ H*(t/(r*t/2))^firstExponent*Real.exp (-(b^2/245760000))) :
    u ≤ 2*H*r^(-firstExponent) := by
  have h1 := (fraction_eq hr ht).2.1
  have hp := mul_nonneg hH (Real.rpow_nonneg (by positivity : 0 ≤ t/(r*t/2)) firstExponent)
  have he : Real.exp (-(b^2/245760000)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  apply (hu.trans (mul_le_of_le_one_right hp he)).trans
  exact (mul_le_mul_of_nonneg_left h1 hH).trans_eq (by ring)

theorem at_full (hr : 0 < r) (ht : 0 < t) (hH : 0 ≤ H) {u b : ℝ}
    (hu : u ≤ H*(t/(r*t))^firstExponent*Real.exp (-(b^2/245760000))) :
    u ≤ (Real.exp (-(rate*b^2)))^2*(2*H*r^(-firstExponent)) := by
  rw [(fraction_eq hr ht).1] at hu
  rw [sq,← Real.exp_add,mul_comm (Real.exp _)]
  apply hu.trans
  apply mul_le_mul _ _ (Real.exp_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith only [hH]) (by positivity)
  · apply Real.exp_le_exp.mpr
    unfold rate bandHeatExponent
    linarith only [sq_nonneg b]

end YauGap.Comparison
