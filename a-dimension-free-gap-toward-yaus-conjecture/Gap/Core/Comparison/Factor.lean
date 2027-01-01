module
public import Gap.Core.Comparison.Mask

/-! # Gaussian decay after the second-moment Cauchy–Schwarz inequality -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def rate := bandHeatExponent/2
def late (U l : ℝ) := if U < 2*l then (1 : ℝ) else 0
def envelope (U d l : ℝ) := Real.exp (-(rate*d^2))+late U l
def heatProfile (U d l : ℝ) := Real.exp (-(bandHeatExponent*d^2))+late U l

theorem profile_estimates (U d l : ℝ) :
    0 ≤ envelope U d l ∧ heatProfile U d l ≤ 2 ∧ heatProfile U d l ≤ (envelope U d l)^2 := by
  have h0 := Real.exp_pos (-(rate*d^2))
  have h1 : Real.exp (-(bandHeatExponent*d^2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by apply neg_nonpos.mpr; unfold bandHeatExponent; positivity)
  have he : (Real.exp (-(rate*d^2)))^2 = Real.exp (-(bandHeatExponent*d^2)) := by
    rw [sq,← Real.exp_add]
    congr 1
    unfold rate
    ring
  unfold heatProfile envelope late
  split <;> constructor
  all_goals first | positivity | exact ⟨by linarith only [h1],by linarith only [he,h0]⟩

theorem upper_factor {t l : ℝ} (ht : 0 < t) (hl : t/2 ≤ l) :
    1+(t/l)^(3/4 : ℝ) ≤ 3 := by
  have hp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hh : t/l ≤ 2 := (div_le_iff₀ hp).mpr (by linarith only [hl])
  have hq := (Real.rpow_le_rpow (div_nonneg ht.le hp.le) hh (by norm_num : (0:ℝ) ≤ 3/4)).trans
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
  linarith only [hq]

theorem adjusted_budget {U d l X Y H : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hY' : Y ≤ 3) (hH : H ≤ X*Y*heatProfile U d l) :
    H ≤ 6*X ∧ H ≤ (envelope U d l)^2*(6*X) := by
  obtain ⟨_,h1,h2⟩ := profile_estimates U d l
  constructor
  · apply hH.trans
    apply (mul_le_mul_of_nonneg_left h1 (mul_nonneg hX hY)).trans
    linarith only [mul_le_mul_of_nonneg_left hY' hX]
  · apply hH.trans
    apply (mul_le_mul_of_nonneg_left h2 (mul_nonneg hX hY)).trans
    rw [mul_comm _ ((envelope U d l)^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hY' hX,hX]

end YauGap.Comparison
