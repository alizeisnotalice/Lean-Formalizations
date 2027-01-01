module

public import Gap.Angular.CommonRatioMultiplier
public import Gap.Recovery.CommonDensityTrace

open MeasureTheory Filter Set InnerProductSpace YauGap.Recovery YauGap.Heat
open scoped ContDiff InnerProductSpace Topology ENNReal BigOperators

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- A component of the actual positive sum is bounded by the common weight. -/
theorem commonWeight_component_le {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (c b : ι → ℝ) (u : ι → Amb n → ℝ) (hc : ∀ k ∈ I, 0 ≤ c k)
    {i : ι} (hi : i ∈ I) (x : Amb n) :
    c i*obstacleWeight (b i) (u i) x ≤ commonWeight I c b u x := by
  unfold commonWeight
  exact Finset.single_le_sum (fun k hk ↦ mul_nonneg (hc k hk) (obstacleWeight_nonneg _ _ _)) hi

/-- The true short common heat-density bound gives the precise scalar trace
input of the common ratio estimate. -/
theorem common_ratio_scalar_trace (hn : 0 < n) {μ : Measure (Amb n)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {s t D : ℝ} (hs : 0 < s) (ht : 0 < t) (hD : 0 ≤ D) (j : ℤ)
    (hDensity : ∀ r > 0, r ≤ t → ∀ x, ‖x‖ = Real.sqrt n →
      (∫ y, kernel n r y x ∂μ) ≤ D*(2:ℝ)^j*(s/t)*(t/r)^(51/100:ℝ))
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let K := (2+4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2)*D
    (∫ x,η x^2 ∂μ) ≤ K*(2:ℝ)^j*s*scalarFirstEnergy t η := by
  let β := (51/100 : ℝ)
  let D' := D*(2:ℝ)^j*s*t^(β-1)
  have hD' : 0 ≤ D' := mul_nonneg (mul_nonneg (mul_nonneg hD (zpow_nonneg (by norm_num) _)) hs.le)
    (Real.rpow_nonneg ht.le _)
  have hDen (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      (∫ y,kernel n r y x ∂μ) ≤ D'*r^(-β) := by
    have hEq : D*(2:ℝ)^j*(s/t)*(t/r)^β = D'*r^(-β) := by
      rw [Real.div_rpow ht.le hr.le,Real.rpow_neg hr.le]
      dsimp only [D']
      rw [Real.rpow_sub ht,Real.rpow_one]
      ring
    exact (hDensity r hr hrt x hx).trans_eq hEq
  have h := short_heat_density_scalar_trace hn hμ hη hD' (by norm_num [β]) ht hDen
  have hPow : t^(β-1)*t^(1-β) = 1 := by
    rw [← Real.rpow_add ht,show β-1+(1-β)=0 by ring,Real.rpow_zero]
  refine h.trans_eq ?_
  rw [show (1-β)/2 = (49/200 : ℝ) by norm_num [β]]
  dsimp only [D',scalarFirstEnergy]
  rw [mul_assoc (2+4/(1-(2:ℝ)^(-(49/200 : ℝ)))^2),
    mul_assoc (D*(2:ℝ)^j*s),hPow,mul_one]
  ring

end YauGap.Geometry
