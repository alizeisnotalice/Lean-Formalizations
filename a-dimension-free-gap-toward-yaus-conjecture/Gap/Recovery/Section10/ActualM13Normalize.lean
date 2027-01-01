module
public import Gap.Angular.CommonW16Normalize
public import Gap.Geometry.CommonM6Summability

@[expose] public noncomputable section
namespace YauGap.Geometry
open MeasureTheory Set InnerProductSpace Moving Endpoint Selection Recovery
open scoped ENNReal InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- The fixed-fraction dual cost is linear in the common level once the
same physical selection pays the genuine M6 and square root cutoff budgets. -/
theorem actual_m13_normalize (Q : CommonPhysicalSources hn p pair s ι)
    {c C T a b M D₁ K₀ E R : ℝ} (B : Transport.Range Q c C T)
    (D : ℝ≥0) (D₃ D₀ : ι → ℝ) (y : ι → RoundDomain n) (K : ι → ℝ)
    (hD₀ : ∀ i ∈ Q.indices, 0 ≤ D₀ i) (hD₁ : 0 ≤ D₁)
    (hK₀ : 0 ≤ K₀) (hR : 0 ≤ R) (hE : E ≤ R*K₀)
    (hBudget : CommonM6Budget Q a b T M D D₃ D₀ y K K₀) :
    commonW16ProfileBound Q c C T D₃ D₀ D₁ y E ≤
      (Real.sqrt (2*commonBandLength c C*(1+C)+8*Components.traceConstant C)+
          D₁*Real.sqrt (4*Components.traceConstant C*(commonBandLength c C+1))) *
        Real.sqrt (1+R)*s*K₀ := by
  have hk : 0 ≤ s*K₀ := mul_nonneg B.hs.le hK₀
  have ha : 0 ≤ R*(s*K₀) := mul_nonneg hR hk
  have hEa : s*E ≤ R*(s*K₀) :=
    (mul_le_mul_of_nonneg_left hE B.hs.le).trans_eq (by ring)
  have hd := common_W16_profile_budget_normalize Q B hD₀ hD₁ y hk ha hEa
    hBudget.curl hBudget.shifted hBudget.fisher hBudget.mixed
  refine hd.trans_eq ?_
  rw [show s*K₀+R*(s*K₀) = (1+R)*(s*K₀) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 1+R)]
  calc
    _ = (Real.sqrt (2*commonBandLength c C*(1+C)+8*Components.traceConstant C)+
          D₁*Real.sqrt (4*Components.traceConstant C*(commonBandLength c C+1))) *
        Real.sqrt (1+R)*(Real.sqrt (s*K₀))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hk]; ring

end YauGap.Geometry
