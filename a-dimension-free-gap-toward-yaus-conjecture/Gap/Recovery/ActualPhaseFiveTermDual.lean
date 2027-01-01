module
public import Gap.Recovery.ActualPhaseProjectionDual

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

/-- Five actual signed error terms control the intrinsic dual norm
without choosing a maximizer that varies measurably with row/time.
All row estimates are required for each original smooth tangent test. -/
theorem phase_projected_dual_five_terms {t : ℝ} {U : Amb n→RankThree n}
    {K₁ K₂ K₃ K₄ K₅ : ℝ}
    (h₁ : 0≤K₁) (h₂ : 0≤K₂) (h₃ : 0≤K₃) (h₄ : 0≤K₄) (h₅ : 0≤K₅)
    (h : ∀ Y : SmoothTangentRankThree n,rankThreeCovariantHOne t Y.val≤1→
      ∃ a b c d e : ℝ,roundRankThreePair n U Y.val=a+b+c+d+e ∧
        a^2≤K₁ ∧ b^2≤K₂ ∧ c^2≤K₃ ∧ d^2≤K₄ ∧ e^2≤K₅) :
    phaseProjectedDualNorm t U^2≤5*(K₁+K₂+K₃+K₄+K₅) := by
  apply phaseProjectedDualNorm_sq_le (by positivity)
  intro Y hY
  obtain ⟨a,b,c,d,e,hEq,ha,hb,hc,hd,he⟩ := h Y hY
  rw [hEq,sq_abs]
  have hsum : (a+b+c+d+e)^2≤5*(a^2+b^2+c^2+d^2+e^2) := by
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]
  exact hsum.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add ha hb) hc) hd) he) (by norm_num))

end YauGap.Recovery
