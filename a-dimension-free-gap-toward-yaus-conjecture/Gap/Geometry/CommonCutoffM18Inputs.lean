module

public import Gap.Geometry.CommonScalePhysicalJet

/-! # The two original scalar budgets needed by the weak local tensor -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem common_square_cutoff_m18_inputs_point (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {f : ℝ} (hf : |f| ≤ 1) (D : Amb n) :
    let W := S.weight x
    let g := W*f^2
    let d := f^2 • Transport.commonGradient S x+W • ((2*f) • D)
    (W = 0 → g = 0 ∧ d = 0) ∧
    (0 ≤ g^2/W ∧ g^2/W ≤ g) ∧
    (0 ≤ ⟪A x d,d⟫_ℝ/W ∧ ⟪A x d,d⟫_ℝ/W ≤ ⟪A x d,d⟫_ℝ/g) := by
  intro W g d
  have hW : 0 ≤ W := (S.weight_bounded hs.le).1 x
  have hA := (pair.2.2.2 x hx).2.1.2.2.1
  have hF : f^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hf 2
  have hg : 0 ≤ g := mul_nonneg hW (sq_nonneg _)
  have hG : g ≤ W := mul_le_of_le_one_right hW hF
  refine ⟨?_,⟨div_nonneg (sq_nonneg _) hW,?_⟩,⟨div_nonneg (hA _) hW,?_⟩⟩
  · intro h0
    have hz : Transport.commonGradient S x = 0 := Transport.commonGradient_zero S h0
    dsimp only [g,d]
    rw [h0,hz,zero_mul,zero_smul,smul_zero,add_zero]
    exact ⟨rfl,rfl⟩
  · rcases hW.eq_or_lt with h0 | hw
    · simp [g,← h0]
    · apply (div_le_iff₀ hw).mpr
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hG hg
  · rcases hg.eq_or_lt with h0 | hpos
    · have hz : W*f^2 = 0 := h0.symm
      have hDz : d = 0 := by
        rcases mul_eq_zero.mp hz with hW0 | hF0
        · have hG0 : Transport.commonGradient S x = 0 := Transport.commonGradient_zero S hW0
          unfold d
          rw [hW0,hG0,zero_smul,smul_zero,add_zero]
        · have hz : f = 0 := sq_eq_zero_iff.mp hF0
          simp [d,hz]
      rw [hDz,map_zero,inner_zero_left,zero_div,zero_div]
    · exact div_le_div_of_nonneg_left (hA _) hpos hG

end YauGap.Geometry
