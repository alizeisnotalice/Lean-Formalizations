module

public import Gap.Geometry.CommonScalarM18Time
public import Gap.Geometry.CommonCutoffRootIntegrable

/-! # Current cost for a physical weak product with a common linear cutoff -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

theorem common_linear_cutoff_current_point (B : Transport.Range S c C T) {t : ℝ}
    (H : Amb n → ℝ) (D d : Amb n → Amb n)
    (hH : ∀ᵐ x ∂weighted ρ, |H x| ≤ 1)
    (hd : ∀ᵐ x ∂weighted ρ, x ∉ centralBand c C s S.scale t → d x = 0)
    (he : d =ᵐ[weighted ρ] fun x => H x • Transport.commonGradient S x+S.weight x • D x) :
    ∀ᵐ x ∂weighted ρ, 0 ≤ currentFisher A d S.weight x ∧
      currentFisher A d S.weight x ≤ (centralBand c C s S.scale t).indicator
        (fun x => 2*commonFisherBase S x+2*commonCutoffRootCost S D x) x := by
  filter_upwards [hH,hd,he,pair.2.2.1.2.1] with x hx hSupp hEq hxR
  let W := S.weight x
  let U := Transport.commonGradient S x
  have hW : 0 ≤ W := (S.weight_bounded B.hs.le).1 x
  have hA := (pair.2.2.2 x hxR).2.1.2.2.1
  refine ⟨div_nonneg (hA _) hW,?_⟩
  by_cases hxB : x ∈ centralBand c C s S.scale t
  · rw [Set.indicator_of_mem hxB]
    change currentFisher A d S.weight x ≤ _
    rcases hW.eq_or_lt with h₀ | hw
    · have hEqW : S.weight x = 0 := h₀.symm
      simp only [currentFisher,commonFisherBase,commonCutoffRootCost,hEqW,div_zero,zero_mul,add_zero]
      norm_num
    · have hJ := stress_energy_two_term hA U (D x) (H x) W
      have hH₂ : H x^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hJ' : ⟪A x (d x),d x⟫_ℝ ≤ 2*⟪A x U,U⟫_ℝ+2*W^2*⟪A x (D x),D x⟫_ℝ := by
        rw [hEq]
        refine hJ.trans (add_le_add_left ?_ _)
        rw [show (2:ℝ)*⟪A x U,U⟫_ℝ = 2*1*⟪A x U,U⟫_ℝ by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH₂ (by norm_num)) (hA _)
      unfold currentFisher commonFisherBase commonCutoffRootCost
      have hJ'' := div_le_div_of_nonneg_right hJ' hw.le
      rw [add_div,mul_div_assoc] at hJ''
      have he₀ : 2*W^2*⟪A x (D x),D x⟫_ℝ/W = 2*(W*⟪A x (D x),D x⟫_ℝ) := by
        field_simp [hw.ne']
      rw [he₀] at hJ''
      linarith only [hJ'',hW]
  · rw [Set.indicator_of_notMem hxB]
    simp [currentFisher,hSupp hxB]

end YauGap.Geometry
