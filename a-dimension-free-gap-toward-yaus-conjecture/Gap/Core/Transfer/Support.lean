module
public import Gap.Core.Transfer.Costs
public import Gap.Core.Transfer.Maximum

/-! # Pointwise localization on the original input -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def Supported (W : Amb n → ℝ) (M : ℝ) (G : Amb n → ℝ) : Prop :=
  ∀ᵐ x ∂round n, (G x = 0 ∧ gradS G x = 0) ∨ 1 ≤ M*W x

theorem support_point {x : Amb n} (hx : Admissible x (A x)) (hM : 0 ≤ M)
    (hW : 0 ≤ W x) (hg : (G x = 0 ∧ gradS G x = 0) ∨ 1 ≤ M*W x)
    (hf : |F x| ≤ M) (hG : |G x| ≤ M) :
    ⟪A x (F x • gradS G x - G x • gradS F x),gradS L x⟫_ℝ ≤
      M*((e A G x + e A F x)+2*M*(W x*e A L x)) := by
  have h1 : 0 ≤ e A G x := hx.2.2.1 _
  have h2 : 0 ≤ e A F x := hx.2.2.1 _
  have h3 : 0 ≤ e A L x := hx.2.2.1 _
  rcases hg with h0|hw
  · rw [h0.1,h0.2,zero_smul,smul_zero,sub_zero,map_zero,inner_zero_left]
    positivity
  · rw [map_sub,map_smul,map_smul,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    have hc (a : Amb n → ℝ) (c : ℝ) (hc : |c| ≤ M) :
        |c*⟪A x (gradS a x),gradS L x⟫_ℝ| ≤ M*(e A a x+e A L x)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),abs_mul,mul_comm _ 2,mul_left_comm]
      exact mul_le_mul hc (quadratic_pair hx _ _) (by positivity) hM
    have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw h3) hM
    linarith only [(abs_le.mp (hc G _ hf)).2,(abs_le.mp (hc F _ hG)).1,hl,mul_nonneg hM h1,mul_nonneg hM h2,mul_nonneg hM h3]

end YauGap.Transfer
