module
public import Gap.Core.Transfer.NormalMoment

/-! # Line comparison with the full unnormalized derivative weight -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat InnerProductSpace
variable {l Q d : ℝ} {x a : Amb n}

def axis (n : ℕ) (x a : Amb n) : RoundBivector n :=
  ‖sphereBivector n x a‖⁻¹ • sphereBivector n x a

def wedgeCost (n : ℕ) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) (x a : Amb n) :=
  ‖a‖^2 * ∫ y, kernel n l x y * w y * projectedLineGap n A (axis n x a) y ∂weighted ρ

theorem axis_normalize (hn : 0 < n) (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) :
    axis n x a = sphereBivector n x (‖a‖⁻¹ • a) := by
  have he : ‖sphereBivector n x a‖ = ‖a‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sphereBivector_norm_sq_tangent hn hx ha)
  rw [axis,he]
  exact (map_smul (bivectorLinear (unitPoint x)) ‖a‖⁻¹ a).symm

theorem direction_normalize (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) (x a : Amb n) :
    ‖a‖^2 * directionCost hn l ρ A w x (‖a‖⁻¹ • a) = directionCost hn l ρ A w x a := by
  by_cases ha : a = 0
  · simp [ha,directionCost]
  have h₀ := norm_ne_zero_iff.mpr ha
  rw [directionCost,directionCost,map_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp

theorem wedge_bound (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) (hc : LocalDensity ρ w l Q d x) :
    wedgeCost n l ρ A w x a ≤ 2*directionCost hn l ρ A w x a + ‖a‖^2*(1536*l*Q*d) := by
  by_cases hz : a = 0
  · simp [hz,wedgeCost,directionCost]
  have hN : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hz)]
  have hp : ⟪x,‖a‖⁻¹ • a⟫_ℝ = 0 := by rw [real_inner_smul_right,real_inner_comm,ha,mul_zero]
  have hi := mul_le_mul_of_nonneg_left (line_bound hn hl h hx hN hp hc) (sq_nonneg ‖a‖)
  rw [mul_add,mul_left_comm _ (2:ℝ),direction_normalize] at hi
  rw [wedgeCost,axis_normalize hn hx ha]
  exact hi

end YauGap.Transfer
