module
public import Gap.Core.Comparison.BorelLine

/-! # Pointwise wedge comparison and the orbit bound at small fractions -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l Q d : ℝ} {x a : Amb n}
theorem borel_wedge_bound (p : RoundDensityBounds ρ) (hw : Charge w) (hn : 0 < n) (hl : 0 < l) (h : SmoothPair ρ A)
    (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) (hc : OrbitCap (ρ*w) l Q d x) :
    wedgeCost n l ρ A w x a ≤ 2*directionCost hn l ρ A w x a + ‖a‖^2*(1536*l*Q*d) := by
  by_cases hz : a = 0
  · simp [hz,wedgeCost,directionCost]
  have hN : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hz)]
  have hp : ⟪x,‖a‖⁻¹ • a⟫_ℝ = 0 := by rw [real_inner_smul_right,real_inner_comm,ha,mul_zero]
  have hi := mul_le_mul_of_nonneg_left (borel_line_bound p hw hn hl h hx hN hp hc) (sq_nonneg ‖a‖)
  rw [mul_add,mul_left_comm _ (2:ℝ),direction_normalize] at hi
  rw [wedgeCost,axis_normalize hn hx ha]
  exact hi


def errorProfile (H s r : ℝ) := 3072*H*s*r^gainExponent

theorem at_fraction {r t : ℝ} (hs : 0 < s) (hH : 0 ≤ H) (ht : 0 < t) (hr : r ∈ Ioc 0 1)
    (d : Amb n → ℝ)
    (hb : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n →
      heatApply (kernel n) l f y ≤ H*(s/t)*(t/l)^firstExponent*Real.exp (-((d y)^2/245760000)))
    (hx : ‖x‖ = Real.sqrt n) :
    let w := Real.exp (-(rate*(d x)^2))
    ∃ Q, OrbitCap f (r*t) Q w x ∧ 1536*(r*t)*Q*w = errorProfile H s r*w := by
  have hp := mul_pos hr.1 ht
  have hrt := mul_le_of_le_one_left ht.le hr.2
  have hv : 0 ≤ H*(s/t) := by positivity
  have h1 (y : Amb n) (hy : ‖y‖ = Real.sqrt n) := at_half hr.1 ht hv
    (hb (r*t/2) ⟨half_pos hp,(half_le_self hp.le).trans hrt⟩ y hy)
  have h2 := at_full hr.1 ht hv (hb (r*t) ⟨hp,hrt⟩ x hx)
  have hQ : 0 ≤ 2*(H*(s/t))*r^(-firstExponent) := by have := hr.1; positivity
  refine ⟨_,⟨hQ,Real.exp_nonneg _,h1,h2⟩,?_⟩
  unfold errorProfile
  rw [← (fraction_eq hr.1 ht).2.2]
  field_simp
  ring

end YauGap.Comparison
