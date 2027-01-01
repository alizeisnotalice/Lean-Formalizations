module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Contracting

/-! The Bellman obstacle equation in `L²(τ)` from §7.1. The operator domain is a
real vector space, so the statement can be used with the common Sobolev domain.
Bijectivity and coercivity of the sum are separate elliptic inputs. -/

@[expose] public section

namespace YauGap.Moving

open MeasureTheory
open scoped InnerProductSpace NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem lipschitzWith_abs : LipschitzWith 1 (abs : ℝ → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y

private noncomputable def lpAbs (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  lipschitzWith_abs.compLp (abs_zero) f

private theorem lpAbs_spec (f : Lp ℝ 2 μ) : lpAbs f =ᵐ[μ] fun x => |f x| :=
  lipschitzWith_abs.coeFn_compLp abs_zero f

private theorem lpAbs_lipschitz : LipschitzWith 1 (lpAbs (μ := μ)) :=
  lipschitzWith_abs.lipschitzWith_compLp abs_zero

/-- The quantitative squared norm difference in the obstacle contraction. -/
theorem obstacle_difference_bound
    (Y Z : V →ₗ[ℝ] Lp ℝ 2 μ) {k : ℝ≥0} (u : V)
    (hcoercive : (1 - (k : ℝ)^2) * ‖Y u + Z u‖^2 ≤ 4 * ⟪Y u, Z u⟫_ℝ) :
    ‖Y u - Z u‖ ≤ (k : ℝ) * ‖Y u + Z u‖ := by
  have hsquare : ‖Y u - Z u‖^2 ≤ ((k : ℝ) * ‖Y u + Z u‖)^2 := by
    rw [mul_pow, norm_sub_sq_real, norm_add_sq_real] at *
    nlinarith only [hcoercive]
  nlinarith only [hsquare, norm_nonneg (Y u - Z u),
    mul_nonneg k.coe_nonneg (norm_nonneg (Y u + Z u))]

/-- Solve `max (Yu - f) (Zu - g) = 0` almost everywhere by the obstacle fixed
point. The residuals, and the absolute value in the fixed point, use the actual
measurable `L²(μ)` classes. -/
theorem existsUnique_obstacle
    (Y Z : V →ₗ[ℝ] Lp ℝ 2 μ) (hbij : Function.Bijective (Y + Z))
    {k : ℝ≥0} (hk : k < 1)
    (hcoercive : ∀ u, (1 - (k : ℝ)^2) * ‖Y u + Z u‖^2 ≤ 4 * ⟪Y u, Z u⟫_ℝ)
    (f g : Lp ℝ 2 μ) :
    ∃! u : V, ∀ᵐ x ∂μ, max (Y u x - f x) (Z u x - g x) = 0 := by
  let T := LinearEquiv.ofBijective (Y + Z) hbij
  have hT (u : V) : T u = Y u + Z u := rfl
  let F : Lp ℝ 2 μ → Lp ℝ 2 μ :=
    fun w => f + g - lpAbs (Y (T.symm w) - Z (T.symm w) - f + g)
  have hF : ContractingWith k F := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_⟩
    let u₁ := T.symm w₁
    let u₂ := T.symm w₂
    let r (u : V) := Y u - Z u - f + g
    have hdist (u v : V) : dist (r u) (r v) = ‖Y (u - v) - Z (u - v)‖ := by
      rw [dist_eq_norm]
      congr 1
      simp only [r, map_sub]
      abel
    have hsum : Y (u₁ - u₂) + Z (u₁ - u₂) = w₁ - w₂ := by
      rw [← hT, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    calc
      dist (F w₁) (F w₂) = dist (lpAbs (r u₁)) (lpAbs (r u₂)) := by
        change dist (f + g - _) (f + g - _) = _
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      _ ≤ dist (r u₁) (r u₂) := by simpa using lpAbs_lipschitz.dist_le_mul (r u₁) (r u₂)
      _ ≤ (k : ℝ) * dist w₁ w₂ := by
        rw [hdist, dist_eq_norm, ← hsum]
        exact obstacle_difference_bound Y Z _ (hcoercive _)
  have hfixed (u : V) : Function.IsFixedPt F (T u) ↔
      (∀ᵐ x ∂μ, max (Y u x - f x) (Z u x - g x) = 0) := by
    change F (T u) = T u ↔ _
    have lhs : F (T u) = f + g - lpAbs (Y u - Z u - f + g) := by
      simp only [F, LinearEquiv.symm_apply_apply]
    rw [lhs, hT]
    let r₁ := Y u - Z u
    let r₂ := r₁ - f
    let r₃ := r₂ + g
    have hpoint : ∀ᵐ x ∂μ,
        ((f + g - lpAbs r₃ : Lp ℝ 2 μ) x = (Y u + Z u : Lp ℝ 2 μ) x) ↔
          max (Y u x - f x) (Z u x - g x) = 0 := by
      filter_upwards [Lp.coeFn_add f g, Lp.coeFn_add (Y u) (Z u),
        Lp.coeFn_sub (f + g) (lpAbs r₃), lpAbs_spec r₃,
        Lp.coeFn_add r₂ g, Lp.coeFn_sub r₁ f, Lp.coeFn_sub (Y u) (Z u)]
        with x hfg hsu hleft habs hr₃ hr₂ hr₁
      simp only [Pi.add_apply, Pi.sub_apply] at hfg hsu hleft hr₃ hr₂ hr₁
      rw [hleft, hfg, hsu, habs, hr₃, hr₂, hr₁]
      by_cases hab : Y u x - f x ≤ Z u x - g x
      · rw [max_eq_right hab, abs_of_nonpos (by linarith)]
        constructor <;> intro heq <;> linarith
      · rw [max_eq_left (le_of_not_ge hab), abs_of_nonneg (by linarith)]
        constructor <;> intro heq <;> linarith
    constructor
    · intro heq
      filter_upwards [hpoint] with x hx
      exact hx.mp (congrArg (fun a : Lp ℝ 2 μ => a x) heq)
    · intro heq
      apply Lp.ext
      filter_upwards [hpoint, heq] with x hx hx'
      exact hx.mpr hx'
  let w := hF.fixedPoint F
  let u := T.symm w
  have hu : T u = w := T.apply_symm_apply w
  refine ⟨u, (hfixed u).mp ?_, fun u' hu' => ?_⟩
  · rw [hu]
    exact hF.fixedPoint_isFixedPt
  apply T.injective
  exact (hF.fixedPoint_unique ((hfixed u').mpr hu')).trans hu.symm

end YauGap.Moving
