module

public import Gap.Geometry.RoundCalculus
public import Gap.Moving.SmoothGraph

@[expose] public noncomputable section

open InnerProductSpace MeasureTheory
open scoped ContDiff InnerProductSpace

namespace YauGap.Selection

variable {n : ℕ} {A : Amb n → End n}

private theorem gradS_product {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradS (f*g) = fun x => f x • gradS g x + g x • gradS f x := by
  funext x
  unfold gradS gradient
  change proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ (fun y => f y*g y) x)) =
    f x • proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ g x)) +
      g x • proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ f x))
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]

private theorem stressDivTest_add {Y Z : Amb n → Amb n} (x : Amb n)
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    stressDivTest A (fun y => Y y+Z y) x = stressDivTest A Y x + stressDivTest A Z x := by
  simp only [stressDivTest, fderiv_fun_add hY hZ, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- The actual stress generator has the Leibniz rule used by the
low-frequency majorant, with the full coefficient two. -/
theorem stress_generator_product {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Amb n) (hA : Admissible x (A x)) :
    Lop A (f*g) x = f x * Lop A g x + g x * Lop A f x -
      2*⟪A x (gradient f x),gradient g x⟫_ℝ := by
  change -(LinearMap.trace ℝ (Amb n) ((A x).comp (covD (gradS (f*g)) x)).toLinearMap) = _
  rw [Geometry.trace_covD_stress hA, gradS_product hf hg]
  have h₁ : ContDiff ℝ ∞ (fun y => f y • gradS g y) := hf.smul (Geometry.contDiff_gradS hg)
  have h₂ : ContDiff ℝ ∞ (fun y => g y • gradS f y) := hg.smul (Geometry.contDiff_gradS hf)
  rw [stressDivTest_add (A := A) x (h₁.differentiable (by simp) x) (h₂.differentiable (by simp) x)]
  have hSym : ⟪A x (gradient g x), gradient f x⟫_ℝ =
      ⟪A x (gradient f x), gradient g x⟫_ℝ :=
    (hA.2.1 _ _).trans (real_inner_comm _ _)
  rw [Geometry.stress_product_grad g f hg hf hA, Geometry.stress_product_grad f g hf hg hA, hSym]
  ring

theorem stress_generator_add {f g : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Lop A (f+g) = Lop A f + Lop A g := by
  funext x
  simp only [Lop, Moving.hessS_add hf hg, Pi.add_apply, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add, neg_add]

theorem stress_generator_scale {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    Lop A (c • f) = c • Lop A f := by
  funext x
  simp only [Lop, Moving.hessS_smul c hf, Pi.smul_apply, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  ring

/-- On the smooth common-test space the literal stress generator is linear. -/
def smoothStressGenerator : Limit.SmoothSphereTests n →ₗ[ℝ] (Amb n → ℝ) where
  toFun f := Lop A f.val
  map_add' f g := stress_generator_add f.property g.property
  map_smul' c f := stress_generator_scale f.property c

/-- Smooth eigenfunctions at different intrinsic eigenvalues are orthogonal
for the actual stationary probability. -/
theorem smooth_stress_eigenfunctions_orthogonal (hn : 0 < n) {ρ f g : Amb n → ℝ}
    (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {α β : ℝ}
    (hneq : α ≠ β)
    (hfEig : ∀ x, ‖x‖ = Real.sqrt n → Lop A f x = α*f x)
    (hgEig : ∀ x, ‖x‖ = Real.sqrt n → Lop A g x = β*g x) :
    (∫ x, f x*g x ∂weighted ρ) = 0 := by
  let τ := weighted ρ
  have hStress := h.2.2.1
  have hSym : Geometry.mixedEnergy τ A f g = Geometry.mixedEnergy τ A g f := by
    apply integral_congr_ae
    filter_upwards [hStress.2.2.2.1] with x hx
    exact (hx.2.1 _ _).trans (real_inner_comm _ _)
  have hF : (∫ x, g x*Lop A f x ∂τ) = α * ∫ x, f x*g x ∂τ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hStress.2.1] with x hx
    rw [hfEig x hx]
    ring
  have hG : (∫ x, f x*Lop A g x ∂τ) = β * ∫ x, f x*g x ∂τ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hStress.2.1] with x hx
    rw [hgEig x hx]
    ring
  rw [Geometry.mixedEnergy_eq_integral_Lop hn h hf hg, Geometry.mixedEnergy_eq_integral_Lop hn h hg hf,
    hF, hG] at hSym
  exact (mul_eq_zero.mp (show (α-β)*(∫ x, f x*g x ∂τ) = 0 by linarith only [hSym])).resolve_left
    (sub_ne_zero.mpr hneq)

end YauGap.Selection
