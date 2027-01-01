module

public import Gap.Recovery.RoundTwoStress

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Geometry InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- Equality on the true sphere implies equality of round gradients of
its smooth ambient representatives. The radial retraction identifies
the tangential derivative without choosing a normal derivative. -/
theorem gradS_congr_round (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hEq : ∀ x, ‖x‖ = Real.sqrt n → f x = g x) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    gradS f x = gradS g x := by
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let y := r⁻¹ • x
  have hy : ‖y‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx, inv_mul_cancel₀ hr.ne']
  have hy₀ : y ≠ 0 := by intro h; simp [h] at hy
  have hyx : r • y = x := smul_inv_smul₀ hr.ne' x
  let F := fun z : Amb n => f (r • z)
  let G := fun z : Amb n => g (r • z)
  have hSame : (F ∘ radialRetraction) =ᶠ[𝓝 y] G ∘ radialRetraction := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show y ∈ ({0} : Set (Amb n))ᶜ from hy₀)] with z hz
    change f (r • radialRetraction z) = g (r • radialRetraction z)
    apply hEq
    rw [norm_smul, Real.norm_of_nonneg hr.le, Hodge.norm_radialRetraction hz, mul_one]
  have hR := (contDiffAt_radialRetraction (k := 1) hy₀).differentiableAt_one
  have hdF : DifferentiableAt ℝ F (radialRetraction y) :=
    (hf.comp (contDiff_id.const_smul r)).differentiable (by simp) _
  have hdG : DifferentiableAt ℝ G (radialRetraction y) :=
    (hg.comp (contDiff_id.const_smul r)).differentiable (by simp) _
  have hD := hSame.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y hdF hR, fderiv_comp y hdG hR, radialRetraction_eq_self_of_norm_eq_one hy] at hD
  have hFDer : fderiv ℝ F y = r • fderiv ℝ f x := by
    rw [show F = (fun z => f (r • z)) from rfl, fderiv_comp_smul, hyx]
  have hGDer : fderiv ℝ G y = r • fderiv ℝ g x := by
    rw [show G = (fun z => g (r • z)) from rfl, fderiv_comp_smul, hyx]
  have hRDer : fderiv ℝ radialRetraction y = proj x := by
    rw [← hyx, proj_scale_eq_unit hn]
    ext1 v
    rw [fderiv_radialRetraction_eq_roundProjection hy, roundProjection,
      Hodge.sphereTangentProjection_apply, real_inner_comm]
  rw [hFDer, hGDer, hRDer] at hD
  apply ext_inner_right ℝ
  intro v
  have he := DFunLike.congr_fun hD v
  change r * fderiv ℝ f x (proj x v) = r * fderiv ℝ g x (proj x v) at he
  have hf' : ⟪gradS f x, v⟫_ℝ = fderiv ℝ f x (proj x v) := by
    rw [gradS, proj_inner_swap, inner_gradient_left]
  have hg' : ⟪gradS g x, v⟫_ℝ = fderiv ℝ g x (proj x v) := by
    rw [gradS, proj_inner_swap, inner_gradient_left]
  rw [hf', hg']
  exact mul_left_cancel₀ hr.ne' he

/-- (M.4) for the actual round derivatives, allowing the transfer
parameter δ explicitly. The unit-parameter statement follows at δ = 1. -/
theorem round_resolvent_product_cross (hn : 0 < n) {F G b : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hb : ContDiff ℝ ∞ b)
    {δ : ℝ} (hδ : δ ≠ 0)
    (hEq : ∀ x, ‖x‖ = Real.sqrt n → δ * b x = G x - F x) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    F x • gradS b x - b x • gradS F x = δ⁻¹ • (F x • gradS G x - G x • gradS F x) := by
  have hDeriv := gradS_congr_round hn (hb.const_smul δ) (hG.sub hF) hEq hx
  have hDb : δ • gradS b x = gradS G x - gradS F x := by
    have hδb : fderiv ℝ (fun y => δ • b y) x = δ • fderiv ℝ b x :=
      fderiv_const_smul (hb.differentiable (by simp) x) δ
    have hSub : fderiv ℝ (fun y => G y - F y) x = fderiv ℝ G x - fderiv ℝ F x :=
      fderiv_sub (hG.differentiable (by simp) x) (hF.differentiable (by simp) x)
    apply ext_inner_right ℝ
    intro v
    simp only [inner_sub_left, real_inner_smul_left, gradS, proj_inner_swap, inner_gradient_left]
    have hD := congrArg (fun w => ⟪w, v⟫_ℝ) hDeriv
    simp only [gradS, proj_inner_swap, inner_gradient_left] at hD
    rw [hδb, hSub] at hD
    exact hD
  exact resolvent_product_cross δ (F x) (G x) (b x)
    (gradS F x) (gradS G x) (gradS b x) hδ (hEq x hx) hDb

end YauGap.Recovery
