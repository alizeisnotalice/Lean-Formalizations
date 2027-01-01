module

public import Gap.Recovery.DisplacementNear
public import Gap.Core.Quadratic
public import Gap.Geometry.RoundHeatGradient

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The physical positive-time kernel smooths arbitrary integrable data.
The ambient derivatives are obtained by integrating the smooth kernel
against the actual signed density. -/
theorem round_heatApply_smooth_integrable (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : Integrable f (round n)) :
    ContDiff ℝ ∞ (heatApply (kernel n) t f) := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have hS : ∀ᵐ y ∂round n, y ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using round_support n
  have hG : ContDiffOn ℝ ∞ (Function.uncurry (kernel n t)) (univ ×ˢ S) :=
    (kernel_smooth hn ht).contDiffOn
  have hRep : f =ᵐ[round n] hf.aemeasurable.mk f := hf.aemeasurable.ae_eq_mk
  have hSm := contDiffOn_weighted_integral_compact_support (round n)
    (isCompact_sphere (0 : Amb n) _) hS isOpen_univ hG (hf.congr hRep) hf.aemeasurable.measurable_mk
  rw [heatApply_congr_ae_of_ne_zero (kernel n) ht.ne' hRep]
  have hEq : heatApply (kernel n) t (hf.aemeasurable.mk f) =
      fun x => ∫ y,kernel n t x y * hf.aemeasurable.mk f y ∂round n := by
    funext x
    simp [heatApply,ht.ne']
  rw [hEq]
  exact contDiffOn_univ.mp hSm

theorem round_heatApply_sub_integrable (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f g : Amb n → ℝ} (hf : Integrable f (round n)) (hg : Integrable g (round n)) :
    heatApply (kernel n) t (f-g) = heatApply (kernel n) t f - heatApply (kernel n) t g := by
  funext x
  simp only [heatApply,ite_eq_right ht.ne',Pi.sub_apply,mul_sub]
  exact integral_sub (integrable_heatKernel_times hf hn ht x) (integrable_heatKernel_times hg hn ht x)

/-- On each fixed positive heat slice the real spatial derivative is
continuous from L¹ data to the uniform norm on the physical sphere. -/
theorem round_heat_grad_lone_bound (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Amb n → ℝ} (_hf : Integrable f (round n))
      {x : Amb n}, ‖x‖ = Real.sqrt n →
      ‖gradS (heatApply (kernel n) t f) x‖ ≤ C * (∫ y, |f y| ∂round n) := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let G := roundGradKernel (kernel n t)
  have hS : ∀ᵐ y ∂round n, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using round_support n
  have hC : Continuous G := (roundGradKernel_contDiff (kernel_smooth hn ht)).continuous
  obtain ⟨B,hB⟩ := ((isCompact_sphere (0 : Amb n) (Real.sqrt n)).prod
    (isCompact_sphere (0 : Amb n) (Real.sqrt n))).exists_bound_of_continuousOn hC.continuousOn
  let C := max 0 B
  refine ⟨C,le_max_left _ _,?_⟩
  intro f hf x hx
  have hxS : x ∈ S := mem_sphere_zero_iff_norm.mpr hx
  have hHe : heatApply (kernel n) t f = fun r => ∫ y,f y • kernel n t r y ∂round n := by
    funext r
    simp only [heatApply,ite_eq_right ht.ne',smul_eq_mul,mul_comm]
  rw [hHe,roundGrad_weighted_integral (kernel_smooth hn ht) hf]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae
    (integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _) hS
      ((hC.comp (continuous_const.prodMk continuous_id)).continuousOn) hf).norm
    (hf.abs.const_mul C)
  filter_upwards [hS] with y hy
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB (x,y) ⟨hxS,hy⟩).trans (le_max_right _ _)) (abs_nonneg _)

/-- Smooth-data H¹ contraction on the actual round invariant measure. -/
theorem round_heat_grad_sq_contraction (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x, ‖gradS (heatApply (kernel n) t f) x‖^2 ∂round n) ≤
      ∫ x, ‖gradS f x‖^2 ∂round n := by
  let hK := actual_heat_kernel hn
  let F := fun x => ‖gradS f x‖^2
  have hF : Continuous F := (contDiff_gradS hf).continuous.norm.pow 2
  have hP : Integrable (heatApply (kernel n) t F) (round n) :=
    round_integrable_of_continuous (round_heatApply_smooth_integrable hn ht
      (round_integrable_of_continuous hF)).continuous
  have hs : (fun x => ∫ y,kernel n t y x ∂round n) =ᵐ[round n] fun _ => 1 :=
    (round_support n).mono fun x hx => by
      simp_rw [kernel_symm t _ x]
      exact hK.2.2.1 t ht x hx
  refine (integral_mono_ae (round_integrable_of_continuous
    ((contDiff_gradS ((heat_solves hn hf).2.1 t ht)).continuous.norm.pow 2)) hP
    ((round_support n).mono fun x hx => round_heat_grad_square hn ht hf hx)).trans_eq ?_
  rw [integral_heatApply_eq_density (isotropic_round_stress hn) hK hF ht]
  exact integral_congr_ae (hs.mono fun x hx => by
    change (∫ y,kernel n t y x ∂round n) = 1 at hx
    change (∫ y,kernel n t y x ∂round n)*F x = F x
    rw [hx,one_mul])

end YauGap.Recovery
