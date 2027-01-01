module

public import Gap.Moving.PhysicalRadial
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry

/-- Differentiation of an improper average along the physical sphere.
The radial extension makes the derivative at the carrying sphere
independent of any open-neighborhood bounds outside that sphere. -/
theorem radial_time_integral_grad {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {F : Ω → Amb n → ℝ} {D : Ω → ℝ}
    (hF : ∀ y, ‖y‖ = Real.sqrt n → Integrable (fun l => F l y) μ)
    (hG : AEStronglyMeasurable (fun l => gradS (F l) x) μ)
    (hBound : ∀ᵐ l ∂μ, ∀ y, ‖y‖ = Real.sqrt n → ‖gradS (F l) y‖ ≤ D l)
    (hD : Integrable D μ)
    (hDiff : ∀ᵐ l ∂μ, ∀ y, ‖y‖ = Real.sqrt n → DifferentiableAt ℝ (F l) y) :
    let f := fun y => ∫ l, F l (physicalRadial n y) ∂μ
    DifferentiableAt ℝ f x ∧ gradS f x = ∫ l, gradS (F l) x ∂μ := by
  let R := physicalRadial n
  let f := fun y => ∫ l, F l (R y) ∂μ
  let P := fun y l => (innerSL ℝ (gradS (F l) (R y))).comp (fderiv ℝ R y)
  have hr : 0 < (Real.sqrt (n:ℝ)) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hx₀ : x ≠ 0 := by intro he; rw [he,norm_zero] at hx; exact hr.ne' hx.symm
  have hC : ContinuousAt (fderiv ℝ R) x := (physicalRadial_contDiffAt hx₀).continuousAt_fderiv (by norm_num)
  let J := ‖fderiv ℝ R x‖+1
  let U := {y : Amb n | y ≠ 0 ∧ ‖fderiv ℝ R y‖ < J}
  have hJ : 0 ≤ J := add_nonneg (norm_nonneg _) zero_le_one
  have hUn : U ∈ 𝓝 x := by
    have hO : IsOpen ({(0:Amb n)}ᶜ : Set (Amb n)) := isClosed_singleton.isOpen_compl
    have hB := hC.norm.eventually (gt_mem_nhds (show ‖fderiv ℝ R x‖ < J by dsimp [J]; linarith))
    filter_upwards [hO.mem_nhds (show x ∈ ({(0:Amb n)}ᶜ : Set (Amb n)) from hx₀),hB] with y hy hby
    exact ⟨hy,hby⟩
  have hxR : R x = x := physicalRadial_eq_self hn hx
  have hMeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun l => F l (R y)) μ := by
    filter_upwards [hUn] with y hy
    exact (hF _ (physicalRadial_norm hy.1)).aestronglyMeasurable
  have hPx : ∀ l, P x l = innerSL ℝ (gradS (F l) x) := by
    intro l
    dsimp only [P]
    rw [hxR,physicalRadial_fderiv_on_sphere hn hx]
    ext u
    change ⟪gradS (F l) x,proj x u⟫_ℝ = ⟪gradS (F l) x,u⟫_ℝ
    rw [← proj_inner_swap,gradS,proj_idempotent hn hx]
  have hPMeas : AEStronglyMeasurable (P x) μ := by
    rw [show P x = (fun l => innerSL ℝ (gradS (F l) x)) from funext hPx]
    exact (innerSL ℝ : Amb n →L⋆[ℝ] (Amb n →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable hG
  have hPD : ∀ᵐ l ∂μ, ∀ y ∈ U, ‖P y l‖ ≤ J*D l := by
    filter_upwards [hBound] with l hl
    intro y hy
    have hDpos : 0 ≤ D l := (norm_nonneg _).trans (hl _ hx)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact (mul_le_mul (hl _ (physicalRadial_norm hy.1)) hy.2.le (norm_nonneg _) hDpos).trans_eq (mul_comm _ _)
  have hDer : ∀ᵐ l ∂μ, ∀ y ∈ U, HasFDerivAt (fun y => F l (R y)) (P y l) y := by
    filter_upwards [hDiff] with l hl
    intro y hy
    have hFy := hl (R y) (physicalRadial_norm hy.1)
    have hRg := (physicalRadial_contDiffAt hy.1).differentiableAt_one.hasFDerivAt
    have he := hFy.hasFDerivAt.comp y hRg
    have hAgree : (fderiv ℝ (F l) (R y)).comp (fderiv ℝ R y) = P y l := by
      ext u
      have hTan := physicalRadial_fderiv_tangent hy.1 u (n := n)
      change fderiv ℝ (F l) (R y) (fderiv ℝ R y u) =
        ⟪gradS (F l) (R y),fderiv ℝ R y u⟫_ℝ
      rw [← inner_gradient_left,gradS,proj_inner_swap,proj_apply,hTan,zero_smul,smul_zero,sub_zero]
    rwa [hAgree] at he
  have hHas : HasFDerivAt f (∫ l, P x l ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun l => J*D l) hUn hMeas
      (hF _ (physicalRadial_norm hx₀)) hPMeas hPD (hD.const_mul J) hDer
  refine ⟨hHas.differentiableAt,?_⟩
  have hGI : Integrable (fun l => gradS (F l) x) μ :=
    hD.mono' hG (hBound.mono fun l hl => hl x hx)
  apply ext_inner_right ℝ
  intro u
  rw [gradS,proj_inner_swap,inner_gradient_left,hHas.fderiv]
  let L := ContinuousLinearMap.apply ℝ ℝ (proj x u)
  have hPI : Integrable (P x) μ := by
    rw [show P x = (fun l => innerSL ℝ (gradS (F l) x)) from funext hPx]
    exact ((innerSL ℝ : Amb n →L⋆[ℝ] (Amb n →L[ℝ] ℝ))).integrable_comp hGI
  change L (∫ l, P x l ∂μ) = _
  rw [← L.integral_comp_comm hPI]
  have hRhs : ⟪∫ l, gradS (F l) x ∂μ,u⟫_ℝ = ∫ l, ⟪gradS (F l) x,u⟫_ℝ ∂μ := by
    simp_rw [real_inner_comm u _]
    exact ((innerSL ℝ u).integral_comp_comm hGI).symm
  rw [hRhs]
  apply integral_congr_ae
  exact ae_of_all _ fun l => by
    change P x l (proj x u) = _
    rw [hPx]
    change ⟪gradS (F l) x,proj x u⟫_ℝ = _
    rw [← proj_inner_swap,gradS,proj_idempotent hn hx]
    rfl

end YauGap.Moving
