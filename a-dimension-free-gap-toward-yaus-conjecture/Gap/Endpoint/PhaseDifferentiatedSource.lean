module

public import Gap.Endpoint.PhaseNormalizedMultiplier
public import Gap.Geometry.CommonWeakCurrent

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ}

/-- Exact phase derivative in the physical weak graph. Taking the phase
profile to be sine or cosine at any fixed real frequency gives the bare
complex source in (P:26). The derivative of the phase is retained as
its own actual multiple of the original amplitude derivative. -/
theorem phase_normalized_derivative_split {f u ξ : Amb n → ℝ} {du dξ : Amb n → Amb n}
    (hf : ContDiff ℝ ∞ f) (hu : VolumeHOne u du) (hξ : VolumeHOne ξ dξ)
    (hValue : ∀ᵐ x ∂round n, u x = f x*ξ x)
    (hGrad : ∀ᵐ x ∂round n, du x-ξ x • gradS f x=f x • dξ x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let m x := u x*φ (f x)
    let ζ x := ξ x*φ (f x)
    let g x := gradS f x
    let dm x := φ (f x) • du x+(u x*deriv φ (f x)) • g x
    let dζ x := φ (f x) • dξ x+(ξ x*deriv φ (f x)) • g x
    let base x := φ (f x) • (f x • dξ x)
    let phase x := (u x*deriv φ (f x)) • g x
    VolumeHOne m dm ∧ VolumeHOne ζ dζ ∧
      (∀ᵐ x ∂round n, m x=f x*ζ x) ∧
      (∀ᵐ x ∂round n, dm x-ζ x • g x=f x • dζ x) ∧
      (∀ᵐ x ∂round n, f x • dζ x=base x+phase x) := by
  let F := φ ∘ f
  have hF : ContDiff ℝ ∞ F := hφ.comp hf
  have hg (x : Amb n) : gradS F x=deriv φ (f x) • gradS f x :=
    congrFun (round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))) x
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact volumeHOne_congr_ae (volumeHOne_mul_smooth hu hF) Filter.EventuallyEq.rfl
      (Eventually.of_forall fun x => by
        change F x • du x+u x • gradS F x=_
        rw [hg,smul_smul]
        rfl)
  · exact volumeHOne_congr_ae (volumeHOne_mul_smooth hξ hF) Filter.EventuallyEq.rfl
      (Eventually.of_forall fun x => by
        change F x • dξ x+ξ x • gradS F x=_
        rw [hg,smul_smul]
        rfl)
  · filter_upwards [hValue] with x hx
    exact congrArg (fun a : ℝ => a*φ (f x)) hx |>.trans (by ring)
  · filter_upwards [hValue,hGrad] with x hv hg
    have H := congrArg (fun z : Amb n => φ (f x) • z) hg
    rw [smul_sub,smul_smul,smul_smul] at H
    rw [smul_add,smul_smul,smul_smul,hv]
    have hC : φ (f x)*ξ x = ξ x*φ (f x) := by ring
    have hF : f x*φ (f x) = φ (f x)*f x := by ring
    have hV : f x*(ξ x*deriv φ (f x))=f x*ξ x*deriv φ (f x) := by ring
    rw [hC] at H
    rw [hF,hV,← H]
    abel
  · filter_upwards [hValue] with x hx
    rw [smul_add,smul_smul,smul_smul,smul_smul,hx,mul_comm (f x) (φ (f x)),mul_assoc (f x)]

/-- A bounded real phase component does not increase the actual
intrinsic Fisher norm of the undifferentiated amplitude component.
This cost is uniform over every real sinusoidal frequency. -/
theorem current_fisher_bounded_phase {ρ W q : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) {d : Amb n → Amb n}
    (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x)
    (hq : AEStronglyMeasurable q (weighted ρ)) (hqB : ∀ᵐ x ∂weighted ρ, |q x| ≤ 1)
    (hD : Integrable (currentFisher A d W) (weighted ρ)) :
    Integrable (currentFisher A (fun x => q x • d x) W) (weighted ρ) ∧
      (∫ x,currentFisher A (fun x => q x • d x) W x ∂weighted ρ) ≤
        ∫ x,currentFisher A d W x ∂weighted ρ := by
  let τ := weighted ρ
  let D := currentFisher A d W
  let J := currentFisher A (fun x => q x • d x) W
  have he (x : Amb n) : J x=(q x)^2*D x := by
    unfold J D currentFisher
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  have hNon : ∀ᵐ x ∂τ, 0 ≤ D x := by
    filter_upwards [hW,pair.2.2.1.2.2.2.1] with x hx ha
    exact div_nonneg (ha.2.2.1 _) hx
  have hJ : Integrable J τ := by
    refine (hD.mul_bdd (c := 1) (hq.pow 2) ?_).congr (Eventually.of_forall fun x => ?_)
    · filter_upwards [hqB] with x hx
      change ‖(q x)^2‖ ≤ 1
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hx
    · change D x*(q x)^2=J x
      rw [he,mul_comm]
  refine ⟨hJ,integral_mono_ae hJ hD ?_⟩
  filter_upwards [hNon,hqB] with x hx hy
  change J x ≤ D x
  rw [he]
  exact mul_le_of_le_one_left hx (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy)

end YauGap.Endpoint
