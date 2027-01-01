module

public import Gap.Recovery.ClosedRecoveryCharge
public import Gap.Recovery.IntegrableNormalHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- Actual trace cancellation for the physical weak Poisson jet,
correction and transported tensor. -/
theorem closedRecoveryTensorGeometry_integrable (hn : 0 < n)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun x => ρ x*g x) 2 (round n))
    {l : ℝ} (hl : 0 < l) :
    let U := closedRecoveryPrimitive hn hl.le hg₂
    let S := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)
    let R := fun x => roundH2Hess U x+normalChargeTensor ρ A g x-S x
    MemLp S 2 (round n) ∧ MemLp R 2 (round n) ∧
      ∀ᵐ x ∂round n, LinearMap.trace ℝ (Amb n) (R x).toLinearMap = 0 := by
  intro U S R
  have hi := hg₂.integrable (by norm_num)
  have hS := normalCharge_rotation_heat_integrable hn hl h hg hi
  have hS₂ := normalCharge_rotation_heat_memLp hn hl h hg hi
  let C := normalChargeTensor ρ A g
  have hC₂ : MemLp C 2 (round n) := normalChargeTensor_memLp_of_source hn h hg hg₂
  refine ⟨hS₂,((Lp.memLp (roundH2Hess U)).add hC₂).sub hS₂,?_⟩
  filter_upwards [round_support n,roundPrimitiveGraphMap_hessian_trace hn hl hg₂] with x hx hU
  have hSx := hS.2.2 x hx
  have hC : LinearMap.trace ℝ (Amb n) (C x).toLinearMap = ρ x*g x := by
    unfold C normalChargeTensor
    rw [ContinuousLinearMap.toLinearMap_smul,map_smul,trace_complement hn hx (h.2.2.2 x hx).2.1,smul_eq_mul,mul_one]
  change LinearMap.trace ℝ (Amb n) ((roundH2Hess U x+C x)-S x).toLinearMap = _
  rw [ContinuousLinearMap.toLinearMap_sub,ContinuousLinearMap.toLinearMap_add,map_sub,map_add,hC,hSx]
  change LinearMap.trace ℝ (Amb n) (roundH2Hess U x).toLinearMap = _ at hU
  rw [hU]
  ring

theorem weak_normal_charge_heat_budget_integrable (hn : 0 < n) {ρ g V : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hg₂ : MemLp (fun y => ρ y*g y) 2 (round n))
    (hV : Measurable V) (hVInt : Integrable V (weighted ρ))
    (hPos : ∀ᵐ x ∂weighted ρ,0 ≤ V x)
    (hgZero : ∀ᵐ x ∂weighted ρ,V x = 0 → g x = 0)
    (hRatio : Integrable (fun x => g x^2/V x) (weighted ρ))
    {t D : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hHeat : ∀ y,‖y‖ = Real.sqrt n →
      (∫ x,kernel n t x y ∂((weighted ρ).withDensity (fun x => ENNReal.ofReal (V x)))) ≤ D) :
    (∫ x,hsSq (tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g) x) ∂round n) ≤
      D*(∫ x,g x^2/V x ∂weighted ρ) := by
  let F := fun x => ρ x*|g x|
  have hF₂ : MemLp F 2 (round n) :=
    hg₂.norm.ae_eq ((round_support n).mono fun x hx => by
      change ‖ρ x*g x‖ = ρ x*|g x|
      rw [norm_mul,Real.norm_of_nonneg (h.2.2.2 x hx).1.le,Real.norm_eq_abs])
  have hRatio' : Integrable (fun x => |g x|^2/V x) (weighted ρ) := by
    simpa only [sq_abs] using hRatio
  have hgZero' : ∀ᵐ y ∂weighted ρ, V y = 0 → |g y| = 0 :=
    hgZero.mono fun _ h₀ hx => by rw [h₀ hx,abs_zero]
  have hMeas' : Measurable (fun y => |g y|) := continuous_abs.measurable.comp hg
  have hF := round_weighted_source_heatL2_weak hn h hMeas' hF₂ hV hVInt hPos
    hgZero' hRatio' ht hD hHeat
  simp only [sq_abs] at hF
  let T := tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g)
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  have hgI := hg₂.integrable (by norm_num)
  have hT := normalCharge_rotation_heat_integrable hn ht h hg hgI
  have hT₂ := normalCharge_rotation_heat_memLp hn ht h hg hgI
  have hI : Integrable (fun x => hsSq (T x)) (round n) :=
    (J.comp_memLp' hT₂).integrable_norm_pow (p := 2) (by norm_num)
  have hP₂ := memLp_roundSupport (round_support n)
    (round_heatApply_smooth_integrable hn ht (hF₂.integrable (by norm_num))).continuous
  refine (integral_mono_ae hI hP₂.integrable_sq ?_).trans hF
  exact (round_support n).mono fun x hx => pow_le_pow_left₀ (norm_nonneg _)
    (hT.2.1 x hx) 2

end YauGap.Recovery
