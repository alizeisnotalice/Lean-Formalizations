module

public import Gap.Angular.WeakAngularEnergyIdentity

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem angularScalarPair_zero (hn : 0 < n) (U V : RoundL2 n) :
    angularScalarPair (tensorHeatLaw n hn 0) U V = ⟪U,V⟫_ℝ := by
  rw [angularScalarPair,
    weakRotationVolumePair_eq _ _ _ _ (EventuallyEq.rfl : U =ᵐ[round n] U)
      (EventuallyEq.rfl : V =ᵐ[round n] V),tensorHeatLaw_zero,integral_dirac,L2.inner_def]
  have hOne : ((1 : TensorRotationGroup n) : End n) = (1 : End n) := rfl
  simp [angularScalarAction,hOne]

theorem angularTensorPair_zero (hn : 0 < n) (U V : Lp (TensorCoordinates n) 2 (round n)) :
    angularTensorPair (tensorHeatLaw n hn 0) U V = ⟪U,V⟫_ℝ := by
  rw [angularTensorPair,
    weakRotationVolumePair_eq _ _ _ _ (EventuallyEq.rfl : U =ᵐ[round n] U)
      (EventuallyEq.rfl : V =ᵐ[round n] V),tensorHeatLaw_zero,integral_dirac,L2.inner_def]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change ⟪U x,angularTensorAction (1 : TensorRotationGroup n)
    (V (((1 : TensorRotationGroup n) : End n) x))⟫_ℝ = ⟪U x,V x⟫_ℝ
  apply congrArg (fun w : TensorCoordinates n ↦ ⟪U x,w⟫_ℝ)
  change tensorCoordinates
    ((star (1 : TensorRotationGroup n) : End n) * endFromTensorCoordinates
      (V (((1 : TensorRotationGroup n) : End n) x)) * ((1 : TensorRotationGroup n) : End n)) = V x
  simp [tensorCoordinates_endFrom]

/-- Zero-time angular mass is the literal weighted normal defect also
for a square-integrable charge without regularity of its representative. -/
theorem weakChargeAngular_eq_defect (hn : 0 < n) (h : SmoothPair ρ A)
    {G : RoundL2 n} {g : Amb n → ℝ} (hg : G =ᵐ[round n] g) :
    weakChargeAngular hn h 0 G = normalDefect ρ A g := by
  obtain ⟨hF,hT⟩ := weakCharge_representatives h hg
  let F := weakChargeLoad h G
  let Z := weakChargeTensor h G
  have hF₁ : Integrable (fun x ↦ ‖F x‖^2) (round n) :=
    (Lp.memLp F).integrable_norm_pow (by norm_num)
  have hZ₁ : Integrable (fun x ↦ ‖Z x‖^2) (round n) :=
    (Lp.memLp Z).integrable_norm_pow (by norm_num)
  rw [weakChargeAngular,angularScalarPair_zero,angularTensorPair_zero,L2.inner_def,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  change (∫ x, ‖F x‖^2 ∂round n) - (∫ x, ‖Z x‖^2 ∂round n) = _
  rw [← integral_sub hF₁ hZ₁,normalDefect]
  apply integral_congr_ae
  filter_upwards [hF,hT] with x hx hy
  change F x = (ρ*g) x at hx
  change Z x = tensorCoordinates (normalChargeTensor ρ A g x) at hy
  rw [hx,hy,normalChargeTensor,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.norm_eq_abs,sq_abs,Pi.mul_apply,hsSq]
  ring

theorem weakChargeHeatEnergy_eq (hn : 0 < n) (h : SmoothPair ρ A) (t : NNReal) (G : RoundL2 n) :
    weakChargeHeatEnergy hn h t G = ‖weakChargeCorrected hn h G‖^2 -
      angularTensorPair (tensorHeatLaw n hn t) (weakChargeCorrected hn h G) (weakChargeCorrected hn h G) := by
  simp only [weakChargeHeatEnergy,angularTensorPair_zero,real_inner_self_eq_norm_sq]

end YauGap.Geometry
