module
public import Gap.Core.Comparison.Rows

/-! # Reversibility for both angular observables of the round rotation process -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def Reversible (D : Test n) : Prop :=
  ∀ x, ‖x‖ = Real.sqrt n → ∀ g : TensorRotationGroup n, D ((g : End n) x) g⁻¹ = D x g

theorem inverse_action (g : TensorRotationGroup n) (x : Amb n) :
    ((g⁻¹ : TensorRotationGroup n) : End n) ((g : End n) x) = x :=
  (Unitary.linearIsometryEquiv g).symm_apply_apply x

theorem exterior_reversible (A : Amb n → End n) : Reversible (exteriorLoss A) := by
  intro x _ g
  rw [exteriorLoss,inverse_action,exteriorLoss,roundNormalTraceAngle,
    roundNormalTraceAngle]
  let V (u : Amb n) := bivectorTensor (Heat.basis n) ((Real.sqrt (n:ℝ))⁻¹ • u) (complement A u)
  exact congrArg (fun v : ℝ => 1-v) (real_inner_comm (V x) (V ((g : End n) x)))

theorem tangent_reversible (h : SmoothPair ρ A) : Reversible (tangentLoss A) := by
  intro x hx g
  have hs := complement_symmetric (h.2.2.2 ((g : End n) x) (by rwa [Unitary.norm_map])).2.1
  have hi := rotateTensor_inner g (rotateTensor g⁻¹ (complement A)) (complement A) x hs
  have hOne : rotateTensor g (rotateTensor g⁻¹ (complement A)) x = complement A x := by
    rw [rotateTensor_comp,inv_mul_cancel]
    simp [rotateTensor]
  rw [hOne] at hi
  rw [tangentLoss,tangentLoss,real_inner_comm,← hi]

def rev (z : Amb n × TensorRotationGroup n) :=
  ((z.2 : End n) z.1,z.2⁻¹)

theorem preserves_rev (hn : 0 < n) (t : NNReal) :
    MeasurePreserving rev ((round n).prod (tensorHeatLaw n hn t))
      ((round n).prod (tensorHeatLaw n hn t)) := by
  have hIm : Measurable (fun g : TensorRotationGroup n => g⁻¹) := by
    have hc : Continuous (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (continuous_induced_rng.mpr hc).measurable
  have hInv : MeasurePreserving Inv.inv (tensorHeatLaw n hn t) (tensorHeatLaw n hn t) :=
    ⟨hIm, rotationHeatProbability_map_inv _ _ _⟩
  let action := fun (g : TensorRotationGroup n) (x : Amb n) => (g : End n) x
  have hm : Measurable (Function.uncurry action) :=
    ((continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd).measurable
  have hs := hInv.skew_product hm
    (ae_of_all _ fun g => (measurePreserving_unitary_round g).map_eq)
  exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)

end YauGap.Comparison
