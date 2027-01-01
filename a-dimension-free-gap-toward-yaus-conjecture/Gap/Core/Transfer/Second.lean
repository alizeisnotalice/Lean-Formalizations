module
public import Gap.Core.Transfer.ChargePair
public import Gap.Recovery.WeightedRotationMoment
public import Gap.Endpoint.TransferAngularKernel

/-! # A localized second displacement moment on the true rotation law -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat
variable {l Q d : ℝ}

def moveSq (a : Amb n) (g : TensorRotationGroup n) := ‖(g : End n) a-a‖^2

theorem cont_action (x : Amb n) : Continuous (fun g : TensorRotationGroup n => (g : End n) x) :=
  continuous_subtypeVal.clm_apply continuous_const

theorem cont_move (a : Amb n) : Continuous (moveSq a) :=
  ((cont_action a).sub continuous_const).norm.pow 2

theorem weighted_second (hn : 0 < n) (hl : 0 < l) (hf : Continuous f)
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ f x)
    (hQ : 0 ≤ Q) (hd : 0 ≤ d)
    (hHeat : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → heatApply (kernel n) (l/2) f y ≤ Q)
    {x a : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (ha : ‖a‖ = 1)
    (hloc : heatApply (kernel n) l f x ≤ d^2*Q) :
    (∫ g : TensorRotationGroup n, f ((g : End n) x) * moveSq a g
      ∂tensorHeatLaw n hn l.toNNReal) ≤ 96*l*Q*d := by
  let μ := tensorHeatLaw n hn l.toNNReal
  let m (g : TensorRotationGroup n) := f ((g : End n) x)
  let e (g : TensorRotationGroup n) := ‖(g : End n) a-a‖^4
  have hm : Continuous m := hf.comp (cont_action x)
  have he : Continuous e := ((cont_action a).sub continuous_const).norm.pow 4
  have hi (q : TensorRotationGroup n → ℝ) (hq : Continuous q) : Integrable q μ :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₁ : (∫ g, m g ∂μ) ≤ d^2*Q := (scalarRotationHeat_eq_heatApply hn hl hf hx).le.trans hloc
  have h₂ : (∫ g, m g * e g ∂μ) ≤ 8192*l^2*Q :=
    actual_weighted_rotation_fourth hn hl hf hf₀ hQ hHeat hx ha
  have hp (g : TensorRotationGroup n) : 0 ≤ m g :=
    hf₀ _ (by rw [Unitary.norm_map,hx])
  have hc := average_cs (hi _ hm) (hi _ (hm.mul he)) (hi _ (hm.mul (cont_move a)))
    (ae_of_all _ fun g => by
      change 0 ≤ m g ∧ 0 ≤ m g * e g ∧ (m g * moveSq a g)^2 ≤ m g * (m g * e g)
      refine ⟨hp g,mul_nonneg (hp g) (by unfold e; positivity),le_of_eq ?_⟩
      unfold moveSq e
      ring)
  have h₃ : 0 ≤ (∫ g, m g * e g ∂μ) :=
    integral_nonneg fun g => mul_nonneg (hp g) (by unfold e; positivity)
  apply le_of_sq_le_sq _ (by positivity)
  apply hc.trans
  apply (mul_le_mul h₁ h₂ h₃ (by positivity)).trans
  nlinarith only [sq_nonneg (l*Q*d)]

end YauGap.Transfer
