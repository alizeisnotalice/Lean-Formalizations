module
public import Gap.Core.Comparison.Fourth

/-! # Second displacement moment with indicator cutoffs -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l Q d : ℝ}

theorem borel_second (hn : 0 < n) (hl : 0 < l) (hf : Measurable f) (hb : Bounded M f)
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
  have hm : Measurable m := hf.comp (cont_action x).measurable
  have hm₀ (g : TensorRotationGroup n) : |m g| ≤ M := hb _ (by rw [Unitary.norm_map,hx])
  have he : Continuous e := ((cont_action a).sub continuous_const).norm.pow 4
  have hi (q : TensorRotationGroup n → ℝ) (hq : Continuous q) : Integrable (fun g => m g * q g) μ :=
    bounded_factor hm (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hm₀
  have h₁ : (∫ g, m g ∂μ) ≤ d^2*Q := (borel_orbit hn hl hf hx).le.trans hloc
  have h₂ : (∫ g, m g * e g ∂μ) ≤ 8192*l^2*Q :=
    borel_fourth hn hl hf hb hf₀ hQ hHeat hx ha
  have hp (g : TensorRotationGroup n) : 0 ≤ m g :=
    hf₀ _ (by rw [Unitary.norm_map,hx])
  have hc := average_cs (bounded_integrable (μ := μ) hm hm₀) (hi _ he) (hi _ (cont_move a))
    (ae_of_all _ fun g => by
      refine ⟨hp g,mul_nonneg (hp g) (by unfold e; positivity),le_of_eq ?_⟩
      unfold moveSq e
      ring)
  have h₃ : 0 ≤ (∫ g, m g * e g ∂μ) :=
    integral_nonneg fun g => mul_nonneg (hp g) (by unfold e; positivity)
  apply le_of_sq_le_sq _ (by positivity)
  apply hc.trans
  apply (mul_le_mul h₁ h₂ h₃ (by positivity)).trans
  nlinarith only [sq_nonneg (l*Q*d)]

end YauGap.Comparison
